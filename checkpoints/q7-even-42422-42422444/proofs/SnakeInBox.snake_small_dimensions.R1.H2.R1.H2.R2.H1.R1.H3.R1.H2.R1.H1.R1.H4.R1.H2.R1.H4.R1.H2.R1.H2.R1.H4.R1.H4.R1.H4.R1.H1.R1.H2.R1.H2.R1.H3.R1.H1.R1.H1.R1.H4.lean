import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30119 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436177510) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 963856087936139292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1117019159478976584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 7969885249331675054128) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 352267) (lf 1080981567642140758) (lf 352267) (lf 352267)) (node (lf 11611234469) (lf 8264916056523206393896) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069898653840) (lf 9371972927815693402198) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 7986798679)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (node (lf 12819161239) (lf 954857684640268332) (lf 12819161239) (lf 12819161239)) (node (lf 136903762043093) (lf 7969876220142187741192) (lf 136903762043093) (lf 136903762043093)) (lf 3326241)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 9150666026733141884986) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 7305631310497920057364) (lf 53332287299617) (lf 53332287299617)) (lf 3162463))) (node (node (node (lf 1204359) (lf 1116978478823964700) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 1053928081825792028) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 8412697194487219961932) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 972886378143219782) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7526974222789667537028) (lf 1144040758518464614) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1080956277062369320) (lf 11879702695) (lf 11879702695)) (node (lf 12544182333624451366932) (lf 8634112174264247173210) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712122584)) (node (node (lf 117110136283283) (lf 116560715481146) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 837768491569725492) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7010429357724455305228) (lf 122610245001371) (lf 122610245001371)) (lf 3522861)) (node (node (lf 10805805200) (lf 136354743648356) (lf 10805805200) (lf 10805805200)) (node (lf 125907840311429) (lf 1053958868151468096) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 6494019610548032061466) (lf 15369789635) (lf 15369789635)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 1053941278180196404) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 8486457122796149047324) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302214727) (lf 8265105231896812109908) (lf 5302214727) (lf 5302214727)) (lf 17114652847)) (node (node (lf 1187975) (lf 125354795368476) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 8855392010868080934952) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748167) (lf 9372063008604333998182) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 117657878806662) (lf 16643981376) (lf 117657878806662) (lf 117657878806662)) (node (lf 1482925) (lf 8265060178308352278580) (lf 1482925) (lf 1482925)) (node (lf 12839366270349736509468) (lf 6493974566855176880140) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3391803)) (node (node (lf 15235113123) (lf 8412471988117571960860) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1117024657037197376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369781444) (lf 8191327234213792120864) (lf 15369781444) (lf 15369781444)) (lf 3473785))) (node (node (node (lf 1122439) (lf 125353654517832) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 8412724189696705167388) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192777) (lf 9371954912317672259668) (lf 62128917192777) (lf 62128917192777)) (lf 811091)) (node (node (lf 3288604689) (lf 125355600674856) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 9371999924124690235432) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 7231862342004387381256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 18143888236565) (lf 128656551526476) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592289) (lf 1026922976333267002) (lf 4362592289) (lf 4362592289)) (node (lf 140202833862871) (lf 7305766414088694906892) (lf 140202833862871) (lf 140202833862871)) (lf 3342663)) (node (node (lf 125905692598437) (lf 8043591149838238384156) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 1008923970718318664) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 7305703377987562766374) (lf 15503777959) (lf 15503777959)) (lf 12080701492)))) (node (node (node (node (lf 155659) (lf 756690508633669660) (lf 155659) (lf 155659)) (node (lf 15503532199) (lf 1035913683047809052) (lf 15503532199) (lf 15503532199)) (node (lf 129206375243971) (lf 8043735291414593568844) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642281) (lf 7305793463174249873470) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1400971) (lf 1026940571136852058) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 7896017203845363302440) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 8855491115348650704982) (lf 14698586323) (lf 14698586323)) (lf 2040055)) (node (node (lf 12013707411) (lf 116560312827956) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 7896161321232462676012) (lf 104465551376534) (lf 104465551376534)) (node (lf 123159866687700) (lf 891787499989942280) (lf 123159866687700) (lf 123159866687700)) (lf 3162407)) (node (node (lf 4228112411) (lf 128657491050586) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 125351037042752) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 8191327227616722354196) (lf 123709622460577) (lf 123709622460577)) (lf 3514795))) (node (node (node (lf 1335435) (lf 1053934681110429736) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 8043699236229295472668) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 9150566957436944203852) (lf 114912724082885) (lf 114912724082885)) (lf 16175161519)) (node (node (lf 253969) (lf 1144050654123114616) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 1026913080728682536) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 9372063002007264231514) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884563509310)) (node (node (lf 810733704834072708) (lf 131953878499386) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814563866) (lf 1026919677798383668) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410617757850) (lf 7674512144379207122956) (lf 120410617757850) (lf 120410617757850)) (lf 3309873)) (node (node (lf 1335331) (lf 139653412798566) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 1035945568885194816) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 972862188887408666) (lf 15504007331) (lf 15504007331)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 1026922978950807610) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 9371900838335818137628) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027448519) (lf 9150548947436481200212) (lf 14027448519) (lf 14027448519)) (lf 1144046262452601006)) (node (node (lf 1695883) (lf 136349911810076) (lf 1695883) (lf 1695883)) (node (lf 97318390276241) (lf 8486466136592473571368) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804250415303) (lf 7969624018563054534664) (lf 135804250415303) (lf 135804250415303)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 14362001480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8043744285419708792884) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 7969714092754625363980) (lf 53332690001999) (lf 53332690001999)) (lf 3277119)) (node (node (lf 55528357437477) (lf 9371702679952213475356) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575395639430) (lf 981896874993221704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369535652) (lf 7010528450110397169700) (lf 15369535652) (lf 15369535652)) (lf 3359103))) (node (node (node (lf 1122313) (lf 136348770959432) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 9150593952646429409308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573325) (lf 9150621005030519259220) (lf 123709085573325) (lf 123709085573325)) (lf 2023635)) (node (node (lf 10805715085) (lf 136350717116456) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 810742495758942252) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 2214830093) (lf 123159530176596) (lf 2214830093) (lf 2214830093)) (node (lf 1597507) (lf 1008908577555415098) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 972854492306014220) (lf 140202699612367) (lf 140202699612367)) (lf 3244363)) (node (node (lf 125906229502117) (lf 8633886960198017777692) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 1117010363385823304) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 7010555475006696325162) (lf 66527500755045) (lf 66527500755045)) (lf 1105984)))) (node (node (node (node (lf 548883) (lf 85771235688476) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 1144000075715313692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768067) (lf 8634031101774372962380) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 7969885260326791331908) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 1080983766665396314) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 9371756729744811786280) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 8412724223781565628506) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (node (lf 135252682260630) (lf 9150539918246993887276) (lf 135252682260630) (lf 135252682260630)) (node (lf 136354476007636) (lf 972852293282758664) (lf 136354476007636) (lf 136354476007636)) (lf 3309863)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 981896874993221696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 6125039693076896153626) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457381))) (node (node (node (lf 1597603) (lf 1035922481624170540) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 8633995046589074866204) (lf 7046766629) (lf 7046766629)) (node (lf 936861435992506508) (lf 8634085144969901506636) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114734799)) (node (node (lf 385035) (lf 102265050841116) (lf 385035) (lf 385035)) (node (lf 1564847) (lf 1144006672785145896) (lf 1564847) (lf 1564847)) (node (lf 118761551593620) (lf 9150666047623862812768) (lf 118761551593620) (lf 118761551593620)) (lf 17114587327)) (node (node (lf 954862087519248516) (lf 14227767360) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824091) (lf 918833285130944564) (lf 12550824091) (lf 12550824091)) (node (lf 745549) (lf 6125012663782550487052) (lf 745549) (lf 745549)) (lf 3424565)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1026940568519524416) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 765699904562872352) (lf 1876069) (lf 1876069)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 112159514787904) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 9150548916650155622428) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8855419056655101018196) (lf 14966972619) (lf 14966972619)) (lf 62129454063665)) (node (node (lf 927837190414745734) (lf 102265856147496) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1080961229026328744) (lf 9150593959243499175976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976631447) (lf 6051252706886319079432) (lf 122609976631447) (lf 122609976631447)) (lf 3162383)) (node (node (lf 120409073885339) (lf 15435874376) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732696719620923932702) (lf 8265123228703135580212) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 105784551419033653416149022) (lf 7010528436916257636364) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473729)) (node (node (lf 88255274414891845003001860) (lf 7527046286976412385308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 963886874261880904) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238713586335782) (lf 7231916400593078714404) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3473791))) (node (node (node (lf 9740205152083120300038) (lf 1117004867103031372) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 9150620974244193681436) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 9150666041026793046100) (lf 123709085556881) (lf 123709085556881)) (lf 1728691)) (node (node (lf 11879456905) (lf 11543314476) (lf 11879456905) (lf 11879456905)) (node (lf 3557072917) (lf 7822257251347178405932) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 7674638242969750470664) (lf 53332287348809) (lf 53332287348809)) (lf 3244315)) (node (node (lf 86322065875085) (lf 136353669906516) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1080966172667084858) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621446862) (lf 7231817312605183361044) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3244369)) (node (node (lf 8412490009117514285188) (lf 7822257242551085383708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 1117012562409111624) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 891806191687614506) (lf 62129454243913) (lf 62129454243913)) (lf 14362435670)))) (node (node (node (node (lf 1138821) (lf 1008892087766876188) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 981870486714122268) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 8043744298613848326220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772442827) (lf 972885278631592004) (lf 15772442827) (lf 15772442827))) (node (node (lf 112711552868493) (lf 1080989264223535204) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 954855485616947240) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 9150593986731289870426) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121032793)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (node (lf 8120606761) (lf 9150593961442522431532) (lf 8120606761) (lf 8120606761)) (node (lf 6107521051) (lf 6051198665889813790732) (lf 6107521051) (lf 6107521051)) (lf 3244331)) (node (node (lf 10625756950164884652048) (lf 136354475212896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 981901273039798336) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 7231844337501482516506) (lf 7181475939) (lf 7181475939)) (lf 3424615))) (node (node (node (lf 1409359877) (lf 918833289358835764) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 7896161312436369653788) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 9150621000632472748108) (lf 1695823) (lf 1695823)) (lf 15772475567)) (node (node (lf 647199) (lf 116558702215196) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 9150503887250951602216) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 9371981942711529554020) (lf 52232641372183) (lf 52232641372183)) (lf 3252619)) (node (node (lf 1252047976952643590) (lf 15301640256) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 855786745484361882) (lf 1035926877187407924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794653) (lf 7305604284502109274124) (lf 794653) (lf 794653)) (lf 3227961)) (node (node (lf 11476983971) (lf 7527028272577902870556) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1035953265466703936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134550210374361710628) (lf 855771897110446112) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375481))) (node (node (node (lf 73735) (lf 128652189450304) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8634058096983858167836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 8486511196778003169364) (lf 1827023) (lf 1827023)) (lf 16174948529)) (node (node (lf 3288473613) (lf 116559507521576) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8855473075661373751336) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 7674566185375712411656) (lf 135804653068439) (lf 135804653068439)) (lf 3293455)) (node (node (lf 981886983818403978) (lf 117661435084876) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325179) (lf 9150620987438333214772) (lf 17114325179) (lf 17114325179)) (node (lf 123710025195735) (lf 7010555458514021908492) (lf 123710025195735) (lf 123710025195735)) (lf 3211591)) (node (node (lf 125905424130211) (lf 9371720694350722990108) (lf 125905424130211) (lf 125905424130211)) (node (lf 57729796874311) (lf 1035944469373550664) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007335) (lf 855774096133701668) (lf 15504007335) (lf 15504007335)) (lf 11274616843))) (node (node (node (lf 92368171745412) (lf 1080980468130512980) (lf 92368171745412) (lf 92368171745412)) (node (lf 1351106279510458380) (lf 9150666010240467468316) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322190992) (lf 9150566962934502342742) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147495)) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (node (lf 99517749035156) (lf 981879282807078956) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769429) (lf 7305766411889671651336) (lf 66526963769429) (lf 66526963769429)) (lf 3178785)) (node (node (lf 10805813389) (lf 125358687682646) (lf 10805813389) (lf 10805813389)) (node (lf 13624729795) (lf 8855401027962940342330) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 6272613642368306118676) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 10846892702916925472774) (lf 9150422815860589019164) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 1117018059967332424) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 7305793455477668479024) (lf 57731273269289) (lf 57731273269289)) (lf 15033491552))))) (node (node (node (node (node (lf 155653) (lf 15704612970) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 981870486714056732) (lf 11342766243) (lf 11342766243)) (node (lf 113813212455107) (lf 1117021358502264904) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738601) (lf 7969930285327948841008) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 614411) (lf 1117010364661170262) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 9150359772062875484200) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 8855473100950141190230) (lf 5839167571) (lf 5839167571)) (lf 17114800375)) (node (node (lf 1812127763) (lf 12080119860) (lf 1812127763) (lf 1812127763)) (node (lf 16577454247) (lf 963864884029227052) (lf 16577454247) (lf 16577454247)) (node (lf 136904298930391) (lf 882780300735184904) (lf 136904298930391) (lf 136904298930391)) (lf 3195173)) (node (node (lf 4228128799) (lf 123159932829786) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 112155286896704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 7969714097152671875092) (lf 123710025179345) (lf 123710025179345)) (lf 3277151))) (node (node (node (lf 1335431) (lf 774711504212951080) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 1116978477548503068) (lf 2751782921) (lf 2751782921)) (node (lf 5167996997) (lf 8486484170782192386124) (lf 5167996997) (lf 5167996997)) (node (lf 16175161575) (lf 8191327260602071187536) (lf 16175161575) (lf 16175161575))) (node (node (lf 7527046280383705464964) (lf 1080992562758418538) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1116985074618204200) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 8855473103149164445786) (lf 119311307530437) (lf 119311307530437)) (lf 2089087)) (node (node (lf 117108525670533) (lf 117660227125306) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 98960878862388) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 7231790286609372577804) (lf 122060489244874) (lf 122060489244874)) (lf 3178801)) (node (node (lf 15033704604) (lf 128658296356966) (lf 15033704604) (lf 15033704604)) (node (lf 125908377182341) (lf 1117009263874179136) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 792718203792261146) (lf 15369789603) (lf 15369789603)) (lf 3441003))) (node (node (node (lf 4630814725) (lf 1080962875944468532) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 8634031075386093895708) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989323) (lf 8486466160781729382484) (lf 6375989323) (lf 6375989323)) (lf 1144046262452797646)) (node (node (lf 1433745) (lf 126454307012636) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645356941328) (lf 9150539916047970631720) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311441748119) (lf 5460866824533992112136) (lf 119311441748119) (lf 119311441748119)) (lf 3211529)) (node (node (lf 1269787) (lf 17046683712) (lf 1269787) (lf 1269787)) (node (lf 1482909) (lf 8265096207105371308084) (lf 1482909) (lf 1482909)) (node (lf 1826911) (lf 7010483400919983849484) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 8486258964412544385052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1144050653250650176) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369781412) (lf 972865487422292000) (lf 15369781412) (lf 15369781412)) (lf 3187075))) (node (node (node (lf 1237127) (lf 126452897726536) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8486511165991677591580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553310987325458780586000) (lf 9150611997831264501844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 811059)) (node (node (lf 5436088337) (lf 126455112319016) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 9150666016837537234984) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 7969732104954111623176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211543)) (node (node (lf 18143888236557) (lf 136353133035596) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 1116994970222854202) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862863) (lf 7969885229540465754124) (lf 140202833862863) (lf 140202833862863)) (lf 3424585)) (node (node (lf 99517145063557) (lf 8264952078723155656732) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852101) (lf 1026938369496236104) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 7969786164642314584102) (lf 135805189808295) (lf 135805189808295)) (lf 12080021515)))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 1053928081825726492) (lf 11745419427) (lf 11745419427)) (node (lf 129207314784459) (lf 8265096220299510841420) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 7674728344649111994430) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1663115) (lf 1035947770123173978) (lf 1663115) (lf 1663115)) (node (lf 11879686285) (lf 8412526037910170271784) (lf 11879686285) (lf 11879686285)) (node (lf 14295916739) (lf 9150666042126304673878) (lf 14295916739) (lf 14295916739)) (lf 17114783975)) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (node (lf 135252682358950) (lf 8043735273822407524396) (lf 135252682358950) (lf 135252682358950)) (node (lf 1117015867454570708) (lf 7969930263337716285448) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211559)) (node (node (lf 6375596059) (lf 131956025983066) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 126450682888256) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958062288) (lf 972858890352525332) (lf 123709958062288) (lf 123709958062288)) (lf 3375461))) (node (node (node (lf 1597579) (lf 810742500255236140) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 8265060165114212745244) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (lf 17114734823)) (node (node (lf 385041) (lf 92369446043676) (lf 385041) (lf 385041)) (node (lf 1433771) (lf 1035920280117641256) (lf 1433771) (lf 1433771)) (node (lf 118761551708356) (lf 9150612004428334268512) (lf 118761551708356) (lf 118761551708356)) (lf 210015244501054)) (node (node (lf 954848892909928580) (lf 136351925076026) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414162721943142426) (lf 1035926877187342388) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 7969660049559096819724) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326257)) (node (node (lf 2617548835) (lf 131957099724906) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 1080981565829988416) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442819) (lf 6125057710773940551712) (lf 15772442819) (lf 15772442819)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1053944576715079738) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 8043744272225569259548) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966989007) (lf 8265123246295321624660) (lf 14966989007) (lf 14966989007)) (lf 1144046262184165550)) (node (node (lf 1433735) (lf 139648446742556) (lf 1433735) (lf 1433735)) (node (lf 132503030833321) (lf 9150548923247225389096) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 5682263782215928414216) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 14630469704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 8486466143189543338036) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 7010501415318493364236) (lf 69825498701911) (lf 69825498701911)) (lf 3309887)) (node (node (lf 55528894341157) (lf 6862963500321660567580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865442438) (lf 1008918473160097864) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892455) (lf 7969759141945038684196) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 954875280517398604) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 9371954881531346681884) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595533) (lf 9371981933915436531796) (lf 132505178595533) (lf 132505178595533)) (lf 2023603)) (node (node (lf 11879456909) (lf 139649252048936) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 8043591158634331406380) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 747672311913824264) (lf 53332287348821) (lf 53332287348821)) (lf 3326231)) (node (node (lf 88521223397525) (lf 125358553464916) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1026922976333332538) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973774) (lf 6125012668180596998164) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342667)) (node (node (lf 125905692565637) (lf 9371756723147742019612) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 1144031961552699464) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 7305703380186586021930) (lf 57731273498697) (lf 57731273498697)) (lf 1138752)))) (node (node (node (node (lf 548899) (lf 918820095219302428) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 918820090991411228) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 8855392030659290234956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 199018786078794) (lf 891820485338775620) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 81000834017446539126980612) (lf 1117012563684425818) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 9150422822457658785832) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (lf 2023655)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (node (lf 1107989973884518550) (lf 9371900847131911159852) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 5534689831825006821388) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1008918473160097856) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709555343520) (lf 6272613645666841002010) (lf 123709555343520) (lf 123709555343520)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 1080958477897957420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8855355975473992138780) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362968260748) (lf 9150593979034708475980) (lf 114362968260748) (lf 114362968260748)) (lf 17114734767)) (node (node (lf 647179) (lf 10469507100) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 7822338313941447966760) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (lf 140204243140798)) (node (node (lf 1237015) (lf 14362001472) (lf 1237015) (lf 1237015)) (node (lf 12550758555) (lf 954862082686779444) (lf 12550758555) (lf 12550758555)) (node (lf 745501) (lf 6272586616372495335436) (lf 745501) (lf 745501)) (lf 3473717)) (node (node (lf 11476967587) (lf 6346436651858344083484) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1117012562409111616) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 7969786161343779700768) (lf 57731139018789) (lf 57731139018789)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 119855827861568) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 8265123215508996046876) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695947) (lf 9150566961834990714964) (lf 1695947) (lf 1695947)) (lf 202317723664464)) (node (node (lf 1187857) (lf 11274813480) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 8486529186987256873000) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 6125039683181291503624) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 120409073868947) (lf 15704342600) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719620923834398) (lf 8486511179185817124916) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658228184424664121374) (lf 7453250294686092181516) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 88255274414894044227608580) (lf 7822194192156302082076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 57729259987013) (lf 981901273039798344) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 7305703376888051138596) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506559))) (node (node (node (lf 756683911430455428) (lf 981901276328181844) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 9371981903129110954012) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 9372062998708729348180) (lf 132505178579089) (lf 132505178579089)) (lf 135255098540210)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (node (lf 1387137825643986964) (lf 8412553061706957799468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 7969786148149640167432) (lf 66526963769431) (lf 66526963769431)) (lf 3277083)) (node (node (lf 10537361557) (lf 139652204838996) (lf 10537361557) (lf 10537361557)) (node (lf 13624713411) (lf 1116994970222919738) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530088654) (lf 7305604288900155785236) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3293521)) (node (node (lf 8412526037914533249156) (lf 8043618171436002656284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 1117015860944044104) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243881) (lf 936842187961401386) (lf 62129454243881) (lf 62129454243881)) (lf 14630838362)))) (node (node (node (node (lf 1204357) (lf 1026906486276390940) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 1008892084880998428) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 8855401037858544992332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772442795) (lf 7969930297422576746566) (lf 15772442795) (lf 15772442795))) (node (node (lf 112710479093893) (lf 1144039659006836836) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 963862685005905960) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 9371954915616207143002) (lf 1744981) (lf 1744981)) (lf 1693419988264484952)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705065) (lf 9371972904725949218860) (lf 8120705065) (lf 8120705065)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 87046201075363972919820304) (lf 139653010145376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1008922871206674496) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 7305631313796454940698) (lf 7181492323) (lf 7181492323)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 981883684142137396) (lf 2483101701) (lf 2483101701)) (node (lf 7046766601) (lf 8043735265026314502172) (lf 7046766601) (lf 7046766601)) (node (lf 5436465227) (lf 9150639015030982262860) (lf 5436465227) (lf 5436465227)) (lf 17114685647)) (node (node (lf 647215) (lf 117658213859356) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 8043735271623384268840) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 9371999957110039068772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 1252047977422446598) (lf 15435874368) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1532085) (lf 1080962874132201524) (lf 1532085) (lf 1532085)) (node (lf 696397) (lf 7969687071156861091852) (lf 696397) (lf 696397)) (lf 3277113)) (node (node (lf 12013854883) (lf 7822176177757792567324) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1053967664244621376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603336999258325028) (lf 7305793446681575456800) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249))) (node (node (node (lf 188423) (lf 136348770959424) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8855419025868775440412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 8634085149367948017748) (lf 1712209) (lf 1712209)) (lf 16174940336)) (node (node (lf 2214731785) (lf 117659019165736) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 9150620980841263448104) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 720650714149552136) (lf 135804116066455) (lf 135804116066455)) (lf 3326223)) (node (node (lf 8043618171440365453450) (lf 119860458373196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 9372062981116543303732) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195727) (lf 7305703363693911605260) (lf 123710025195727) (lf 123710025195727)) (lf 3227975)) (node (node (lf 125905692565667) (lf 810733699665920028) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1053958868151468104) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 7969885242734605287460) (lf 127008828350631) (lf 127008828350631)) (lf 11275427880))) (node (node (node (lf 92368641532038) (lf 981902375571374166) (lf 92368641532038) (lf 92368641532038)) (node (lf 1351104630041640972) (lf 9372062967922403770396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080978823360118928) (lf 8486511197877514797142) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8121147479)) (node (node (lf 7674638256168252833928) (lf 125355869110316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819259559) (lf 1026915279751872556) (lf 12819259559) (lf 12819259559)) (node (lf 66526426865737) (lf 7674701293364533772296) (lf 66526426865737) (lf 66526426865737)) (lf 3244321)) (node (node (lf 10537312397) (lf 126458199326806) (lf 10537312397) (lf 10537312397)) (node (lf 14161600707) (lf 8265123232001670463546) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 6493974571253223391252) (lf 53332690018337) (lf 53332690018337)) (lf 3408215)) (node (node (lf 88859811084653856798556166) (lf 85766739329052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 1144039658134208584) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 7674728336952530599984) (lf 66528037642341) (lf 66528037642341)) (lf 15033171979))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 1008892084880932892) (lf 11745435815) (lf 11745435815)) (node (lf 120410416455883) (lf 1144042956669141064) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731139051561) (lf 936845486496284720) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155211) (lf 1008926172627337306) (lf 1155211) (lf 1155211)) (node (lf 11611234445) (lf 9371720700947792756776) (lf 11611234445) (lf 11611234445)) (node (lf 6107619411) (lf 9150621006130030886998) (lf 6107619411) (lf 6107619411)) (lf 16712130791)) (node (node (lf 10134659219) (lf 12080185396) (lf 10134659219) (lf 10134659219)) (node (lf 16577454231) (lf 1080958476085690412) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930389) (lf 7674737322161552801800) (lf 136904298930389) (lf 136904298930389)) (lf 3227941)) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 116553870278720) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 792714905257377812) (lf 123710025179297) (lf 123710025179297)) (lf 3318163))) (node (node (node (lf 1597575) (lf 810740301231980584) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 7822338307344378200092) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 8634058123372137234508) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734827) (lf 972891875701358672) (lf 17114734827) (lf 17114734827))) (node (node (lf 7527046286980976582794) (lf 1117021359777448042) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450159) (lf 1144006672785080360) (lf 1450159) (lf 1450159)) (node (lf 119311307530389) (lf 9150621008329054142554) (lf 119311307530389) (lf 119311307530389)) (lf 210015244697694)) (node (node (lf 117110136348821) (lf 119859250413626) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 954862082686713908) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244826) (lf 7305577262904345001996) (lf 122060489244826) (lf 122060489244826)) (lf 3244337)) (node (node (lf 123156108116112) (lf 131956831289446) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026937276964839618) (lf 1144030862041055296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772475619) (lf 891797395594592282) (lf 15772475619) (lf 15772475619)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 102263910039610) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 8855392004271011168284) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 8634040113371674230868) (lf 6375989319) (lf 6375989319)) (lf 1144046262452797614)) (node (node (lf 1695889) (lf 128653330300956) (lf 1695889) (lf 1695889)) (node (lf 97318524526761) (lf 9371900844932887904296) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 5682227753418909384712) (lf 122610110881991) (lf 122610110881991)) (lf 3227913)) (node (node (lf 50031738724379) (lf 13690830920) (lf 50031738724379) (lf 50031738724379)) (node (lf 1417373) (lf 8486457135990288580660) (lf 1417373) (lf 1417373)) (node (lf 53332690034775) (lf 7231844329804901122060) (lf 53332690034775) (lf 53332690034775)) (lf 3162431)) (node (node (lf 1351717) (lf 8855193845887406506012) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 954875276826345544) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 125909249589412) (lf 6494001601647080685604) (lf 125909249589412) (lf 125909249589412)) (lf 3219847))) (node (node (node (lf 1368199) (lf 128652189450312) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 8634085118581622439964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901283135817486237712) (lf 8634112170965712289876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1666396739890462770)) (node (node (lf 5436219409) (lf 128654135607336) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 9372026945722454507560) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061472918) (lf 738665112659066888) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927)) (node (node (lf 15944730714125) (lf 117661971955796) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362477601) (lf 918836583665827898) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 7969930265536739541004) (lf 122610245099727) (lf 122610245099727)) (lf 3162443)) (node (node (lf 125906229469349) (lf 8412526031313100505116) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 1035945568885194824) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108012517094375590) (lf 792724800862027814) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 12080734260)))) (node (node (node (node (lf 548875) (lf 810733704162213916) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 1080949679992602652) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 8412670172889455689804) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500509225) (lf 7674737351848366751806) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 1035947770391609434) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 8486313014205142695976) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 9372026971011221946454) (lf 14295916691) (lf 14295916691)) (lf 17114783959)) (node (node (lf 10403111059) (lf 119858847760436) (lf 10403111059) (lf 10403111059)) (node (lf 135252682358934) (lf 8412670155297269645356) (lf 135252682358934) (lf 135252682358934)) (node (lf 136354006221012) (lf 936823496263729160) (lf 136354006221012) (lf 136354006221012)) (lf 3227943)) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 131948912115776) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958062240) (lf 738672809240461334) (lf 123709958062240) (lf 123709958062240)) (lf 3391845))) (node (node (node (lf 1335443) (lf 94567328645164) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 8412634117704157593628) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (lf 16175128783)) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1080956277062434856) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708308) (lf 9150621011627589025888) (lf 118761551708308) (lf 118761551708308)) (lf 17114783967)) (node (node (lf 954862087519248530) (lf 589888) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325099) (lf 1116991671687970868) (lf 12819325099) (lf 12819325099)) (node (lf 794715) (lf 8191020978444014092300) (lf 794715) (lf 794715)) (lf 3375413)) (node (node (lf 2885984291) (lf 136355146301546) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1144031961552699456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 738678306798600224) (lf 15772442787) (lf 15772442787)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 1080966174479351866) (lf 10000375941) (lf 10000375941)) (node (lf 96768366002312) (lf 8486466129995403804700) (lf 96768366002312) (lf 96768366002312)) (node (lf 1712335) (lf 8412697198885266473044) (lf 1712335) (lf 1712335)) (lf 1144042963649282222)) (node (node (lf 1695879) (lf 94569274638376) (lf 1695879) (lf 1695879)) (node (lf 132503030800529) (lf 8412697174696010661928) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804250415255) (lf 5903624711100845686792) (lf 135804250415255) (lf 135804250415255)) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 15033172040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 8855401024664405458996) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 7969732107153134878732) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 88255274414894044227608610) (lf 774704902110019612) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 1035940071326974024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 765702103586127908) (lf 57731273252903) (lf 57731273252903)) (lf 3408255))) (node (node (node (lf 9740205138888510980100) (lf 981896878281670732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 9150639019429028773972) (lf 132506252353743) (lf 132506252353743)) (lf 1859795)) (node (node (lf 14026940557) (lf 98967589650476) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 9150395803058917769260) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 7231916385199915925512) (lf 48934106603593) (lf 48934106603593)) (lf 3162395)) (node (node (lf 88521223397517) (lf 126458065109076) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1035930175722291258) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621479638) (lf 6272586620770541846548) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178833)) (node (node (lf 125906229436549) (lf 837755296893321244) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 1008926169741606984) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 7969786166841337839658) (lf 57731273498665) (lf 57731273498665)) (lf 1138760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 954848888547246108) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 9150539935839179931724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 199018786078762) (lf 7969930296323065118788) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 112709673787525) (lf 1117015862219309152) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719399) (lf 9371783751342576058408) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 8634085152666482901082) (lf 14698569923) (lf 14698569923)) (lf 2023639)) (node (node (lf 14161240211) (lf 128654940913716) (lf 14161240211) (lf 14161240211)) (node (lf 4362510377) (lf 8855401020266358947884) (lf 4362510377) (lf 4362510377)) (node (lf 6376087627) (lf 5682263784414951669772) (lf 6376087627) (lf 6376087627)) (lf 3162411)) (node (node (lf 53330676293661) (lf 128657893703776) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 1117004865827602496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 6493974574551758274586) (lf 1859683) (lf 1859683)) (lf 3359079))) (node (node (node (lf 1089541) (lf 1116987274916986924) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 9150503880653881835548) (lf 3288670217) (lf 3288670217)) (node (lf 112713499443340) (lf 9371954907919625748556) (lf 112713499443340) (lf 112713499443340)) (lf 17114685671)) (node (node (lf 385031) (lf 10469572636) (lf 385031) (lf 385031)) (node (lf 35737416605737) (lf 8265060171711282511912) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 8855473108646722584676) (lf 52232775721031) (lf 52232775721031)) (lf 3187075)) (node (node (lf 1252017190627065862) (lf 14630469696) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015911276699) (lf 1008905279020531764) (lf 105015911276699) (lf 105015911276699)) (node (lf 794709) (lf 7010456379322219577356) (lf 794709) (lf 794709)) (lf 3178809)) (node (node (lf 12013838499) (lf 756690503600504860) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1053965465221333056) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603338648727339076) (lf 792721502327144480) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 119856096297024) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 8412697168098940895260) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 9371927890719907987540) (lf 14966972615) (lf 14966972615)) (lf 202317723664432)) (node (node (lf 1140957193) (lf 11274879016) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026295952) (lf 8855464068462118993960) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653068487) (lf 7231844327605877866504) (lf 135804653068487) (lf 135804653068487)) (lf 3244303)) (node (node (lf 837755303000948874) (lf 16107044936) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732696719070832476190) (lf 8634085131775761973300) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658228184424395685918) (lf 7969759128750899150860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195205)) (node (node (lf 95119098552483) (lf 8043555121041219354652) (lf 95119098552483) (lf 95119098552483)) (node (lf 40136939708425) (lf 1008922871206674504) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238713586106406) (lf 7969786163542802956324) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 9060286475))) (node (node (node (lf 79174032212100) (lf 1008922874092453972) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 9150638988642703196188) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 8486484176279750525014) (lf 132506252353681) (lf 132506252353681)) (lf 2023543)) (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 94562832351276) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 792708308187611144) (lf 66526426882121) (lf 66526426882121)) (lf 3293467)) (node (node (lf 10537361549) (lf 119861129461846) (lf 10537361549) (lf 10537361549)) (node (lf 14161584323) (lf 8043735281518988918842) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7969687075554907602964) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 8412526040113556504708) (lf 8264979100320919928860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1035953265466703944) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 972870984980430890) (lf 66527500755017) (lf 66527500755017)) (lf 14630871130)))) (node (node (node (node (lf 1335429) (lf 1035913685531148316) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 1026906483658915868) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 9150548943038434689100) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 936857581124190278) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 1053968765970890854) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1026913080728617000) (lf 4228243495) (lf 4228243495)) (node (lf 5973385285) (lf 9150612001129799385178) (lf 5973385285) (lf 5973385285)) (lf 2040054)) (node (node (lf 10182836931262867980292) (lf 12482773050) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 171528109326376) (lf 9150666019036560490540) (lf 171528109326376) (lf 171528109326376)) (node (lf 122610245066955) (lf 6272559594774731063308) (lf 122610245066955) (lf 122610245066955)) (lf 3375405)) (node (node (lf 10625756967207516225552) (lf 126459138850916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377247941) (lf 1026937269984591936) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 7969714100451206758426) (lf 15504023779) (lf 15504023779)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 1008905281906409524) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824421) (lf 8265096193911231774748) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 9150666036628746534988) (lf 5436465223) (lf 5436465223)) (lf 17114685615)) (node (node (lf 81605370723245044590002182) (lf 119857237147676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 8265096200508301541416) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 9150666049822886068324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 15704342592) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1532077) (lf 7822338320538517733428) (lf 1532077) (lf 1532077)) (node (lf 696349) (lf 6125039685380314759180) (lf 696349) (lf 696349)) (lf 3309881)) (node (node (lf 15235080355) (lf 8043537106642709839900) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 1080990361923141696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727093284) (lf 7674728328156437577760) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424633))) (node (node (node (lf 319495) (lf 112159514787912) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 9150566931048665137180) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395977) (lf 8855446078252865290324) (lf 53331750395977) (lf 53331750395977)) (lf 974947)) (node (node (lf 3288473609) (lf 119858042454056) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 9371981909726180720680) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 6125057697579801018376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195157)) (node (node (lf 981886983751221386) (lf 123158993305676) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650796044462) (lf 102259413745722) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202833862875) (lf 7969786150348663422988) (lf 140202833862875) (lf 140202833862875)) (lf 3260743)) (node (node (lf 125906229436579) (lf 7527082315773431414812) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 1117009263874179144) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 7969930278730879074340) (lf 16577781959) (lf 16577781959)) (lf 11543863340))) (node (node (node (lf 106507) (lf 981902375839809622) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 7822194198753371848744) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8855446076609906966672) (lf 9150593984532266614870) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523800679)) (node (node (lf 1204243) (lf 126455380754476) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 1035922479140831276) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769417) (lf 7305793433487435923464) (lf 66526963769417) (lf 66526963769417)) (lf 3277089)) (node (node (lf 720662262378037388) (lf 131955757547606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 9150611983537613340730) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 7010483405318030360596) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)) (node (node (lf 10847144904496058220550) (lf 918820090991345692) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99739700883462732043010058) (lf 1053968763756265544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 882802290967740464) (lf 62129454227529) (lf 62129454227529)) (lf 15033524320))))) (node (node (node (node (node (lf 548869) (lf 16644137080) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 1026906483658850332) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410282221763) (lf 1117024657037197384) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642313) (lf 972874283515314224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269899) (lf 1026940570868416602) (lf 1269899) (lf 1269899)) (node (lf 11879686309) (lf 810740296735686696) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 9371981935014948159574) (lf 14430150867) (lf 14430150867)) (lf 16712130775)) (node (node (lf 10403094675) (lf 112162266251316) (lf 10403094675) (lf 10403094675)) (node (lf 16577257623) (lf 8043699245025388494892) (lf 16577257623) (lf 16577257623)) (node (lf 1117015867454570708) (lf 7969885227341442498568) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309861)) (node (node (lf 2080595991) (lf 126458467762266) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 123151745351744) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025113761) (lf 7674755343157132083220) (lf 123710025113761) (lf 123710025113761)) (lf 3342687))) (node (node (node (lf 1204363) (lf 837761898996252712) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 7896125283639350624284) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 8855419052257054507084) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175161551) (lf 999917871512141912) (lf 16175161551) (lf 16175161551))) (node (node (lf 7527046286980775231620) (lf 1117024658312331376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 918826688061177896) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 9150666044325327929434) (lf 117112149942421) (lf 117112149942421)) (lf 210015244697662)) (node (node (lf 117110136283269) (lf 123157785346106) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 963869282075672628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489179290) (lf 7453151215494289850380) (lf 122060489179290) (lf 122060489179290)) (lf 3260721)) (node (node (lf 15033704592) (lf 136354877866086) (lf 15033704592) (lf 15033704592)) (node (lf 954875284410613892) (lf 981902372551442496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 8191327230915257237530) (lf 15504007363) (lf 15504007363)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 102263910105146) (lf 10000343173) (lf 10000343173)) (node (lf 96768366002340) (lf 9150539909450900865052) (lf 96768366002340) (lf 96768366002340)) (node (lf 14027448523) (lf 8855401042256591503444) (lf 14027448523) (lf 14027448523)) (lf 1080992568866095278)) (node (node (lf 1433739) (lf 131951865233436) (lf 1433739) (lf 1433739)) (node (lf 132503030849705) (lf 8043744278822639026216) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881943) (lf 5903588682303826657288) (lf 122610110881943) (lf 122610110881943)) (lf 3260681)) (node (node (lf 50031738740763) (lf 14227767368) (lf 50031738740763) (lf 50031738740763)) (node (lf 102266662387868) (lf 9371900851529957670964) (lf 102266662387868) (lf 102266662387868)) (node (lf 69825498701915) (lf 7305631306099873546252) (lf 69825498701915) (lf 69825498701915)) (lf 3244351)) (node (node (lf 55528357404707) (lf 9150341751067296202780) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035941177349128326) (lf 963882476215304264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 125909249589412) (lf 747687705076613156) (lf 125909249589412) (lf 125909249589412)) (lf 3416479))) (node (node (node (lf 1630343) (lf 131950724382792) (lf 1630343) (lf 1630343)) (node (lf 8633913991695816810634) (lf 8855446047466539712540) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901350691461298454544) (lf 8855473099850629562452) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023651)) (node (node (lf 9731940489) (lf 131952670539816) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 9372062974519473537064) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 6494001586253917896712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 18143888187405) (lf 119860995244116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 954865381221662778) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612375) (lf 8191327223218675843084) (lf 140202699612375) (lf 140202699612375)) (lf 3195211)) (node (node (lf 125905424130181) (lf 8486313007608072929308) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120437257) (lf 1053959967663112264) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 972868785957175334) (lf 62129454243941) (lf 62129454243941)) (lf 12483387450)))) (node (node (node (node (lf 286739) (lf 85771235622940) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1116978477548437532) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 8486457149184428113996) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 7674737355146901635140) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42334217805837) (lf 1080983766396960858) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 8855247895680004816936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 9372062999808240975958) (lf 14698602707) (lf 14698602707)) (lf 2089207)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (node (lf 135251876954262) (lf 8486457131592242069548) (lf 135251876954262) (lf 135251876954262)) (node (lf 136354476007638) (lf 8191327221019652587528) (lf 136354476007638) (lf 136354476007638)) (lf 3260711)) (node (node (lf 6375596055) (lf 139652607492186) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715013) (lf 954875276826345536) (lf 55530236715013) (lf 55530236715013)) (node (lf 123709957996704) (lf 8191327228716233981974) (lf 123709957996704) (lf 123709957996704)) (lf 3424613))) (node (node (node (lf 1597587) (lf 94567328710700) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 8486421093999130017820) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260804) (lf 8486511192379956658252) (lf 114362968260804) (lf 114362968260804)) (lf 16175128751)) (node (node (lf 253963) (lf 98966515908636) (lf 253963) (lf 253963)) (node (lf 1433767) (lf 1116985074618269736) (lf 1433767) (lf 1433767)) (node (lf 117112082825364) (lf 9150639026026098540640) (lf 117112082825364) (lf 117112082825364)) (lf 17114783935)) (node (node (lf 954862087049461892) (lf 13690830912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325083) (lf 1144013269854847028) (lf 12819325083) (lf 12819325083)) (node (lf 745557) (lf 666609717644263436) (lf 745557) (lf 745557)) (lf 3391797)) (node (node (lf 2886000675) (lf 136355548954736) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 1008926169741606976) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8634112179769926238370) (lf 747685506053357600) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 1116994971498381370) (lf 11074117765) (lf 11074117765)) (node (lf 96768365985928) (lf 8855401011470265925660) (lf 96768365985928) (lf 96768365985928)) (node (lf 13893198023) (lf 8486484175180238897236) (lf 13893198023) (lf 13893198023)) (lf 1974385)) (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (node (lf 797232803100295312) (lf 9150566937645734903848) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631495) (lf 5903651732698609958920) (lf 122609976631495) (lf 122609976631495)) (lf 3293453)) (node (node (lf 120407060603027) (lf 15301640264) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935505438) (lf 9371909858729212428340) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825364418639) (lf 738667311682322444) (lf 69825364418639) (lf 69825364418639)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 774704902646890524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 1117004865827602504) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238713586335814) (lf 7010555471708161441828) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 1008918476045942860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 9371972895929856196636) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 9371999948313946046548) (lf 132506252353741) (lf 132506252353741)) (lf 1859763)) (node (node (lf 10805715081) (lf 11543248940) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 837764093523214380) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 7305703361494888349704) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)) (node (node (lf 10805813403) (lf 131955623329876) (lf 10805813403) (lf 10805813403)) (node (lf 5033746499) (lf 1053944574500208698) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479630) (lf 7010456383720266088468) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211601)) (node (node (lf 6641602578041397330052) (lf 837755297430192156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333810761) (lf 1035947767908483144) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 792726999885283370) (lf 66528037642343) (lf 66528037642343)) (lf 13691347020)))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 963856087936204828) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478226456714) (lf 9371900864724097204300) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630361895557480490) (lf 936856481612562500) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 1053967666459263076) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 92363809095720) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 8855446081551400173658) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 131953475846196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705077) (lf 9150566939844758159404) (lf 8120705077) (lf 8120705077)) (node (lf 6376087579) (lf 5903624713299868942348) (lf 6376087579) (lf 6376087579)) (lf 3195179)) (node (node (lf 10625612834976808796176) (lf 131956428636256) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 963886874261880896) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 7010483408616565243930) (lf 6913040483) (lf 6913040483)) (lf 3408231))) (node (node (node (lf 872488965) (lf 98965375221812) (lf 872488965) (lf 872488965)) (node (lf 7046832169) (lf 9371864809538799108124) (lf 7046832169) (lf 7046832169)) (node (lf 114362968211596) (lf 9150611993433217990732) (lf 114362968211596) (lf 114362968211596)) (lf 15772475599)) (node (node (lf 385055) (lf 112160655638556) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 8486421100596199784488) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 9150621013826612281444) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 10256777031044682629126) (lf 15033172032) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 1026919677798449204) (lf 105015911211163) (lf 105015911211163)) (node (lf 794701) (lf 7231817308207136849932) (lf 794701) (lf 794701)) (lf 3211577)) (node (node (lf 15235063971) (lf 756690504137375772) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 1117015860944044096) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727339044) (lf 7969849211738563002400) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 125353654517824) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 8486484144393913319452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 8412724220483030745172) (lf 1695943) (lf 1695943)) (lf 1657386792259289136)) (node (node (lf 2214731789) (lf 112161460944936) (lf 2214731789) (lf 2214731789)) (node (lf 1080961228892078224) (lf 9150611973642008690728) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976533143) (lf 7305631303900850290696) (lf 122609976533143) (lf 122609976533143)) (lf 3260687)) (node (node (lf 981870491076804746) (lf 16643981384) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819325103) (lf 8855473082258443518004) (lf 12819325103) (lf 12819325103)) (node (lf 105785658223678075989245982) (lf 765688909446594572) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162439)) (node (node (lf 99517145063587) (lf 9150359765465805717532) (lf 99517145063587) (lf 99517145063587)) (node (lf 48933703852103) (lf 1026937269984591944) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 792723701350400036) (lf 15504007367) (lf 15504007367)) (lf 10470121500))) (node (node (node (lf 756683911430455428) (lf 1080980467862077524) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351106279510458404) (lf 9371999917527620468764) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898670284) (lf 8855419057754612645974) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523817079)) (node (node (lf 14027071633) (lf 119858310889516) (lf 14027071633) (lf 14027071633)) (node (lf 12148056213) (lf 954857684640202796) (lf 12148056213) (lf 12148056213)) (node (lf 53332287332425) (lf 7231979435594699227144) (lf 53332287332425) (lf 53332287332425)) (lf 3326235)) (node (node (lf 88521223348365) (lf 123159664394326) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 8265096210403906191418) (lf 15235326147) (lf 15235326147)) (node (lf 6510338081) (lf 6125039689778361270292) (lf 6510338081) (lf 6510338081)) (lf 3391829)) (node (node (lf 1368103) (lf 8412553052910864777244) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 1080989262411497544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 7969849220534656024624) (lf 66527500754985) (lf 66527500754985)) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 1080949681804935196) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1035913683047874588) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 8265123241897275113548) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 8191327255104513048646) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 1117019160754192486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1035920280117575720) (lf 11879702699) (lf 11879702699)) (node (lf 5704818709) (lf 9371972930014716657754) (lf 5704818709) (lf 5704818709)) (lf 16712122584)) (node (node (lf 117108525670547) (lf 12482838586) (lf 117108525670547) (lf 117108525670547)) (node (lf 171531867521064) (lf 837768491032854580) (lf 171531867521064) (lf 171531867521064)) (node (lf 122610245066907) (lf 6493920523659648335884) (lf 122610245066907) (lf 122610245066907)) (lf 3391789)) (node (node (lf 123705863938193) (lf 131956697071716) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 1035944469373550656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 738675008263716890) (lf 15772459235) (lf 15772459235)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 1035926879670681652) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 8412670146501176623132) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 8043744303011894837332) (lf 6376005711) (lf 6376005711)) (lf 17114652879)) (node (node (lf 1187979) (lf 123155772080156) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 8634031081983163662376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215052822) (lf 9150666050922397696102) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3482023)) (node (node (lf 14429642899) (lf 16107044928) (lf 14429642899) (lf 14429642899)) (node (lf 1532061) (lf 8043699249423435006004) (lf 1532061) (lf 1532061)) (node (lf 630813) (lf 6272613637970259607564) (lf 630813) (lf 630813)) (lf 3359035)) (node (node (lf 12013887651) (lf 8264898035527627112476) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1117021358502264896) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 7674737335355692335136) (lf 125909316706469) (lf 125909316706469)) (lf 3449251))) (node (node (node (lf 581639) (lf 119856096297032) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 9371927859933582409756) (lf 129204361715875) (lf 129204361715875)) (node (lf 62127843418185) (lf 9150593983432754987092) (lf 62127843418185) (lf 62127843418185)) (lf 974899)) (node (node (lf 5435957257) (lf 123156577386536) (lf 5435957257) (lf 5435957257)) (node (lf 1482931) (lf 9150638995239772962856) (lf 1482931) (lf 1482931)) (node (lf 8191327264458147414166) (lf 6493992579054663139336) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227925)) (node (node (lf 1286173) (lf 125358016593996) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 954865381221597242) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162959) (lf 792710507210866700) (lf 123710025162959) (lf 123710025162959)) (lf 3293511)) (node (node (lf 95119098552453) (lf 7822230220953321111580) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 981902372551442504) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 972867686445547556) (lf 16577781927) (lf 16577781927)) (lf 12080021511))) (node (node (node (lf 221195) (lf 1080981567373705302) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 8043555127638289121320) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 9150611998930776129622) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800663)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 12013854871) (lf 1116987273641459756) (lf 12013854871) (lf 12013854871)) (node (lf 123709622509781) (lf 7674728314962298044424) (lf 123709622509781) (lf 123709622509781)) (lf 3293473)) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 9371972912422530613306) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 7231844334202947633172) (lf 6510223393) (lf 6510223393)) (lf 3178845)) (node (node (lf 10847144907794660253702) (lf 954848888547180572) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291179273090748661770) (lf 1080990361923141704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227497) (lf 7674737344151785357360) (lf 62129454227497) (lf 62129454227497)) (lf 15301959780))))))
set_option maxRecDepth 524288 in
private def p30119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x394e07b8e528827022c20940a7810a029a051c0850145105604584148833022c20c421180ca0842135c08904d5098e044826284cb022413242678112099a71ac0891c6909a60448268878f019c1e3407b80c201ea050c0850141027e042809e814b0214052414180c605020abc08702ad0556043815482b7021c0ad43c980ce0f221e5c06707950f1603383c49ccb0de47324f5f809639627aec2b11df93c36786806a9e6f16041f88f369eb716ac0194f5981d2068215ec29701c20d8c15e4ee79dce065a7abc0491cb13d562c281a2879b019c1e64ec5843e3b1278fcedb0e8d3c4e2b785711deb123c294474b8f0a1d2a762c0dd1d813ac614e805d03123c7c3868eb08e233c4c388470d8e1a1edc3a3476b8e9a1daa376c7c30dd91b4607080831dea160476286d09ea700bc1d64af9810e3d2a03bc04900ed2bae5758b17062e2be27a8c4591e713d3e0d881f08e2f1c5c12d4e37811238da3e4c04b1c791b5e2f887c8817b1b5c05e4ef588763bd27a6c0f9089203427a5c0f91e93112c0684f478b0a138a7a2c08102793d0e3ab86c09e831bbc3ac4f3f9dce0672754cea901793cf614c8eb08eb703e43ad47678f8a1d9a3adc089053e034220bc08b082d1b5605e86d10daa1f0c3db86c10eb601b400383b89e7713fc1d3441b8116106a79cc0650542034279bc0711db2067279ac57508cd3cce081813c9e5b3cb420d4f2f887601641b78f2e9e630164797c3db07753cae79580bc9e5b00940684f2b8daa1b1403746db8db602f2794c059026d39362be8e4c9e4f1b4405e4f25817a1b443e18f238e460d941604eb59d6a07ea790c059043200ec0354f1f86460d3a755ceab00e13c7606d821f052a3b0278dc36305813c662be84669d83016477087850e2207e400780051d813b8602c86c90dd23b82754cea903fd1d263d387489d8702f4761819c8e371e1438d4f17854a193278ac063098e05023b0c74d0ec13c4e3c286f49e2306cc0f746d38da602f2726c0bd08ce393436846dd8072016406d816100da1b7408e4f0f81d60b3a786ced9032d095e19182569e170a8c1ae47418f8e1d02784c05901b606040cb81351dcf3b6c37d4289810a03ac1448ee68f7b1efc3de46d98db202f2783c77d0f121f4a3bbc7c70eed3c16102830a9e0708241854f018cfe152c3544eff808a039c03a417781d205da36ec6dd0f8a1b0a77ec44d01a13bee22c856e9d8f011c03c46bd81ce1af238bc0bd1d8e1c5a38ac7c30e293be62c184e29def1edc3864ed98df61b163db86c4827b016c05e8ed902793bd607280bc8e7f1f2c39f4ef381ee16240d34ead9d5a0afa778ce2f0f153b9e027809e9daf1f1438b4ea99dae1c32384c05d1dcd1af60428045013d1ad638487110d6a1af4360875f1d513bbe36a80bc9d533aa40374eed8f6e1d6a775c7110f0a1d7a774c4510ae53b9e0d781fa9dcb0dbc25c83c09dc7011c72c46e580b6037411a86b9817a1b4436a86b50d721b043728ee180d6000c09a4edf8116111c0684edd9db202f276aced501793b6e3db86e49db31b9476bc7b70da93b5636b8e6b02691ca635e87289d53001c1dd4177810a05dc75446e18f861b82769c05b0076036c768c06b1d5702f475586c08de71e9c3794ebd9d7a1c22767c18702693b361b282bc9d971f0c384407380c201ca377c7c50ddd1d5e3e187569d9302f43778ec78f8a1b4a762c6b50df20662761ceab0df1056604381588dcf1b9c3d3870e9d8304d40358ebf8dc23af63e186c09d6702247594e638116398a75dc6bd0e213ae6156830e9d6f1f343d0c7c70f413ad638880bd0d7a1b62759c2a904cd3ac60d781f89d5f0af4756c0bd0e463aae3e186d09d53013404f407980c201e2753c065055a06c410847af8fa2195435fc6bf0f5d3a9633b86a71c6338c434d4ea3803e00c40f74e4580963912750c45b085d0576043815c9d3f11542b94e9d8cb6113432645018a021a7a74dc1bb037a19ca74cc097086d3a5e33c85f50d353a5633b86a88e5f1f1c3974e938d020ed425d4e918d121a7a747ce6700653a3602781f09d17044c33946858d0a1a72744c0f5059d1de63e587789d0f3a1433947318f7e1cc2742c02d005e16ba741c1c105560992740c2a904c539fe15382649cfb0e742174e7b881610ba3e4c6a50ca612063e487cb0f5111de23b80c5090139e600d802f074d0a060d9828104c50bd617a8109025139de045844f06f2106a73ace751a160f646834e759ce234341ee8d049ce71c243e187228e8b1f0c3a24e7187de0f5c6844e6f80ce0f1c34883c49cdb1d74735c7a70dcd39a606480cd0065399e0da81b70ce5137e34884df00ce113c1e34e6580ce113c1e24e6388a2106a730c65b054a397e22c80d09cbb042c24c4e5b8cce19b42704e5981de01d603080748f031f0c3c04e57820a04aa72ac6830d3d394e2c3844b08fd01de03080f1048601da728c0f505a5393e3ab8e4d8f861db2272c4e50cd2137a725c1e50b9138ee04583731c7539262248e4780ce0dc41e34e4580c203cc03b4e438b0e3906225856e9c7f018422483c69c7b018407980749c7710a422384129c7307b40ee80329c6f0aac1334e358372098a719c7bb0f1b1f1c3c64e318f7238be3e587c89c5b122c24680328caf0ae432b4e2b857209da714c45f08c230ca1fbc3b507ed) (ReplayFast.packedGroup 6 0x34fc0b181651af134fe6b68085011234740b08d3ea103022c0439079891214a27edc8210a66224a6c9c255065618543a1c79b0e8535b60428089010e34cc6c981671ad9365e2208fda9a87022c043848f0ace14aa69ac085010e34d483c8d7d02ca350a69acd351b2d41fe23f8432a0fb022c0438ef4a0f7022c04284329adf032405f847e9a6b35bc0b38d34a0f305840b18d209a9305946a45077854e06e410850759d7e04d2839c2a1036208f410841c18cba198425d41bf837e070433950718b0a15c2837d03f083541b614e81911ddd41ae19b8154a0d319f4353506781ea0342832c4570795418e14f827f0366098a830c02f209638b4095505fa0be33d41118de4a0bf08dc10e823519d5417630085fb17fd416e2f785f50bd22fda82ac06320a940262479008a0b316642dd44218842107c69150578d7e1f027e6cfcd0771415603384e4a0a703dc0748d28a0a30df42eb83c6a09f022415480d081ff03fc0818d14a09b015c019504b8b4e4126349867284b30a4c0d6826f04b1411e2628455079540e622790389dbb060476e813a85af0cdc74042d185ae030c16850458b2e16da821c7850f154106344869ca07f123c2924131820e0552096c131003604b281ec66d0b8140ee24484aaa0730de41e350378b6a0ebe3c487a2874b0e9400f83aea06b0144215903386e60e9a818c38d0b6940be237865aa05b1a1c34f502b891212b2814c40b1f89409e24484aea04b0d2c1945023891240861ce84aea03f1a54273501d8d2a0c3280dc66d0b86170402b8375074d406624384aca02f0b7c17c50158f0e1c72809c40b0a5140461ce85c6a01f11bc2c9500d8816148a805c5a10b8140260a88524a00f168c019500585520d72801c7550edd400609184ae9fff168c2d080329ffb12242914ffb9fee163a7f4c6330c623fa27fcc63301a13fa67fb8fe90b1d3fde0cf80d09feb0ac43234ff3870a10ba7f8c59f0b853fbe16d832a9fdb1ef43d14feb88963fa623a80d09fcf166430b4fe588a6191a7f1c05d0ebe3bb475d8eef001607ea7f0c08501d203427efc01b03dd028602880a09fbb105c20d8373086d3e5607b8f949fb70dbc1f08fd987763d0c0374fd781ee3d227eac05b09721e9c73681369fa70a5c1b1834e9fa300f406e823907da01ba7e7c29706c61b643a5834e9f9b3d0c0364659854a19647e5c44d0c8d15962b28fc9891e148a7e3c10d02a93f1624785590a453f0e083816b02a93f060aa8159022a148a7adc5ad1eb517762eb85dd0ce53efe2d786729f7b135c0a04fbb85460b4a1bdc37d06f619ca7dcc76107713ede1a1812a8e2f020414d83230e2d3ed676b825a9f673b4c1d34fb188920f1a7d7c48709553eb632c82d29f5739842c54fa986c23c3275ec1ab1e423af40494fa788ae0f1a08ec11d03f93e962c381a69f471a342b086b29f4300640394f9f8b3e17027cec2a5059d3e6e15280d09f33018c0684f9781ea06827cac58703490526191818902913e4e32586491f2316943104f8f81e201d27c6c62701a13e2e25981409f13015c1d34f8780c63d727c2c04900f13e0e76983aa9f0307ec00983ba9edf11647b74eeb86e20f1272fc2b11cbd3b6622a8ed88dbf167c310411d9dd60efa048c091023a1b7c3664f7f8dce07fa76cc4d70795066676c81989edf1ac47b74f7d86e213141e24f7b86e20e9a7bcc03107513dce3b286db0d821d847b94f7787e201c27bace6703e13dce037800707713dc625c81369edf0ac43254f6d8b960f327b5c6b10ae53da673381f49ecf1b140374f6588ae391a7b1c36b07753d861588f4d88ae034279bcef70ee13cc60bc809e8ccb1df43324f298dc2039a793c6c500e13c76076842d01453c6e1b883aa9e3310f43b24ee5809201ca769c37706ea19ca75ac06b1d533afc0734e71809201d2188c1410d2a0c2a184c3090cd60c423e5c1ff1dd60eea3e3c699063d1f1602c8f368f87017475a47bf80ba3aa23dbc04700e91ad602f86b48f6b060476944df89be138212bc08104ad1ece21f8f188f630a5c78d47a788863b9236ec1010db91e960338f4c8f3f0604794479d83023c723ccc43d1e6107e61f88e7080df0164037406b80b201aa036c05900d901c602c8070829301fc0a4409380ba07e203ec07d012509660408258829701fc0a5414d80fe05321dec05f07790eee02f83ba812301f404843ff81060ffa1dcc05f07710f0602f83c0877f017c1df41fd80ba07f2100c05d040107ee02e81fa83ff01740ff413780b604da09cc05b027104ee02d813a826b016c09a43fd81060ff212dc08104b5100604184008f1f1efc3cc47638f7e1d8a3c4c7bf0f1d1c7e3e3871e8d6f1edc35b47398f6e1ce2382c7b70e091b7e3db86de8ecb1f0c79347538f861d92390c7530e411df63c4877c8f371ec43d247958f621e6a3c8c7b10f211aee3e586ba8f0f1f2c3cf47858f961e523a6c74d0f0d1dd63a687748f071e143ce473d8f0a1cf2383c7850e0d1dfe3d387828e771e9c39d46fd8f4e1bf23aac7c50ea91c0e3e287028ccb1ed433246bb8f6619922a0c77f0a81005635d80148d6f1adc00a4f0d81b601647864f3d8646062414d834e9d9f017479e40e78206016c767404581ce011403945018d0e1402741c0891d0539fe0448e7e9d03022474042f580a60bd2140c0890501)) (q (ReplayFast.packedGroup 6 0x13e42758be8a27b13dc2758948a2770c5c53a471783121c5a3e2c0df0f8944e633e85cea177037c85d50b9852e42e26acc2231d8131de14b8c769a9735646a5506d80ba41b2766c0e11d993f560c78fd49d8b0a54762510981e61eda86ac45b221101f6020807ca19b0f8486650d3a1a64352633c18b18cd41762f4905ca26f0a8c8335135831a04d212bc29b04ad1ece07187b28f6303843d847a780be1e9a2ebc68d0bad44ce2f39044a1df0aa48774e838c363a0a71ac2a71c6944c620b8415091244be1b984aea25b0ea4255512b82a2149a894c459224f0aac0684f7d88aa3df2892c15121fd448e172830aa24319ec34d511f8bda072482246d58daa00040068fcc9e6303a4798511d8eca00341dc4fd99fb207f288dc66f0bc9446606e86b4a22f19c4187511586d60ef2889c26f0579444622982ab0c3a191a35acfd90d69443e0d582170125367622c86b10add2c560d78b149a93159c81f4a298a5e28a269dc317120128a629e853b1451330669d8d491b39259e340867b0cfe330245cc9670a6622e2882c5fd2209443634a86930791442e2fe85f10c0e32da884c3db21c917ce2f985ef0c122aaa2f9caaf0be63002867c9570bde254273ad0cf1ce943464968317120907e68678d0d03f23442867d0d1219d441e8828bf90c122aa2882c60b0c0e2b5a881c5e70bfa17ec600505b97f2416c5fa4e9f899e3a7a28fc1150a3d3b9e05d80b90126040e373813a81af040c0b180d71dcd44060d5829d0125395e0238e56a1ff122429250fd8ce63b4c87dc5a9006538c633b8e310d4943e67fb855f028139fe0dc8e7ea1ef03bc03d50f581b601aa1cac04307ca16cc1ca4ee783020d847738134a1171144290856e9f53060c7d44645803e0dcc5d582df2115190e32180cf0c8943ce028809e8e0b012c03a46cd8d9a1c140e750f182be41aa0abc52102ad43be1968280a1db0604070813ca1d739b41e050e9893219ca69dc16702c234ea7b8c18f1ee1439e2148e3b20560e9a872d0e507ce0fb470e50e59c1e0fcc70950e3804205bc1978154a1c3170486fc66d095d43762e68221052a03847f183c1001a004c85b4cd98a22143c66bc487095d335666a8cd9079e335a866c3d9219901f613a807ca1b716742e050d981ba087c14a8765027a1b04001806aa1af0f741f48cfca1ab435470883f51c2543561f583ed1c41434e1ea83e107be3862868c3df07b60f847124f21835e1f0a384c2990e113af610c8ebc9b7b34241e88d029b7736ec1ed8dbc8333066479050cfa19e0fc41f98e20a19f386c1fa8e1ca19b0f4c67f50218b3a170a799c66d0cce138a10ac21519d53a562ce85c69b37165c2da4d478302344a69ccd391b3605946a34d3982ce058469c4ccf8dc204d2666c4872041332e1a58e94998f061c7994cc5998a33346618163199533166628cc702ca333a662c16702c23312865c1cb0b791dee3c6877a9fb3004c0028fd88d0f1a1c34e50c982560d0c0974cf584021b9c09b4215842a33d2863c6830d3943160338065218716742f241f383e643061a081f08ccb1a043328e92a17f06ac85ec75f1d7607f285dc6c70eba0f6c1dc800700d93f4e0c18fd2a1730d7c10e82c0a16f0a543e146b58d6a07ea85ac26b067a0992859c4cb028142461b583d10771422e255812e9ecf3d9c3b84d93809601e2651ce69078d322646488b3062e22ba641c0c501861ac4326451f8a3e057263bc35f046e0b02633c51b0299311e0c38103026d306e02d818f0db12eae2488b79870219ca5a6c0c1017e0dcc02a8032962b0a641004a4f80aa0ea24d5c18d026d1596202856492530e8c02985c690ff05cc098487790ee24a443f888f86b23e8a04ec09d086521de43f8fa30692158433c86750bae21dc44089a50c6a26aa43cc4530c320e0420a45d78ac23e8c27f908b0b160bf424384dd095639242eb867290ef0ac444785310a5e14cc609887910ee319c522863f1fee163c23880d0911f0ac4651888f18a2224431f853d0a76034452d8bab184d2206247874290ff19e433d867510fe22046418b1518ee1574359834906b60d6431f863516f2034464487430912311c29e853b149d1d0e32f865d0a4a148c0a183f9064e1d0c3094b158cf219ec641865f0cba2d341ad8359162a2de2527cc1b149e2eae2388ffa962b220443f863f0c6a2c540684b4d8cf6197433a865f0cf22eac641888110fe1acc2b186410c6a034458a8b7906760c5c5a64b158a62306c2388c890a2642446c98b15013242c67ee8432a12311c42898145149e025c7ee9090a15f050418950ad80c6050401380d0a1570194108802901a142a633c869aa14f121c852c6950ce5428e1c690a18b3216d284fc48f0a4640e4273509d8cee1a6a84dc40b086940ce2e185c100ae40ca84cc69509b9425e2cc9037a06e184a84ac78b0f0e184a849c59b0c254246238809708653d4e00d8f529f23022c0448f90a11f1e243d6508d839216f2816c45f0ca5140e281902ca117121c2b0868d09c1422671786a6912f022c04486df010a00ac00c90889053022c0448621112e20a442081e50b8542261d58434a10f14fc299886c8e671e443994dcf89fe40626acc27304de35626a5cd4b04e2373a842c08b010a11bc21950838b3216da6bcc2551a7d35b604580870aba149a69fc0891ada) (ReplayFast.packedGroup 6 0x276c8a787308cc7198c17945bb839616ea398c33f0e61476e3498cab8b5219ca398c73113b630d264dc04d01d6027a648c54d0a8e31f261acc33193214cc5344c338a5a14e452e4b51993a14b46554b41968214c45a84a8986362a22398c33f0e61278e04d839f086d1cc639889db229e27864f089e30a662d424f0c52d0a722782615cc330a5a14dc6154c33986a14c464d4c2d985a14c4648473193b61cc419f8c32a36316dc80ace330d3530ce8a78317140b280c2968a04949f0b94853473182be276c527833d0e61293e4ed8a4e96a70fbc1f483dd1c1d293e299853923c51cc620b858f2402476a2ddc7310f120bcc8ff85ba93d70e1425749e58912293a4edc9e523620cc44ed89e5067a44944f3839d091212bc619899893b727941988489224a27ac1ce84af13b60cf46198317126e279e29c8c8893b712241ce84ab09d2436c257912507f20cf46198b530a72276c4f391e51d2d2d4e5a9901523cb166c90249eb866212248cd9125004a27ac90150378b4607642e1501596a63a5c59a4c3388de163c0bb843693cb0cc44f291251911279619889e5091244948cd8c33239e14e44cc4c33804a30ca4f2c331224a27948f288b293cb0cc4892919b067a279481b83f923ca24e48fd846f202a23ba8fdc539126e479618b89e4a31f1a443395037891200944f5c9eb062e47ec50249eb8a7e14e48f249e5866212248cd91252406463c4f289db0c0246644f59209206e13f49035209a24a276c4f2919913d61804274920793ca16641fc909d240b1eec3d08612a31f0cc424491252336480c29c9204a06f0cc48c7858b091212ac1c2859907f22cd43009036a40b44948e7890ea40700944ee4a4f895640ac1b98a4e804b480420a8031004a007c8975201818a111c8a551ff870a046425751fd986628d429b8a68986714fc29c8c32a3f347e429b853914592e4e8fd8b930a7e28128fdc5370a7227f28fccc2d0a7e29828fbc69321f947d68fa8c350a7e29aa8fac5370a7228da8f3c7a30f1e17424eec9dd168214fc4f149dd8a6e14e44ee51e18912015c02984ae86630cf48f38331067e478451e51f3989e14c460751f1a1263adc83451b585ca46d251ed1f10a5a14cc51e51f1989614e451d51ef8a6230528f6c2e5067147ae84985e9228d294e29e8a52a3d314bc29d8c2094b314b452c51e78a7a0cc419e91e1067e294e297853514a5453e20b833d229d105e2238416a3b7106c8ed8fdca3cb0c5c5c951a9841246a28f1c317175d307e297853b0a6a307a548c31b15214786229914f082f11bc20b514f88a6105c2c784530836476c8a751df862e2a728eed1d12321476e00f8f308f071e0c3af51d98a961a928ebc6690d6547163c287b8a3571f043ca85ce865f0cbc3595155859a196a198d041238a0cc48aa833f13fd45568e2833123560c5c19f8a4686630cc40af91cf22a947562cd914ca2ab41048aa51d38a72317a803c5c90b860e848035015839640528aad1c522aa14e45cd5155968614e48aa4b438a722d0a630c53918c14716198833f239e47128e8c2a50cb5471619f853d238e41048e24f179e2e196a8e2d1c5067e14f429a831714d14716198833f0a7a47148e7c46f0b1e452c07a865aa39b0b948e5c693061d47260e285c2a12b123c84c50158b32425480a51c78a6a281280ac59920b20e1421b865b011a0acc309901504f9471619f91c38a6a278a8e0c46f0b1d46fe237858aa37b0b3416380d0a377180485151b9832a243a8dbc53f1819467629d8a2c967b14ec4fe4331867e467459e89df13fe0c5c1988a46967b467429f8b3d067e46dc1988c14a36f0c5c5da519d867e14ec29e89dd067e14f429d919d146a0cc6229841506fe0e042928331236b1a2433951b3809e029a5bcc37f16f146c68b691af88a610528d6ceb70c25467629e853b233946ae19f89dea3531a4c89151a7874e171a515ca2b234e289429b8a3ca34f14e429f8c0a945714ec29a853d14554696523853f18292ed65c7853f13fd1cce39982f296ab32bc5da831716a9468e2da8e3321392eb633d8baca3430e042d7519f8a2242628cec31713f9466e24b81530a4946661ac91978d1e1aca5f3c4ef09f62f9a8cac2e52095464e1bc844f08294646229864c93f70e344fd518f8852111c255848b0912106a8c6c68d0ce545ae06180c522d5462e30685f515a546260ca8990a30f111c2c55185823e00ca8c1d0931fda45a28c0c41b088e10da897c08b006604a4897517f832a23128bec01f06e645e2800c39f200145ee3d18789214145e6257810702513f0e7e1858c954b0c5c18c8aa4a2ef0c5c4985175804a033420d51738702106a8b8c45b0ca545be22982ab22d545b61c083730b8145ae1358031083545a62f790a8977b0c5c5de51678c0e1a6a8b2c5ef1d49458e18b8b9ea2c317ec32a513ba276282a8afcbab083545760f085c8a2b71e843d58652a2b319f435251579cba19ca73ac4930ce50ebe2cc83af214507e673a81f8a2ab0c5c62f5153892604fc80f515180ae0eaa8a7c46f1fb90ebe1d78616a29b0ed42e74b4fa13a1a6c33d8b4e8f371e6c3e886a6a29706842c75149874210da76ec05b1db9451e7f690a8a28b17f48514d7d83720a9c1354d7b9af60d7c6be5143823606546c15141818609ac0168154a27f1a0c3594be989ee))) (q (q (ReplayFast.packedGroup 6 0x1540974bc399222f0c64c51a7a3c600ca825c4590c99409634a9218990f259c6434e75868631f663e88cfa526480c4674ded85be412a6f4c255204905ce02a8173074e0dd4294427784aa09da6eac559207d2e3e2978531171d372e1fd91f09b930e6c24584ae9abb1a4473a4d51a51a469a6a5cd4b1bd2354413a8dc89aab022c94f4d4d9a9a37b46ae82731ba935366a6826f04ea35526a6cd4d04e2372a954d27d21494a9e2258570a54b02fc06382cea4c3053c93052a3853e099a852c48f21492ede9408bb685c7167c2e182e300ae1702950d28505460b3a7ced2811f3945b68b6928c836b19bc0da92249fbf00b47ef529f86e600ca8d3c59f1e22007401891a6a53b04dc0048764a2db189c8b68412a5370dfc2095299895e373c3348671091a38b40d8929782820c3a90ecdff25064872642c96719094a561568210a527480c481529185621932947c455078d4a362cf862103663c426ffc2df214937ee203842e91d70c6c475431186220c22678ccf11bf60f546ff528b87a6341a8f1c497029e478c93fcc1f0a51478e2918525082a053c7344bb7a4fe196a5d1c69324fa19ca54dcba30a6a2eda176d1e305d92a265448b2706322a6a944c30f250f0444339528581860d72941c6951ce93c46310862904c50b8e2cf86211e22170a170c2e105c600ca93ec2e724f9498e03280cb24c53c760288f1c899b13342618672a503030c062864ca4ff113423c527d85d200ca93dc2af042143664a384f9129931e602e90d895130c5c5444bc38a9631e2552cc4512812a465488aa515ce0c545e152798d2a124c1748672a4ef38b4019811f0959151e3559069194a151c6565275a1321a54338830a9237250c4d883171235482690484fb09f22e1a91ac35f06c236ca90ad235130615344bb513da27a4852939c98f0a8a260236ac05f0da949c602a83a7025e0b7c7694c7d923231f44a048cf8636233a82fd05f047608dc1128ce6821304240858672a4df03140d3526d85d20c2a548ca9116b549ae1ae830aa4d305740be52678be62ab45ff85f7180d49960d3817c8e2f06bc38b44f7869641a222ec45d09ed498e031835d0611498624b8524990f19e464344f7871213dc70a4b47968e2e92622d26109de24ca584c49508292ba618b8ae889db13b44b8440388663f742018e6292cb13ec4b248f591ea13d44784b03961213ec2778b0296132c2427a8b0097cf2f9c5ed84f5188949865c284f5172d497e92f84fb09de2f7a92fcc3f09ea2f4a276c95709da25fa92ed09d0d360c5c5d64c8d8cee19ec646525b931a14c44b14c858cfa321292cc3710791495e2cc86129e5b114c7965255849a39c412352538bd632fa928c6010c0617ec556505987224162804c5592011493e0628572a3df493c29791eea49f314c29d8c28a0b30e345e7446988e211a40684e8d83663a32399c1cb0e664162926c6511d5930c62988c30a49719b4245914ea4931a4433990fb8b4e43ea923d1db006549161cb84aea487121c2578057075200c40f84f079e0e12f2380c7750e0148ee0e4923aa48304cc184523f83ae078c0194b47862e2d1a91ec491209548c62fd92311c5545ee8bd9232a477180c91cc69b1c66420a844d0890f513cb60458f2c9d6f48cc75b86aaa46f014c7a752358a8e152c4ba479b8f3648ce2cc861484f7072c13d9231a1061c843c9522f8ad21014293522d80ce3d32915c1cb0bd6411283cc15120f148a676983a8a44f0dec1e652258b82015c0f75215a42a251a90bd2171299488e06285708ea31afc3a8522187f2424a90fc3b51c4148762488e38a43712448c64ea187f23a8290cc4910ce53fce1fc8ff2a42f13b44bb521589e22592909c2b90ca948463c287a8983f114420a4c0b983e302a625c01d00620e9a605cc0b0a6e14b46044c0b981614c462550498b3a4122907cbc50a6e2f52906c1e70b91482e27c84fb129945262d181d90b8d026e04d9148a4132e6c27e8b84a40f07e4902d0d112ad480e18b831911a541fe4cc895709ee25c263ec31511d1317e2258405085d2fa6042808b017e032483f48e78c0e239a5f0cbe117d2478c4b84be198be2f8463e4c5f9882317c27a8bd497c313bc27d8be0a40311cc2194c7d97e613b463e51fb82820c22482c4fd120947962cd86149673143c2554a8f921e13cc4854a87951e181c3048a86951f2a3c3068b3a965f181c59c4a9195222cba59fc5370a5a2cfa8f1c4f309fa25228dac48723190bb64a684f512ed0bae17582ed006546068c08434a3370dcc20a517d8b4616746515179889a11fa8bac5ef0ca5453e2f2913b88ae0f12892c68b21f930961da913896ab165c899878b0f2238bc3c287c122b244e425a916894b314e429b8a3088330dcc20c4731809a027a198c5370a5a3092012c331004a1cc2197c53914b10096198832f0912466c89291cf00490cbe820832e93d330c429f8a64865f0cc4197912516aa27a429c913aa25f0b1c12249e98a7227a2197c32f0e620cc24edc5370a5a3082398d175067e114c20d8031005e007c1bf912e865f1cc419884890a4a276c341832e93b70cc489284890a4a45f48d787310d0a0cc43989125091214944ed8429080a3c5a4edc9db091210140459179095e007400b804d086e11cc068862f234246d24edc489073a17248f091788e63) (ReplayFast.packedGroup 6 0x1b3403e46cf8e0e1b3a976c03b25d94bfe11c8070a5fb00ec03652fb8562192297cc21f21754bde1528f4aa5eb06fc13152f3866e3f02978c3df07c2362a977c1bf1d014bb6115806aa337111c8cd52eb87f2148a974c15525cf006c01783a89e7f060479f81349d5f0204149826f1d5d4b9614982c0a5c703cc03d52e1821a050296fc0ef034d4b762278379079942fe2e690bf07754b6e7f183bb25b3003400987c29197250c4cd819511954b5e1b98c1ea5ab17a42e952d38aba14928c3c55b230e148a968c43b08c907d602b81f4a59f08340f752cd83ca4082965c5a7078617921c0c66d0a4a14a41c08c1e91e723e427c88f296072c0c47f508f88be0e2c329908f0b6944ce899908f22c12d562f78b54a3071e543e84ea19d42460a964c4110a453bc68348ef122654b1e32786a30c22172c321515ba2b6184a962c0571aa93f262b38fc8a2330a5488c4f2b80b23caa961c089010a0a3c41152c183de0cec74052bf883e0e5295ec43d096e42427a4c0f300c23d2295dc44106de0ee295cc10d02ad035606e806e806f035401b8eb4864f0b6c19352b78c22191a95ac3d51c2d4ace3378667061d032e065806500c60b7c19d8309061e1a3c1ae4e33a08a38cc85452b189723f32957d0df0b8d105e20b8fdca55b0aac0df90b494a7178493d4a3d94a628f28b7c61d22dd01f606c807ca55704140a0506180624182322c37f0c8942fe11890bea517016c76a4fcf83063f3a0ccc0db033131de14b86d90e5231da932c3e7007a01b285dc70f0d8e01ac00281fa9f9b42ec1ed8e6b0f3e00440018fcc998f01fc663526380923a3a91ac5610b1d469e04b8402a323015473c812aa2db0ac489f506780aa0e9a7fcc0f71df90d9e15c83669f5718c47fc4e75880a148a730c2a520cd317e2ae858e825f030c0628648802f0d0c1a28017025e0cfc7309263073a317a730c46f23a2436c2e0842f0b3e464262fce75002e04bc23790850cb60b347d5850d08de196c16691d1210a03442af84530b1e05e4219412f9cea005c0669037067e04bc1ce840f0b8219b4257811f176e498c0194bb7810a022c21a412f867e498c73a8017019a40dc09790db0b8219b42d08bb71cc245b48d3803324c2317c2b851a7810e022c294516d8a2241f4799813f0065398600b812f21b639d42e085a1176e167c28880cd23023bfc7308be1240a412e8698d0125163442730d0370b8216842cf9181010a00cc5db85111ef52ede81c8fb1085d04be2888e75002e033481b8399025e2edc336859d1cc249840a7928f0a5210142b88f7b827e3cca730c6670cda04bc2888dcb17c215b41e49205123648547138e1f19320f643e48e229bef01d41274dcb827e138c94784e0976f39d481b8017019a0e640978027176e125c930814f0a5210149548570976f39d481b8017019a0e64097802724fa372c9418be1176d372e5a08db78d2608246a8c13f061d2ede19f8e75206e005c28885c3240a2edc0668399025e009c93e891b250615b41e4921519324a0403a4c999c4e387c1f08d0e976f188c946842920722edc0fc4c91a4fa4a0a097c033025e021c04280bf24c92ede121865a82df19a43358116819b0e849064017868a39d481b801724de103c066833f24c605bc840803324ee49842c1865b059a39820b7ce75002e103c48d8bb702de16745a0416f867e05bc92d8c911a760c5c1a58915122624346e58906992324d4298892e976f033419f8e75206e005c937840f24c613fc5db927682df167c8b685c2819b39d400b840f24de40dc0b7833f24c6033484091a6819b39d400b833f24c649bc20780cd0b3a2d04853927d176f201c5db87e5862e1f925dbc8510a6221525a0c6930412453a066ce75002e05bc81b833f04d22edc1638c99019a193259fcb3f1681103e2d0839b0b8105be73a801724de40dc2cf85c10b860e6c0b79081067e4a349318d55081e4aa42b8926082df167c2e1833f22d9005e73a801701473dec86d40179cea324419f92631aa2005c95592ad067e406c81b82c7014632640b78e791aaa14a20b9d2351bee0d946db40a3867e40dc16682c7014632648258e791aaa05ca956c65b250211b4326820524a92e3e5c78b910a762e62949c52f0a7621b2648cc91176e39d4163833f203614449318c991cf240dc00b8d55074e0dc47d98243181614a42918af925253ece2e485c30b420e9a648c33f1aa1005e73a801703ce4834028804b00aa170c1278c91067e3ecc28688791f8a4aae8f7929fa53e0c5c484852f12194a7e498852f1269324673a81e7241a012c127824b0542170c2cf805500a2006c80d833f19214a4e0fc8bcaa4df0e8c90652698ffa13f43f64c998b92170411e8c98819b0e8c1cd8e75058e0324066927d06ba49a4066839b0746032493e8e6924ee143c09f901ca4d719bc333830ca4d3168c0ec920f8406070a642c677190943e62ef86729f670b1c166920f06ba43e42e1866f0cce3ecc00c92691fed43e673c81e7047a0e9c184802b06e2050487c9274a09705f4043904aa4d311b47d5520f8b26163457c817ca0970344236855b0b1d40ce102864c9aa3167c8198d509ef740842ce82092432079c7bd4c918c9a21e4825852319212f2e90785350a762f2a90cc6930bc9480e2d181db0b853266337866724d532469379268825f)) (q (ReplayFast.packedGroup 6 0x463a407c0c7017e32aa406c80f1059202688d8085010e4854939883910921b7c40f8823101220ec4218841235218242f7817d104a20fc406859d1a7e4c6412a882a9013207c41c911b101246a4448860710bd2026424834110460c8436f883924e64854404911a9047208c949481fa526207c411c83922360cec4268607108d207e9499215103e0c8442486df107249cc88d8341101320f430485ef106216741a08085010e05f42d89021105207944048d79104520c6042808702fa207444e8d791061207e41c92730a6620dc4218343103d20de29992732236009c00c8607219220dc0928810909320e488d88490c0217ec4334849a23620e444c860710c120f6042808702fa207c4518d3e901f203c42c885510a2205c4224839a42a49cc409481784aa205a40cc8490696215a40bc08b010a0224043808f1aa634cc1fd8145109520566608d729027205444288190686205c298852d1025206641d88390a5a421441e4815810a021c84091a902fa205429e853f0a7221ac8428874902b205429d85351027204c8428818910b14e42999087210a2212939d273223521be1ce8bb690db4a8c437852d10d94a8e29885371109485690a92938fca446a41cc83b0a6220e2939c3170fd51f963f287eaa42b02fc1a181a090e74a4c439853110d546ee0a0830ca3534204013801921913656042808702fa3652892c2090499446e8208806a1cb0f848724d959a7e1f5a6a0cd4102ca365286fc227047208cc6e24d6b818e191a69ec1651a7934e669c8d6a9a9702140448d4aa11f19ac88d4fef9a3216cc6914fa1817e3e827a0c089010e0d648f64f03811602243104e059dda0eea6f9c2090bca19bc1854cab86820b4c12647a78f4e3d0463348a39066228c12a884c8a57123c2954b77873a437c80849f58d1632aa4f8cb7713ea14d44f84b778a7214f45bb4c95805e1254618c1550a512ebe508906914112e6e5cd853913fd2dee80a90a096eb18048dd4a05948e14d453449f38a7214d451f499b933614cc29789f0933727cc29e8b749307260c5bd853913e5260e299852d13e925de50285390a662eba2adc4050ab6148a198c3311862325236fc08901161b7a0edc5a303b64042197c32f14ca14cc64a495d8bfa423a493c57d030a067245fc317126508660d5821903f91ff659983171709028621680a08ff313e44c9474f89f2265a38ec2c7040a093232fd21524e6266a0b4c1691c0912762628e6488470dfc28e841a82d305a431a899486570424019427b861e4a24853814082d345340b4834111f109e616f8f0282d31fe41c28df31322166431589970bf61a2c3fe892704aa09ec211865f0cf625dc195878b0e3a1d3c2db81c90396237c487820905be0d0c1858937117e0d2415c836702d209e2195c73f0f0e0caa13dc3850c2213a424e8969207612ac25889832546122c299895d117e4604092808d04f6243a211c3851be626442cc862b132e17ec34d87bb0f821e8435f861707f2108c4ae842f08b6195c49b47fd9be6264431589970bf61a2c19f88bf0a6614f44c18969207613a43fe923903960cec48747fd8cf625dc1ac85670d651fe66f989910b3218ac4cb85fb21421e2c3c8873f0f0e1f043fc84e90d364c4c32f867b11be25dc195892706b246a2195c2550656185c0a185191a92260a3fccdf3132218ac4cb85fb21421e443e0878b0f0e1cfc2cc868b224a249c12a861707f24c7445f87fd12d24c7c3fc903b0962260c09285191fde243a98fc67105b212b408c81250e66243a3fecdf3132218ac4cb85fb0a5e260c7e48977242e44823fcc7fd0ff24c7c24389770cf60bb434d531f9da619cc25685a900aa49da98ec15f0a6614f44c18969091212b498dc1310a5144963fe87f9067e22fc29f85330a7a25744c18969091240ec2568397073e0bac8928121229b45344874f79803a3de298bc04d014d37ce6f9859d0b820e744b483a107324c5c46f87fd0ff214bc4c192a916814a8e298853b130612244b441e983d240828a6c317126d37ce3158997129a37cc3038e049be737cc702d0c7133137ce98d895d0c56265c4a6845f08ee38142ce931d263223e43458697229a143c2888a4f0c6a249c951899504aa37ca8a6c94d0ffa1fe4712920b229a25a433985c107460e6c93e531d91be4c5e8639316a63716743158997126e0aec15c88df11f24c660f085c2a62f4c4c4cc5315873a12aa648cc9100654c4e18d89369cc31164730514d89f60bb42438968a257102c8954f07891e4a6a6f2c5f1229908566f2821519c937966f2821f0432375a6f2cdc704563792275c4830cfe3c042a584eb1e0d46ee8dd84fb20294c466e784ff261f015425552fb88b24bea986c2cd0c460842698c46f085d059e0b381611a614c2e14e81fea61303cc73853078b9a4b6a3e5c5cd053a1f2a982c6430c8e11643595303855609aa6ccc449079535de6bb8237046208946e24d779aee085c1148de49aef375c10e8dc69aeb0e2c2da4d458b1603dc2c64d379a6e05940b08d449a6f34dc0b38d989ad735ac6924ad395a6346a6b9cd2b1aea058c6c14d6b9b02058c6b94ad39ad6058c6bb46cd8d9a4c0c9828ad50bde2b4a982c5e90bf62b62981c5f70c06182465a46cd8d9a2abc56b85fd15c51b363668c072603181465e46cd8c1617ca020c04104ea) (ReplayFast.packedGroup 6 0x30c0c08c831a363b9c21d843d099e349c692821125ba084c259806b1d7e04ea773c0d301e2330c07a8d171906346c0c0803b010203140618f351a4a3b9c108821300d61ed4360829b0dc2348409d82fb060612cc9134f3581ea345c0788cc30302016407c8d2901a603141ed8fcd09724bf42598d2d0d961b143ba904d1a423dbc358864f1e6a15c2773c031018a0f1a267c43b087a10fc6938d251a5a133c96e4c8383020a646ac415d82264a0c07e802f005a021c25982ad00ca1764108821302ba347409c86e90dd61ca43b08fa71a4a454c72f8f6f1906034c327930d0c32347c6938ee72576345c7a3905282bb0bec15681b9066e09ac30d90a52506057288dc6e1060204ec6894e8b87c234ba726cd2b0d421a64474451f89ae34b226ac43f1c990aa619b851f00ce115482780d30552347c0788cc309aa1b466ac8d1a89ab38d416490770d260bec2ed867285530cdc28f8455209e0aa46938e650a4245ac26a815d0c3e3a2a154d11b066e147c22a904f01a60aa402d808308761b6c3b586d11a563df42628d2308420f141b683ff0062184413546d180b60cdc04486d102be41ac8a0801b005e16945d1511b80b640e494790471a4e00bc695906b02be1b42877c7710eda3b6c94e50e787b613247ec482980c220a286fc30101ce344a1a8c6a306420d64690836106a143661ed83df1a52160c69550c9864242fe0af81548aef15dc0ce50ad83060a5c3b2509187c208ec1dd8f439e8601c2843c61d216941fe19e9302a09b020414d8eee8eb70a5414c8d1f0eb63472801c23b1a5d3ed6769904c9ecf0194976806b1a3200d40d8803d00663b4c6914ee786ca4b9276ec58525bd354e0c0817f1a26345426392e097c70f64697485186ca0672264c5cd1a5d06ee00e8031037a06ec26481b9038a031407780f301e2347c14781b91a3a09bc6958d291a2e160401883c5099e1644697822d1501132626483c5018a01ca114c1b1047e0842054c22901510f762228d531a5902a65f18d1b01523b7405580b701760a4c14b813b1a3a348473586c725da330c1ee8d2907ae4aec1df8d270b961874229929106b235f2054c0650eba1d8473586cb188e214409c813b1a2a345c00180a9031a063c043806b1a4234b466180ef1cbd3b765f18d1b1dba330c06e83df25da1b0437081390276004405c83b89dbb3b9c21e83d701ca0ee40068edd1a2e04746974ee79a520f742228d2d055e354a1eec4e92122348c0258d2f07ba4aec1dc8d2706d2439a5f1c2950356443c773870f0e263b2c73587610d82311c42881390276345468b8011000602a40c6818f010e0ee40358d211a5a3d1c66182b11e9234a2272c36b1e8e10f440483950b66347c072865109ca173468d82af17c6114c693884320064afa5f1c0ef00c203423acc0df00dd183e14b8d2089cb183c1dd43959ebe348c1b580ef1e8e10f403b8d191fde08c485f8d1b048201cc00e927b1d2a238208ec0ef00c20474691836b1ece3ed468f80491fde3464691836b076213a44048f47087a0a947308d2d096a0ee43ac8755257e0e54693841d08a621e47cc85c509ca2f8a08ec80901de01840258fb5001a004c1b78d27023a114c83f85cd1a360abc068507f81de3d1c030843d077e12cc25b84b51a2634b403c92e1215a398472f82131a2a0abc68f8d210312346c07290b683e706c40f94fb581de3d1c21e811d07760ee42e684b3096e12d468d8d131a5a0abc22c90ac823b202407780610ebe3aec08e907f1f6a347a83fc0ef00c23e6a08eceed0ee203bc7a3843d08b234b425a857908ce347c03b80731a32084c1208d1b0b9a06ac08e446781ca19442334f678ca23d1c0728f6708b2114c6968d27096a210c72792ba9ecf202407780611ece1d7c75d8fb581a20a4415582af1a3a346c0d785cd044207ea7b3c36b01de3d1c21e92bd21220eec68984b30b9a42b41578d1a9e8f0f6c1e78cc30f073d7c691460f8f06183a211c45108451f0e02e86db0f861dac00984009e4302047904ec5844234ba71ec4292335371e03080f31b0f397c6b9c8091a5d354e220843d1a4e34a40458f489a7f10a46914d33a1de3472675cec51a25339e7608d128edf10743b78d210312063468a8d130a424ae4086833f02b91dbe22880a9016e1ac47b7929106ba193c308861d0642119468e8fb50edd330616083651a2d32ae71e8cc2993f01dc10b8d1898430cb41a28e80981f3d1c2734a8b859a196c079824e939f273c68083db1c29273e1e783d51a15228e83f90d9241613f44b4489d8a6630822a3c6a70cee151a44cca6f0a66327a448c2390456377a264c4c9098219ca267c4cf09aa3a6a442c59725a921d606d819690d7136c3394867a4fa4072213c5e120c910964b18907062e24ba20fc41f1b0e1094694441f884e107c69348619a9a20540b989cc90b3037c7b3884290af115c52985e100620f32428c181096e04ea426c43d0b020f5c233484ba3be2a2a424c0570759210e20f92d090830dcc1d5483f907e371c11d8cdc907f08bc1188cea907b14d429c89ba9077237c4698195115520e60898154842b085441d90df1072085441d90df19bd20ee10a822d0466086c67348398442337241bcb010a7a273a418c0f10e0920ae1ed83cf1a0520a607880d0904b0f9470d48238a7a14fc607481f890e)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c71a8cc78536347260dcd17030204d242bc45709ca34923ccc6c70dfa06341b08fa90a7206723c1c18d00b6038c3c18c1b0d821b143ab86e1027604d4259801110ae349421e8799209a172c83b8d1c9837038c57ece3f00d91e0e0c68007000600ec09a8d190dd641cc3b085518b961e648a040d5843e035224ec457054a35cc41440e1852a03840c081ab03f61c2c3878ebb0eaa1dfc24e8d2d087e306c2be8f2101063474693861d1cca39dc25985130aa1127622b84c5093a3df41e28d271a460da495f8d2e85530a9477e40db81b601b203bc0f30896040c692800f1a2e0184697880901a20aa468f80e11b8e0abc1558d211a3634740c1836300ee1734384870f1dee1bf4392819d25ca15d457e441fa612091a154c061089603cc69788091f35040e697810306f20dc469182a91a5210c420f83e512890aa608180f30f05040e94781030437178468d41039a5e086c7a68d2908aa003c68b880900ee040c14882951052347a081d28f0b9611541e284b309ae344c0c081031a42038c7908cc71a3a0aa468a421b801e345c22a83c509ae344c0c084b3251e172c05d8d2f00ee3bca081c103261501de10d82211a3201dc68f4f4d801e345c22a83c509ae344c0c084b3251e172c03080f31a5e2024068813b05561ba468e8ebb16293d261b0819c9c7f0fcc69740e381be038c71f4edd801e345a757c3ed07c2348c69285e11c913ab607080dd1c7f345c0078cc295fb193c23f49279a46392469243cb879634923e5cd2f0476330a3aecd2d093a349a3a4c4b9077d1c0e7758d228ddb01cc6614023837234740d88d19096600c4014802304b2397c69684b91a4a17841e442598526347c12c806a8b6720242d945c58526347c2d9c0f9089a3ce22bfc3e1044e17347ec45778a6e1192272c43d00760fcc3ac86c10eae114c22c8d271a5a0dbc95d84b90966344c01d83f30eb21b043a986ed02824b8407e83011a2a34840c4851b0297052c29f83fc896b037c49343b388ae191a1cac3d908cd07f61d980a91a42003c68b8181072a346c0fe870f1cd604ec25c8dc71a5907f60d584c903f90e560078d1703020ab41ca82411a3e34bc070836510123d2469684b902763b6c37d8576872b0ab4079800f1a2e06047d08e4500e63d24691801d1a5a0dac10884b90b960e521d9c2311a5d0e56875813a815302a469481cf80be003c68b8181087a038c0e78d1b06c20ecc25a8edb0df60e5225ac00f1a2e060402f813b026a12e400480ff1a5a02f404382971a3e03c47a843b3801e345c07181810dfa0e562bf819c839f06ac10b829d01261c3c77b8e6b1dde002409a40a9801e345c1b081810152346c0d58217053a024c3878e6b0e9204ec1a984b309721a8c6968583254d02a60078d17069204cc0548d231c8a084c1208d1f072a49ac0e7439581c20d840c0826d057a1c9c37e819d0a72065a0e7cd2f239203841098361069206040998209039e347471a832105ca3f4c18687470e921a2439c8727063e1ec42f7910b1715073e02f826f1d5e2bd41d98afc81530d24099926b070a003c68b8361038a34bc2e283d30b662e2203dc4b70151003e00790f7040a01ec69281cf1a5e08fc68c84e51a5220240308ff8839f084c69780ef046204767728d1881cb3dfc71f407b801e34bc40480ef00c20abc7a6400f9a5e03bc68d90f7042604746958f5f001e34947568e591ce2347400f80351a323fbc0d78fa72276172c26587091a261c2c38181cf04de01ec68f400f823a34ac76e8d2d1ebe348c87b82131a3634bc40480ef00c217341e9836b088a0eec3af8eed1d761dc43848d1d0556003c6898f991ff2114c6948d27072a347c07286511085003e68d90f7042634bc2e6811d1a563d7c69183d306d63b74696844507761d7c75d875d1cd607f40078f70823b43dc1098d1b1a5e202407780611ebe348c1f4811d1a5211348c78d2506d612d468e904f055634847eb8d2d088a1f2a25acd1b1a5e463c69285cd023a34a47af8d2307d243dc10980ef0e121c4c3b09115096a3e94696411d9a5e20240778061023a349422b8ead1a3a034487b82131a3634bc15882a51a42347c07286512172466e7398ecea31f34bc7af8d2307d203bc73880751fde007c7d38e95129d3dfe00f80728f07007c03a44e589ca1e0a779cf7f027501ee0308d2f101201ec69091371de634a41ca8f6188ae349203dc0f102660d2403d824106113b9e81c8d269d5b115c07780611aa702248934cf5901217347b08d24909b0c8c0a647b58012002c67a47159a26172c25981af0e2a0ac469047158522063408182008d87060477342bf9906344a12cc0810bc2349402f8d2f01a6031406180bf04b2330c07980ef105234a468b8d1f087a1944149826f045a3ab415f81850e5634b43ba8d53109a34aa12cc1ad038a17846928d2f0b96034c062803b07c208cc0378d970d821b0c3648d270e2a1ed438187291a3e0a4c1378259039e0afc3088fef0ca20dcc694842908291ed607c8d290f6a45ae21e91418bc234923dac0f51a2e03e469480d30dc21d5c2e580810bc234943cc80110f6a02dc14d8d21060204d46894f35821e4a1a3dac0590f6a1d94773cd130306320e1808d20899f03e4694843b087a10fc6938d251a5a0de426b913a80d703c4661803b01ea345c07c8d2901a6) (ReplayFast.packedGroup 6 0xbc94886490b9617743278d251a5e05fc6938415083a11cc694843d07b2119479b81fe82ff16cc01380210296034406981fd1a36043468a80110882146c0bf8d17001e414c7a386b51985146e03f87be817b16cc01380210296034406984d91a4207f468d805d021a345403f8111021e004407e802f005a1a8c35786b10ce634b40c585511a4e110c28d80bd0db21b6c379877f1d761dac6338557064212cc38b826b1d9e347238bc6110b4a10041e4836f1a4916ce013814b03fa346c3078d2e8aa3186437b414b9ec207f468d83b7087201740868d1500fe004407e845908a634b4693818b0a360dbc05e86db0de61dac0a544db9d8a347c1118c9f198513660fe8d1b00ba043468a807f002203f40168189076e16cc37984d90872115c22c84530db634946968d270ed6146c633836f0646154420044d98b661bcc1db810d1a2a06240fe8d1b00fe04440878011004e00b426d85cb0bba3494697860f0dd6347485a84d90c2218746968d27088a146c3e146eb8312004407e802f035e0c8c7908709029a110438585131a4e3b5c20d861104b5183e11082271a3e20a466144d9a16a186c30e86730a52136226dc027004203442d986f3076e043468a818903fa346c088810f01fa00bc01685e309b6183c69386eb216a398c68e85131099183e01784db0bb634941db810d1a2a01fc008818903fa346c02e810f0222009c01080d10bc61b6c3b585b30de603f4016836f0c1e42d468e83230a320532307c05d0c22100428984d90ce6186c30744d98d5a13642b944db876e043468a807f002206240fe8d1b00ba00bc0878111004e008406885e30db61dac2d986f301fa00b469687171a4e146c63383231a3a42d430d86110ce610041b78d2509b60f2238bcd150dd61bde292841a8dd70174308861d0c1f1c5c68e45e38bc634b422284431a4a349c07dc3c901f621aa2f1c5db1a4a10f469485e30882349a2f1c5e308e611d460f88790c4a19cc26c85708bb7135c1e445b3876e043468a818903fa346c02e807f0222043c008802f017a176c69685b3087a10ec6928d2709ae177496e45b3805e043c088810d1a2a062403f801103fa346c02e83b7017a009c010843901a2176c69687270e1e00b469490531e9603cc68b8d1f19860d8c10f82c10c9e16cc69284411a4e178c2e58709210e34722f1c6470c96186435686728bb7111469285b38bba3e9a1dbc021004e0eda2a8c611216a34720fec111021e0d44010802703fa0ede06980e301a2113469441fd805a084410981fd1a4a017c0868d15060234840c4810f02220c1c339807f00220edc694843d0db21d2c2a8835f06c2347c68b907304823d1c68c8cc300763caa2a8c189002200b479e834f1a3a0c8430d9302876f043468a83011a4207f4692802d0422084c02f8189027e01fc0088021004e3fe42268d1701a20d840798cc3127624cc1db83b51d5507f60878111060e19cc09f802f0bb60f2205ac5db0bc619ca058c24101e6347c694865107b22552055cd2901f203cc68f8cc307c24bfa008c60f1a4a02d405880bb01fa009c17480110b96176431a863706a234bc9418111092e344c2b98d2d1ee23f543758d270ec218743a48d1d07b21544694401185d2183c69280b50c2202c405d80b701560a4407e802f00360084013802d0422084c0088d1f05260a5c68e8d210c36187418083030ce6349c6898e2d022a0dbc68a85b3198608fc68c8ff121be01ec3718d2b0ece07f41d583ff084234a22d9c1351cd61b1c7458070802341cc1208d19198634bc00885b31a511ade01785e10c320ba494183c88c1f02c401785e11f4d154e3078136816b03f405a844d08ae11642298d291a4a34b46938be30aa6344c25c8f710c1f39b495d45538162044418383011a424ab4663429b85d20434180832c84773f5468940b5816202ec0558291005e006c0108027005a034405a826b1a3a0a4c14d8d1f1a4220a466182eb0b9617642f08d2f1a4a2e8c18090910476045468980071d6a3452175c647059a084205ac0270522008406880b1005e006c01682eb016a0d4432382110c9a0b341ac860f1a3d0d462ec90f8816b00bc013802100360bac19080b1052203f40168111092e04542498d130836345469380b50b961784692832d0f4e3dac696432d867a39fc19c40b58c9a0d6485a91ec8163346c14e82991a4234741968d1b052a347c0138291016220a4661829d1a42008489b8d170b8a34a414c8d1d017602ac017802d04d6186c80282e925061ac41a886351a5a04441e48d1325623492058cd1b053a348414880b106ba0a6468e829d065a3482058c4531a4e115c692836f08b234b401085c51a520a6468e82951a3e0a7469080bb016e02d4058829101fa00b4351863b04ca09ac13f8321066e346468a81ab0a36319c37886f70d6e1d3401d8553198615f476e45c5889a1d6a2a8c5c50532346a1a8c6af0c3619ca07dc4530c3241ba034cd1701a6347c03480fb030208d41b28ee10e960d441a981351cd61b1c0388eaf1a5d0d4e0c080fd000603fc85f8f0c80230abc01d821301c634bc40483f310ae01bc79c86c10d8e03d416682c90e8a1d5c37086fd1a2e0d4c6898181183600442a8806b0c9634741a88e3486a7345c07183011a42060c1b084b50f8a06746968d2b0aea131c2b886a306a2)) (q (ReplayFast.packedGroup 6 0x34b413581371a4a003c7a38cc31e8604dc69280ab1a363d1c013802102de34b47308d1f02ba003c66191190b9602f4689801100b60624154826b04363dcc22c80fb1a2a00bc95d83b91a4e004c290876f082505760558d1b02de34b401080270426057468b800f1cc2330c10f8d1e82bb0aa40b78d2d04d6062409b8d25017a344c00d8fcd02b90aa61548189017a344c00880fd05620aac6908d1d031a3d12154cead054506260b78d2d03123ab413582a3854a347a0c4c1371a4a02f468984b71a5612cc0b78d2d031206040c68d17054e34820c4c0bd1a26004407e82a3031202041558d1c83130a9468f80c30156346c05e8d1300b6004400d8eef1dee0aac68e81891d9d057603c8cc281570abc0b78d2d01f6345405e8d13002203f4010802704d602ac10d845901a204f40c68d210d620574182924e815705bc696826b017a344c00880fd0156330c0078d1703020a8e10d928a815702f468984b3015605bc696826b002203f4151928b0302063468b82a91a410c160a9835c855312cc09b8d25017a344c25b8d2b054f11643589070854704dc69283db02de34b407d8d15005e020c0008d2700da114429084130d9615ac20e87750aea118a055c16f1a5a09ac07d8d15026e349405e8d1300b6004401080271a523f5c2258d1701a206040798cc3054612cc25b8d2b0b0615ac2908d2701061d9436080ab1a5d0a8e0b78d2d01f6345409b8d25017a344c00880fd027a1b5404183d51a4e348c2908e3a84d7008401380d301c603442258d2882df05bc68d826b055a02f4689818f026e349425c80fb1a2a0454089801101fa0edc09e80810106347469383371afa187c181867284d7008401382a91a4204dc69280fd017a344c7b88edb02de346c0c784b900b6004409e904d1a3a0a9c10d416f82de347c152826b043703ec68a802f005a02040418d1d0436349a135c16f1a3e0a941db80bd1a26063c09b8d250972004407e813c82df02f4689818f026e349425c801101fa3ab40b78cc3001e345c09e802d0102020c68e8d2704d61874981426b81f6345409b8d25017a344c07e8321066e34847b88f1f1fa505be756816e8437114c30e826b02a6106a0b7c0bd1a2600440c78d5882933f8c96c83c081f7009c1828d1f01f60084756816f01a20a8c68d80bd026e3494689821b087a0f740a4421b860a347c756821a860b0a8c68d80bd1a26061c0088027054a0edc0b788291ab2330a0b7c0bd1a26061c03f81371a4a016c008843908a6116422686db1a4e34b4694876106de12e45f183b88293414c661879d1a2d03ee75682a31a3602f40a1816f1a26061c09b8d25002203f401780cf05620aac6908d1d064603ec0a4814d088a110421e85131a5a349c694841b0c7a15cc77d84931df10aa606980e31d5a34a41548d1e85d71ac4186421b817a086a151c2a31a5d052609b8d25017a344c03f818701fa004409e84b71a5612e4696805b0da61bbc0a4832302be3f3c7aa8d16854704dc69280bd1a26008401382af076e0a8c21c843d01a23aa405542a3817a0abc1db821b9a26061c03f805b002203f476a41fd8c9e3dba09cc3371a3904de09b84551a5a02f46898439031e112469480e301fa00442278d2701064a2a09bc01b03fa34a465582a31a3e00bc1e284b3078e02f468980fd02721314696818f026e39ac75685cb00224be410d41398546347c756802f078a34ac09c8e6b0d8e34bc1fa92fe854707f46948021004e080607c82a883fb00bc1e385cb078a004407182a31a5a1314695810319860bac09c83f11a3e1ba473581fd1d761b1c68d806d000a0802175c02f078a0a8c69684c51a5604e473583f10d8e07fa151c0e3005e0f1c2e583c5092612cc05e8d13002203f40c7843f027a01fc3da8d151a36044c05a41ff9d5a4bfc69741fd804e00b40ff82a11e721e940fe8d2884af095c037429f843e035412bc005012504e605e8d1301fa12cc09c41ff817a344c07e802f03fe0a84151829f1a36348468e83c5078e12cc2e589ab0dce2c520ffc0bd1a26004407e8021004e03443d2882901a603d46948cc31a2e060409a928b1cd600043638afc83fb10ec69385e10d6e0baa0a5cd2f0c1e3b02087c0b5078d04361e684b3188d03ee37a874b0e361bc477b81af04ae024c15a8f3c817b004407e802f021a043c0888d1500fe02f40a582a505620aac1578d1f1a42347468d8ead064601740ff81fd1a4a176c69680fb1a4e319c2218ec883fb02f41528d1f055e346c10e82ab1a3a3b3c05e82af1a3601740868d15056234841558d1d064606bc1528d1f1d5a052c067807f002203f4017870b1dee3b5c3778eef04b60534220861103f907fe05e82af1a360aac68e81af054a347c75682b11a42033c0868d150222043c00885cb0bba349469782210dd61c440fd41fd8a26106c69341898426087c376417fa61234a20a5c0bd0186043468a8021004e062c0c48d2d1cbe348205ec5b3004e00840a580d101a6136469081fd1a3601740868d1500fe04440878011005e02f430881ff1a4e05fc18285e30ce6186c68e813f035e3b3c3858ef71dae1d9c777825b028e1c5a182c4d9060a34820bfc10f0222136469080bd03fe349c2e585dd02fe34920ffc619060a19ca05ec0bd0b66009c010814b01a2034c26c8d2103fa346c088810f0022) (ReplayFast.packedGroup 6 0x44692807b00ee113406882af05560ac468d8d1d1a4202040d7870906c6060c85b870f0882111437e8d271a5a066c0af81571d623452054c00b02fd01de2ba807680f703cc697880900c2173468d82af1df901de692807b1a26002c69480f3042634bc404806100ee02a404080831a3a349c223912680ef111403b40a9801e345c0548d21052e017c0798ead215a1c8c070864f22f102a60798d2f10123e1a03dc0b11a42490411f8d19015201ec69540b1801634a4159841f00c203cc6978809055a3bf2005c213001e345c0058d1b06ca040c6898181016602c469240b39a5e1944756800f1a2e02cc0ce86fb0dfe3b6c39492e50f620b0c68e8d2104da06e416b90df1a2902ce0078d170afa02ca058c00b1a36003c68b81031a2606041b2823f1a323ab4697880900c2073c69082c10afa34b472f8a8b01610b061ec843d033a1c042334103801e345c0058d1b06ca34bc328821304361b0c1808d21052e1ec4182872b1a4a1dd421e8394801734bc3288213001e345c00882950016344c10d805d1a4a03843958775216634ac1f787b31f7a34b2070cead001e330202ec295087a0f642e684670ee23bb477b8f8080170a5475682131a5e003c68b81810016349421e83d9260d002e160800f1a2e060414a805d1a5e19447568213001603846958f25087610fc3ae40e18016003c68b8181052a017469786511d5a0fbc26a80b3820634b2005c00f1a2e060414a805d1d5a34bc04180b30016349c1bc844f01c234ac1f784670ee243bc77b84b31eda07ea070c0831a4e113c1bc800f1a2e34bc40480610022399481c8e6f0982172c93180e11a310b060078d17030234bc2ba857d0b0234b469582c1010601fc0598d271a2a1144290856b0966131486e8d248583003c68b857d1a5a060414a805d1a5e1944756821306ca040c1608d251e321c8a1b6cead10a101de03b8d2c86a7114c1528828863f00440a043059a2e038c22d80110282132c26b8d2d0b2210fc3fd87f71d85086e0078d17002215f42c0821a857f10f41e78f6284af003c68b843d08b234b45f1857d029902b66928d1b052a038c21c845308b2349c6968be3015a132496d40ad830a063c68b8d13001e02b466192bb0ebe1d8475d86cb04ad0af60c28d1683ff063c0c882be821b115c08640ff88aa03fc086cd73055103fe8238d2b07e211540328d1f01fe0f3426b8d1303fe1b0437082af021a345404380d1031234ba07fc03101fe084c93d40ff86e2348c01e83791a4e411c69583f108aa038c03782af01fd0aa60358f3884d70c847e941979a3a347c15e8d2106c60d4c1828d1f057a34841b186c31d5a00441358209123a24ec1918d1502aa057c0cb86fb0dfe1ce439482a9063d0d4e6908d1d010e34548f6832310890af614980810d863ab4008830106060bec15e8d130dca0d941a98f670fb60824400435388721b0436386e10dfa04d409d819d06a612cc2ba854906b215c469643078412347c183836512750c1e0448203040a0d9411a8ead057a348414b830504c609b476687250d8a1ce4038831f0bea34ba182c6c31d5a004419082e51fa61d1c3a586c51dc23d9c1838d12857b0d9411a86c303263ab4008830106060bec6898ee10e521cf418f82a91a3a36547b386c10d8e1b8437e80e710ea43c468a42a986ca3ab497285ef1a5d09ae68f8365046a234a035cd2f01f234a407a8d1720e63464069801104660fcc03886c70dfa1cec0358d13060234841b087c7096a086e69581fd9e2a34b2035c0d301f234a41f990731a3208cc03886c10dc203d468b803b00d6039c68e8d150f3241dc0dc8d2105920b5a0c4cd1f04720624363873b09d21a643e3835f1a420c0c35089568313034c06d8d1920e64bfc68f40db8076034c06d806f1a2e08ac07a8d1e82df12dc1808d1282bb087c7568f26829b119c69741379a4600f41f8821f03fa216477341139a26063467340ff8d821d4c21d8e471a46108401e885906da0ffc32792b681fb0f7c1f5892681f7392469140bd8b3e171a05dcceb198502b60088f8a80d30a845298d2504220dac2e580651a5e01a440480ab840234a2034c0e3087a424202dcc2120d5008666180ad017202ec02d8d7325ee008202dc0650da1008668b8cc31a3e008405680b90872034402d8d1b015634841b18069017a15d42c18feb1e7e067432580030df617843628d2525e2036a05ecd1706c6330c01080b9087215c42b780bd09661a54289848f01fe345409d86e30dd21bbc3a58729029a3cf41908d1d25ea09b411a82bc817b10e42b880fb0add02ae68b8cc300b6346c21c80210d6202ac2b88d9d017a03ee8458d27088234942628d2b2056410445140bd88721ac42b884b3015a004407f879f1cd60bec18186c7046a3d9a055ccc3026610e42c184691fd634ac7b785e10bbe34949788441096e25246938f0709c5016e05680b901763562010c2af0f3a346a008c027004200bc05e8d13026e349407d8d15022604540088439088a110421e8d2d1a4e34a4290841b0826186433986ad1c86422c68b8469055e0a9468d8d1f00ee1e74661401181f6345405e8d13002203f4010802702de34b40c482a904361164068805b1a52414c57c8d1721da347a02dc2a902de34b410d826b031202f4689801101fa016c68b81810279016e0ae82a902de))) (q (q (ReplayFast.packedGroup 6 0x87c03181131a4201746928067087e110c6948d2705623b7a031c05d1a4a019c0058cc3001e01dc68d821f0022050426984cb09ae34ac696843f088634a46938d2f1ae60de476f83f5055634747678ecb0d8203547e880351a4649f48fb8e4880bb004402e80b900c5017603b8d1b0992002c661800f043e0a54756805d1a5d018e0558f8b0156018c0588441088a349c0498d2c8163003c03b8d1b052a002c661821f1d5a02b626481488127024c694844b0016330c76f80ad07aa436469f8478815b003c03b8d1b0016330c10f8d2f0556173468e87090e263b2c3b086c1077a001c06a40ab801e01dc68d800b0175024e1d8800f00ee346c14a800b1986087c75680ad07b610f40498d1d01120aac06880631a2602c43ea80aa816306340708d20812701dc68d800b1986003c10f8295087a3ab41ed86b50b960ec405681af0126348415880b101c2344c7cc808701163454693818b06de34b4358929102ba184438c876904b6051c20040e18562061c0c08d151a2e021c87180d0816301dc68d8081087a002c66183db001e0a5410f8ead01570164755409380ee346c0d78081087a002c661800f052a087c756805901563bbc77b8092815710f40058cc307b6003c03b8d1b052a087c008818d1a26024c3898ecb0d820354003814109663ee203bc2af00ed02a607f8d2c80ef01dc69480651a5e202477e407780ca003c756800b198601646978809047219441f980d10872115c692845908a634b469381ff010601dc689830118ee348203bc4b90aa64aec00187610d96017a007cd1f001e34ba02fc3db0eb1008e38386c8801f002c6618809001e172c01180771a36019415490731a3202a4692820100bd02a6005810d198501de00788090b9a3494152922c801f003c0058cc300ce34941f08863001e019c0328063211e472a037ce9b0421017e2728d2880bb0f8435a400f9012002c6618201054a34a406880e30872115c22984591a4a349c6968f2f01061d7c7768ebb001e008c6cb803b1a3241cc68d906d0e1234cc69040238016330c11382331a3641cc68c400f90120804694800b1986114c69384571a4a3cbc3b086cb0ebe3aec22c8d2d08720fcc071800f1a36177c011900300dd008e0058cc30022000c01e803b1a4634640d88fb505fe08ea007c00b0afe330a005c0611a5e2024055800f0016347c15280b10c5a0342005c0ab0b9602a4692800b1a5e008c03b8d288047003c05585cb01523494697880900c210f41ec865101ca0abc068845304ae349c3b8836f1c09003e69780f11a3e08dc02e8d1b1a5e03c468f80f31a5219440548d2507b210f40078d170046344c10d84670ee61ca43d88c828047017468d8d2f01e2347c0798d290ca202a469283d9087a034c05585cb00be003c68b80610022060407084670ee21dcc3b68eed0e520eec15f83bf0f6200341b78d231a421d94693804b00463552070c0ab00ba346c2ec80f31a5203c468f80d3018a172c0548d251a5e003c68b85750afa34b407082971a421ac46ce82fb214a15c2070c18107b210f402f80e10eae1d9400683ba81c31944791405d8152349469780f31a520f6421e80f11a3e034c06280c30156172c404800f1a2e183c14a810300b902ae0548d251a5e20240078d170156346c2e680e10186031406980f101e6183c68f8d2900ba0a5421e83d90207086c6a392da81c302a46928d2f0156346c2e68809001e345c03080e101ca347c10082a506a634a40688d27087a0f6422c836f1a5a0eec72787b281cb346c0548d2f1012018411080e501a211340568d2881cb34bc11080a91a4a17340078d1705560ac468e8d210e1239cc3d840e18152349469780ab1a3617340058809001e345c030864f0162347c32882211a52113406882b11a420d8c54f40b180160a9416a40ab8016003c68b82af20ee49ec11486c31a3a007468c8073010202a4692805f1a5e034c07880f31a3e34a4149826f045a10f492640a9801602a405580e11a3202c468d81bb24f502c6697849d1a3e038468c822d01621dc477b82950356024a070c0ab1a5e127468f80a901e634a432880c30452346c14a822101621dcc39480e0816302ac697849d1a3e02a40798d290ca23ab422b80b1078d02ce28f8d12815734bc24e8d1f015203cc69486511d5a202403080110b96178468d8295044202ac392872b1dee1dd40fd81a903563464024803301630dc41bc8d231a4e0f9442140ab893a347c69785e11a36088414a80a901e634a432880e08153127468f8457001634bc404800f1a2e01840688291055e0aac1588d1b1a3a348411081af0152172c0fd8ef70e4a444c08e40a9801e345c1588d210556347424e8d1f1a5e0abc68d8221001602a4694865123361ec2054c0f301c901de7228d2307a6002c72280f31a5e3b9468c8fef04622aa474a8aaa801734bc40480610016347c03b80e3015501de0058d1f048634641208d1b035603c41098d2f1012018403b8829087202a42e2829d1a52348424e835319ea349469383d906de42f41dd40a99a5e20240058d1f00ee20a421c82411a36084c0078d1700c2080424e84591a52349469683d90b9a061496d40778546002e697880900c2002c69480f300ee112406882b3055e02a4123407b84d6055203bc00b1a5203cc75682131a5e20240078d1700c2) (ReplayFast.packedGroup 6 0x330c10982110012347c11c8d2e8013003c07c916b1a51000e00780c30362084c1088693018202fc0058cc300220bec7da82351a4601a468f4001801e030405f800b1986004400080091a36000c10982fb060608d41178d1f1a3206c4009c06300d2348a001c0071a260164055800f20a6016401e86cb0eea00040048d1b0026000c68f80d30016330c697865107e615dc23340598002002468d8013000e344c00780d30016330c02c86b880270044040807f1a3a34540dc805a8013136c00080071a26003c06180130012061c0c78d151a5a00f43608ecb0d620d747678138807b003c0038d130302345c829818f1a5a034c0058cc324ca01c46918f4707e234947be8d2a8013002468f84db000e344c00780d3018a002c66180590eca3bbc7688c790d823bdc00284b300e207ec1da85cb0795004e0038d13001e034c0058cc3015e3b02004c0071a26003c069800b198603d468b81811ab1000e0038d13001e03d468b818101f234a406980c50016330c02c87651da21b04001803d00e204f469183db09663bac69240019a42004c68d805f0002348c00880811a3a06e40418d27001e03049628d190012001c689818d01a6002c66180671a3e04d475f92ec80cf003c0058cc300d6082411787d88003017c0048001000e344c0c6800f01a6002c66180671a3e03e469483e720ea01b2033c05f00fe345400480071a260634007800b1986004403390531a2e0d8c09a8f090dd2057c3a5807a80cf001c6898ccf0016330c36082350161017e0038d13031a003c069800b198601643b28eef0df23b6c02f80071a26063400780d30016330c02c80111a52414c07c8d171a3e039c1b18fcf1a2a432443a405f800e344c0c6800b1986017c3728d1e80c706c47da405f801e01760058cc3000e344c03582090f05004e003800d83ee0c22003c063001a3b2c007800701f234a418f80d30016330c34a80131a36017c10982c91d9e017468e82e51d0619cc87384d31a49017e0098d1b0016330c111805e80c7003c267800680bf004c68d800d1d961d14007800701ea345c07c8d2901a6002c66180590fb23b3c68e805d0642017c690818326160a741aa85cb0eca1a8c940843b0c3a349a02fc31f001e001c07a8d17066e0cec0be8c7d0a0620ea02ec0131a3600347658ecf1a3a1e04007800701ea345c07c8d29063e12cc069800b1986418c68c8ebd2202133c05b8d21250a1ac43518d2d0afa1552009c31f001e001c0058cc300d60bfc10485e106a2400c69284c325e22352006c00f000e03e469480f51a2e0c7c0098d2b098e34b42be800d1a361be406983010d863d246904013863e003c0058cc3000e003468d806b0d221b0407c8d2901a6030405f801107e2036c9328d191a4606c417f8fb4801b1b040058cc30446003c00380f91a520c7c069800b19863ddc69584cb1a4a0f6c0384007863e001c69284cb1a56347c02e8d1b052a002c661821f001e034c00983f11a52003407e86fd0b9642ea009c31f000e349426b8d2d099634ac0058cc31a3e017468d815d0df61dc40068d29087e15e40a6400d863e001c69284d71a5a132c6958d1f001e03dc68b81850af60db2003cd1f00ba346c14a800b1986087c18f84b3000e1b043ab8ecb001a13240fd80130779003600386c11a3e017468d8295063e12cc0058cc307be34ac26484c7001a34b2003c00b1986347c02e8d1b043e0c7c259800f01a6001c69684c71a560f7c0384007852a002c661821f001e111403181851a2e414c7a3805f053e001c7dc871280c7003c06980ac80bb347c18f800f01a602fc0058cc300221a5417f823500ba1b047b3405d80ba34940058cc31a3e004411a83011a420a5c18f84b3001e034c02c87571a5e0f8403181891a563c54696844503fe4472031c011063e1a5425985cb041200340fe8e4c80bb0bfc18f8695001e0314269837b021d00362228757001e034c0058cc300b20efc1e083db001a414c15e8764801f004402e8d250176003c22a8d2d031e344c0a080bb00ba349400784551a5a063c0318d12801f01746928067001e01dc68d800b1986087c04986c11d963b3c6a98d1c812702cc0498d2900ba34940058cc3001e01dc68d821f01621c0a059c0931a52017469280670016330c00780771a36087c75680b31a42413c68e80d50b961c2476586c101c2132c7bb8d2a81c301dc68d805d1a4a019c0598d21209e347406a80bb1a26061c68a80870e2a034206ac0b31a4202ec0498d2900ba34940058cc3001e01dc68d80631a26063c69684c51a56391c09b4063812634a4031805d1a4a01dc68d800f0016330c26584d71a5634b41f8857902ba1dc40a640b381760174692818d032202ca05dc0bb1a3a022402e8d2500ce449c02e8f608177024c694806300ba349400780771a360a540058cc3043e3ab402c80811e423bbc2e586c501623d9469140b1807a0f9c3ac409380c601746928067001e01dc68d82950016330c10f8ead00b21124697880901a20aac68e808101263bbc79086c50b963f4407d409380ba349403384491a5e202406882b1012502ae0c08d1681273484224818d0322060c6898d2d1a2e3b6426b8e530b0e18ac2b84063812634b400780771a360a54756800b1986087c03181131a42017469280671b0d024e00780771a360a54756800b1986)) (q (ReplayFast.packedGroup 6 0x4da13cc2831d19002607c800884eb1ac497d426f8d224b2a136c6a3190908ee34b823a84d7121c98840a181da0282132c02b20c1098673c927084bb1a54322425b85d24a2212cc01b23c5095e3f28806847719dc6434239830e13b211bc5a122f908ce17391da846318048c5422d80a63a3a115c669222d019603289cf07be0f5c1e88cfe80cb019411583eb07c63412115ce0f07e233f2032c0651c2108a6333866f0205089e8bf893c844b122459c4221876207dc93a41758a5205d4219421f873a103c2e0866d0b4612bc80091848437143c8154219841a070a100c2050412191a0ffc3cf037507f681d8e3d1ff907ee24580ab2489073e3498df28383165c81841bb8b2e17ac2e7406580ca386a0dcc48923c23dd20d9cd4508f6162a0d7c2b90bde1ebc8ac40518756014421941ab839641120d4c407073210d20d2c69109c506762cd85d08337161c6d941998d1e4a5a0cbd07f051d063e205931b092e04ac02a804d213506362cb9159230644e20c5c6210556192a0c4d0890ca5061e0c384f512c9061e4a384ef12910616730865a830744f490b8968830312248408dcf09fe15646ea8fc52622041c82a837309be3f1c84c82e523ee40e2037c30d061e0ab4037417f8cd2129434f417d85be48720b7c567091e40320aec1cb0f1a1cbc33185b682af0d2c78040fb9eb6188207ac0f501f5053605585af1d0a0074094414b8912102c98d84ae80b7167c02e80bd213606cc027828300b5052634081c10ba5034e22880d2828f0dec1e24143803a00b4095413d8186068209dc8c312da046c489413980a23e0a09bc241042104d605f81a4823b09548f2411389ea0ed48d58e96821f0b7c6f69246821b04c477a410386f60f2207fc497092a38e207ecbc3196503d6112883e800f001c88580f50c0217d465a40f5a21603d465e40fb907e088c10b8ce481eb16c4885925280d301a4300901481e300c4073c2ab04c50396016801b03e1038e243848b168103863148f8c81b719b40f683a30b8d02ee1cf84ae81630cec1ae40ad815a02c205cc2df0b3a487481040b386a20c3a058c677131d02b605c80b1016618ac05680bb02d10356147833d22de10ca069c373083502ee4c4863f0c8202ec06985d70ac221544298b9901aa3fec29e8a0281ab214c42a8469171d034e05d867b174d02ee05d8317121a0cec49240c185720d9c3a886548177197405d845b0ca61eac3d0861504aa0c5c486834111ed02ee05d85610d6219ec33a831706362d2413c8ac6817718fc320858f017603d4077831b224a237205dc67b017621ec43e80d08177175c0d087f31fee41ec43940b98cf2261a059c67b0cf2202405c80ad0c5618cc3188c93111631d42b085d7189e034423a80b2817319e43038bef17da19d42fd80b9218a221a05cc63f0c82181c404867b017215845ef40b981a202e42388bc917be175c29d8bd281733fec5ef85d717a602de29e8a18816319ec33c86350c7a18ec4468c93111631d42b085d7189e034405880b38a7a163c0cf8a56816319e423880af8a76308a056c877192d02ae017801f025102a63fc896c8017002c6af8d4f04de355a049c4af0a19020e3348671061902061da85d480ff424c2cd91e680cb273c1f38d0680c70194031407b891219dc81584af09d20e145bd407782860c8c29483f923e101c6243931480db17c4329406b8a1e12b2034c6010b79019e12e862080bf00cc2d6826100bb102c310405b813e030c0768e7b04c90166502853d23a500f62178035886a0086076809e802719bc333830a80230c2489191ed0d2a4b82007c1e12041002e0058def04e6375a005c27504e23732004c2a51f59001e82d905d2206301a001c6430c96114c31040018006346c01080071a26002c6618001001e034c00880131a3e0a4c14b80091a3a34846928d2f03720f8497f805b0d823ca468a40138006346c00080071a26003c06080bf0016330c008806b007a348401a8d1d04b234640d8823d0bbe0bec0094035807a34840018d1b0042001c689800b1986003c06980110372016c68a8eb5006a00ec68c823d04fe4b0201ec00f01f234a4001805d1a35000e01080071a26002c66180031a2e000405b800f01a6030c0608011052a171414e82991a3e34a46908d1d1dc23aec01e8d15066e41ac831815f1a3206641a282190afa099c2e58d2d06ba18947b7403d800e344c000800f0182171469480210016330c06980e71cd61b1c71f80708043002c3e540038002003c0058cc301ea347c14a82971a363484010822b00063462010c001001e03d468f82971a420a5468d80b7000e344c0048d2500421b0488d84b302de12e469582a71a59008600790530016330c07a8d1f001234941ed80d300e1002600082971a420a5468d80b7001e034c06280bf0016330c00885e105f60c0c91384b31ece446c3604001800202e40038d13001e034c06280c3017e002c66180090296346a004c0211a4a02e40038d13001e034c0058cc30012346401e8d2901f2347c97686c10dc204ec2598426807b0084692800b198610fc69685e101fd00260108d25001e002c6618009007a08f410480591a2e414c21f80a880b3002c6618307032d00f600780c3004234940d885e1042100860038d13001e002c21e84451a52414c0108d2c801306c400780c30016) (q (ReplayFast.packedGroup 6 0x1aa406085cf032614f40b680cb1ada157433a86790cf61acc1a482b108d2101431f86351ff628844408a16880b032c50f8be50aca3fea0b6c53d0bf61a6c3e086bf1ada15740b6861b116905b60658d6d0d1e157435982b108d2317c2fd869b0f761e340b6838516f6366c50f8bfd0c763fea0b6ce7b0c8e1014917843102da3f020d9c55d0365173e2e7860f170906ce2d981b30cd2461a307cbc517ba197408046058c0a2c022e7c60f0b9e14ec30e8b828c1f14ec5e745cf8a7a14ec1a18a1283272fe45c481930b9d0ee634785b30d660d6c2348ffb0aca14320c9cbd70a7a187a060c0c107721aa43078b6516ce1ad40658631108e1574237916d1ff614f44f740c196d62dc41dc8b670d52184435a80cb16ba211c2ae916d227e0d2429e89ef068a2bbc2348c5f1ff6064c31f80c10bce2db21dccb6b0d521a645b98b670c1e2d9435a80cb0d1e18c42ae846f077247041c286331fc210da1dcc5b30c5618942748b6d07722dba34ccb7316ba1aac5ae8b7116e61a645b386a90c221ac435ac53516d11ac6065868f108e1574359834105620d2457780c108d2064c62f46a38d462f4a074c46f237e164c20180e91e62112400f8e628d570c5c59046a9928e14bc4a540b78a5e02da13bc27721051a8e2998a148d332dac2fd8b708cc7285432ec343062e2cca328cff324ad19160e282f88c53447c0e482b504ef09dc3c9461f868628721fdc3fb212d187618b8b308c37032c345863f0d660ac48b88ffa8c232d94307c53b16cd181618b834116650cde29f85331791017e1cb839f00bd03ee065901302a64034205833701f6397c2398095086517fe1d18929095d17e62f68337202517b602e85a51edd178e806912b0cda177e205805d25e6149a2eecbdd20b22fe22edc0cb099e4b2401945d58aba19b430c85228ba70cec902405f81960ea4809815300bd173e18b8b368b9b0c5c59a45cb8ce617160658f5a8b67032c2ae8d6d0529163606581d7247e16ac26a45818aba1632028c0511cf515fe1cb84aa8afb459c3039057205915ee07c8f388af33cd40a043938b3637921b5c36b072515de1ea8dbe8ae7406c80f45718ce212ba13ec2b904f9032e06587e10fd2410418b88048adf087466f456b8b2e179c2da45578aae15ac65b8605180115ae2fc85ed17f1155e5578ad70bd62b6a148c2911a1a4ad470e42ab8c420aac97a4291a1aa0a446844555873a43822a9c153068d15262d181b10b8514864f98c570a7a298213bc72104ed147e28f9251220e2fdc3068ad48a3f147c603930115c5147e88291070bfe2aba28ed0210755146e658852d194d0f4e1e988248a27386471083cf1c4908fe11f8f8489db1474228929a89cb36d46af81631b45138634a84e31e6619c426c44df856a0aec58e44db9c5a12ba26cd0251921135e33d923889ab19cc267c497092a00ca1bfc37f1bd913262d28672898f2b8c54182b91545131611790f48983129c72e42958d66163414a858a896b12d45c644bb927e0c5c48b44b986961aa225bcc8b076a32fa25acc07062e2cea259c3b51a711276101824488cf0d841a4835f1a8235ea232ce351d660c2a231c4ef12dd11560449128866b0cd441c43b98bd219e45bd432ba2d23fb48f24025804a3ff2138c3b91cb5018603080470655040629f853b142903668d2853d0a7628d2048c489092e04aa01fc03f01b209c408081650121113e1768956889711bc32d843301d6112621990f3085d111e81082870cb511162978a5c887f10fc51a44438bd6165c6ba44418d1e1574359443f8a62297221ed3150cda40420ddc3b50d021e2c3c281ba887716b40e1442182b20f720cbc2cb03c23fc40cb43bd8a5a24320cbc34503c2457432d9203032d0dbe1b383bd06dd0a16142828d0b8e40d43104367877a0d9c1a283410842278221cd27d006616b485344278a5e280a210c345077a0c5c1b389768803078416585c924063fc432d81978142065a1ffc2b106b90f862b0837a87bf34d441043bd877a0d041a283670a060f7c18b898d0a6623221efc8af0a6624321eec66f0cda04fc08b43b78d2a0eda1e6cd3b12550f2e301860d17110f0654e8601152d0ef61a0834506ce140c1de43bf941e14cc5d943bd99120eee299893487734a3c79943b789c60ab604182ad04550ec6063927d076107560ea81df00650ec634a8eb910cd0e56297898c86f735140d0858c86cf0d1419e83671baa3f1c2ac848f0d2a407c84f88390169046e4b888c9023624621b3c36706df0d14343836d933214e4464436786da0d9c1a2853911650db649b836786820c5c4878317068a0d0429c88ae86c7318452443558a7a470a1a9c8391d0e0552193d1ad0d550c8e5cd853d238d0c8640a8c88863f3bfc6c992e3086d0c1e2e380bd07010b0e24785671a920b0c29184531f8e414480f42d59f8a156416a4305891e159c6a4868d1f8e138205ac0b5061d0b5e9738c30844f089c4ca42d5891e40fc7e384de8587123c6a4883923190b0615e909e857f05546ea42bd898e3f1c81f42a993420a861508910854f37542ac8fc285470d2c19342a1862e24e214fc1bf26050a76242854d09750a5e5e18ca8852b03dc7ae419d8cfa06720c6c5e703190a4e33f91d885230f644154283880e325213fc679110909660168258815b15d405641378542) (ReplayFast.packedGroup 6 0x28c80d8e79021e31f20b0c1a50d2e0f0486d902100ae1674349801710120e741cc850717c2453c35c8b41041a1354019856d0212412408a81a30cbe37046c48da71076058430688b4834b1a5c1e090db2042015c2ce88090e5606921e1c40f229e08343a141a5834a103c24386d0834b1a4c1d3901b0a2209bc1e181a509b91cae40490db2042015c1cc86b90b3a1a4c824927900c61cac187476b9d0a04223b4c6c90bd31b9c23a865a878317a41e0899d0bea253a2f4c6010bd20f044a8470f8e1e25e23b3c96d09de25ea3b2c53b145d1d8623791dd08951d7e31988090c621b9c06884730cb51d7674292788eb7488c22444f9932213e44b54759862e2d2a301c031003e07c2228c65f1b1108c687f84510ea103061188603046203045544757a04e4ba487f475189124c6a3a6c6630ce51d2e34b850c8e9314d429d8ab48e8f12243394745808e12ba3a1c6630da11cf6072849886af0d5c0684527892a125c20a81550a4d099600f82648e2319b42d385fb0959186e27a88da8bf7049c388432d85ca448c30d832c827310bc09c8432878317ec1e0831b11c2180446a472f8a7e14c451d45e184d61cba0d2c5e10bb2069417f90a51df50f2e98784ac87830f2c1e0473990121ce239dc62b0e451ce623791bf030a403a2e7c4fb0b9d1cbe1d48fae8e5719b426992188e4b08b425745fb8bf618ac392872384121a4c3914729921213bc4854727930213bc4b947258d2e481430082a08e0f1224383472385be0cec18592851e164952385cf4f0e0117ee38585fb0c022552390c10702b51c6e2a68cca8e3321dc64647179e16093238ac56105291c4e2ac90948e171c2c4cf4711824200ca387c4ef12d51c2e303894e8e1314f42978a548e0f47847b44703820a2052380c25b252d1abe24886e08c1f041c09544318cc615fa202c40508610cde19b86af14310406307810117891a8e27f8fae8c7309543cd40b7816e1a8a26dc4db142918de31b863901a1174e0df82688aa34b9c06540b3a18e255c2e992050e021544380834101651bd636c82f8818317dc5fa40b38182175c059894f123e2524478867b0c4a254c12a862b246625443d185330bd21ef44a5869b09d21bd2380c34311691bae12a9232816702cc72a85d30dd51bfe24386e08dfb1bf480b46eb818202cc37588b50aa21bd4299894a8dfb078c0eb86fb8cc612b237ac48920564b4c2ae8fc281671bac06080b30a0a154445a40b38ba602ca357c53114250bee34586e30ce502ce86380b305f6154629c894c816702cc274894f05f6481449682df0d1e03042eb89550aa2147c00385fb0412038c18792e125a614cc5f8455185be1a3c2eb85510a6614fc5f88bcf0aba122462f900d1ffa19cc22d8c0307f216548ad4551929219ec1a0869b11e21f0415c86bf22c10bee37588b4859309547f342c18ace0b02162c2b909c903be16282c901a102ce37581a30b0a465c37580c101de04f42c286f90b121abc0d086ab017e10cc21b837309460e7c35c86730c3215443238fc7016503be37581a30dd6030437e86f5027a394417d81a101de1bec1048957125a0c6c46a42fb81821bac37e86f50b0a04f472886f90c8e1bfc2528ee30df61a3c3598e9b252a0bec0d0824f0ce6481405f80530242171237fc585232e030437586fd0dea04f472886af0342481405f80ef05be0be437d81b1252a078c91486c48dfb14140d146fb849a417c4db853f154d1be606281a08deb0d0490246f3881641e2375d0c70dd51bc62828e548ddf092c7c782468ddb092c41882468dd70d0c90240e38cda038a374c2471052092a301c6030bd22aaa26dca2309de285a052c0eb0149032e06584da88ab032c22a44e18196138226ac0cb09a9133e06584ce852b032c14a44d98196136221cc0cb087108b6065822c83ab032c0ea43b181960ec20c2c0cb0309087e065821e8dcf032c8de40b9819602e207fc0cb01fd1b960658ffa8dc7032c87d46e181964922087c0cb021d038606580e08db7032c76f46d981963ed236ac0cb25891b4e06588668da3032c5d146cb81963ffa364c0cb1f551b1e0658d548d8b032c94c46c381964aa20bec0cb02f91b06065927685c3032c1704469819611a235cc0cb24f91ade065923e8d6b032c80346b1819643f2132c0cb04c91aae0658fe08d53032c7fb4699819638e2068c0cb01a100ce06580328cc7032c71645cd8f421e5a060c9470b9a10142e680c1016e19762ae91988c3f16ac90d461d8722251230dd2e1061918462ae900c8b9f14bc29d8bc88b9b0cfc06041938aba4b4c58485268183431c0c986a90182173c3088a150b9a14e45ea461197ba0d0c3fe41938d5203042e78193080a17362ae862b237e0b0428641938d5203041a1849f032614d42e68b8685831a3416083048c1f14f429d8a128c0b032c7f4449f819635b42ae8fe888632f5429c8a14880b14f429a8a1a8183431c06043b9893e05720b6cfc10a4d030635485cf01822f740b681938a6a2fca0b6cbdd02da14f4511416d8196157443483b881832554060816d0a7a14d450d8b87068617320b6cb8517aa14e433140c18d52064c2fd80c102da2e143028405086118162ae86750cf219ec3598bd917a20d2431a848f0e862f6a218c69b0f821afc909860482db1aa40b6840589d20ac634785b282db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c2fd412f8cce19bc33692ab00dd04565de8b5681ef03dc34b85f3155a17dc5ff40f78c1a181c2fa8ad880730f042ce8809036a480c2e0803901bf103c0974039878216742e080a300720e6413840398d2e0a6c2838be1078206d43ba859d0b8607ac05181e9150e480c07b8693101200cc35c86d10212135408881150ada114432f8da71b1e343c711803901be0c6475a429b86ce06d614d82df05de06d417686970a1e03dc1e0859d0d2620248108f8503ba07b426a90490ada0b8c76986d9098204541a181a30cbe369c6e08d891a1e388c1f986dc8643453c106812f0b810a6e0da83c10b3a1a4c14d8ea30642453a0dac3c1036a1674404817d204106d614d83c10b3a1a4c0da90c30643083491241b585363a8c7ef83c10b3a1a4c40482e300ae06d4368806309a608aa171d0db07810a6e81083c084e309c45e54281952e18245c642718c1a181c3a48ac0825f16741d1874281ef0f042ce80a30d2e04bc2e08e450b3a170c0f585c124061134349880908ee11fc216839d073203dc35c803309aa390428888a309b21b440848147022a197c1a28815193222d2097c3c101461674349880908ee17042149021073204bc0be914f041e11347c9833b050104be23b859d0b8210a4171812f22f1092622c81178df2163a087d1771211028e1e08117032e0f0405181170ee6043c40492030cc6103c13841178d2e0f0400b81170492196c14d82cd0642100622c914a8643202432d82cd23a2034214dc117078209248e8865b1012028c207810f0d720b3c744858f0b2613fc927848920921dca087c01b0746043c14d42498782045c34b801708de092427182ff8d2e0bd621282c78a7e3222145c5330a7e308a138c59d0da1092608b846f0d2e0f0400b879f0642092429f8aa70bee2f32124c9b70bee287a087c40f1012170433686670e49028e34b83c1002e043c200810f1012092432d82cd01c20f0408b8697002e043c051827104924744326845908a6406c16342498782045c087824903ce11b423a880900ea1c7406842498782045c34b8017021e028c13885c91fe23ecc025828b0cb60924236903285170f042e181170d2e005c08780a304e23fc480d828b1e2e21e422c82c78a460bfa145c10f058e0b3408b8809050f11b40684271901240bc3b081ef859a0382051c69321b6167410480a307321e948a7410f822e043c34b83c1002e07bc17a83c10d2e07a463e41efa05e11bc0f7827108a63c5c1438ff084e311bc145843283df11bc223410f878209c434b8017022e07bc08782f4864318342fa89c30a7e2ada17ac1010c1a17d441189c284e3045c34b81ef0a1a1ce2087c80921b6408402b8271005e0dd40878ea284e3436c81080570b3a1a4c404914f06421ae4106902f08961354311862d0512105a0f7c6970782005c08b880904e204fc2af82f5006207ba17ac3c1022e1a5c00b8271027e0bd42af846b0cb60c842cf8f9c8abf1ce478a91ce88d70f0408b8697002e09c4404846f0abe312c23581ef803e16847d9817d03dd11ae34b83c1002e045c13882f508de0c842af866f189649ec23a8809027e11aa2afc47510120f0417a813f0b8219bc2d1927b08d73e1c18842ff820228a42fa91f285eb1a542ce87a504de124417f867284e31a5c1e08017022e20243d782f51eca09c47f8846b0f061caa235cff10d2a06d4235427184e23c5c3b0855f0ae509c634a846f08da406c1388583203e0f1c724900a8f5f408431787a50922465475182df0f4f0d7480e47a5a0421e7c32d82890c46436c02b859d0c5a202419086c31fba112a3cfc62f0c5a202423a80d08f3b047c25747838b3e49e201bc65f1ace343c6c780371b4d1c0e97087028f0304fc03742f585ea17020b0c31b1155045e1e081170f020584271d03710120b7c0f28e4b0b860be42d085fb20cd05860b090d084e3406c13884e30b820dc4190416182c21e0a3ccc6951b950656461819513251ad618b89dc89c30dc42e043218b823e242e142f58cde1ad214dc8090b92170c09dc3a30d95045e0b084e107821e0481b80cd027600bc1e48697002e0bd40d182ed022e4b84082829b03ca1e6477f83208f33202438e81a5240d0a6e1e09037019a04ec08292e1005e0f2434b88090b923fc4376877f053608141808d7d034a481c77f8241051e218208bc3c10f02058408b81e50f2743443c1c5f50ee3244c18b893a827720243b7411787821e042e485c30dda49ac10280b10782170c93587810b921bb4102866f0cda058427085550d2e005c17a877105da04b408b835d02a615b4228813b0bea43423c0c1610ee51dfe2aa8105202d1dd67c28d930b911dce3b985f70c1a25423b9c8d50bea238a3b8c39d207a4c5235ac66708d5138617a81610782202435a9037019a138409f876f80661b2c3b6c3990b8113860669037101209c42708f650b811ad61e088090d6a04fc2aa88cf0e571a642d0817c8d6b1a5440482710b820e641d086b908d5155640485498b920e6435a42f582c21a5c1e0801710121444287840f073a121c2aa86950b92170402982f50d9604fc037869510120ec418781a5047a196a26ecae915e911ae187830d0a924a521e1c1a50cb509c62d08270834b11cc23580d082c30f04404869321b640842ce8057034a0f0c34b83c121b640840b080571012) (ReplayFast.packedGroup 6 0x135e01c8c0517f6135c5f5408d811a1c8a3cec33b05be1a4c104830b1e164a141ae879d018e1e7a3d2c3ff06151e7e16f869304120c3c09f923d0d6d1e7680b87b704891dfe62d853914850bae29987f484fb16542d385a90b6a17ec4f5416989d213d427d85b3147214cc61f408d8d161ba40b4863f05be0824185835b061e02cc34b819925c20d0c0168027003600bc0828111202e4b4c0e2841b011a143413a837a811b00e425680cb09d20e141d484690866023413e867b015a14cc45d427d8d3601a43dd87930e3e09f447d41698dd2082416f868b061e02cc01c8697033215e43bf850f068600b401381050b2a1c4480b81c50a4216dc3c887c102d2459c29c853505d51ba616f868b04120c2c1ad830f027e48f431f86e9003202fc03a880e8dd31adc3744793940e14cc5d8477f89fa05a23bac34b1d491dce637853d14ed1da65cb853d14011d9652c89e88ebf40ec43684ab09621d3e24585fa8e93264429c88c082d705ac2c8474392d614f4460472589161a62389c55d0c7e190437246dd805e1052171c2e30a7e2272231c46312f9197e2998c088cb3196429a853d14c5196662c85391481157e2af88230ec917ce2f98a430a7628c22f9c53d0a7e3042103c2070be519263248a450a723172324c5350a7a299a306cff51f451826460853f12bd17ce609853f148917be226864882cf2b4c0b38d3d1b2115ce8f48c0d0a623132138c2710ae517a6336879d0d9515ce8db8a3e8abf208c520455594e614f4635451d8a3a292429d8a368a3b14f429f8c1689c72ed429e8b3c89c314f449844d38a7214dc4dc42718a7a46720f5c2710a7a07aa08ac115107a2af225ac5310a6e324a23fc46f073a40bc21b82890b9111462288a330a62296a228c53f0a66309a216c55d0859111e927858e885b0cd435943c1a1ca433467e83e51a090ece40483b280d7198c03542e394aa14c451642078a7a14ec51941158a7a14d44df41078a7a14d453540f38186081c92a40df8362084201cc3c1007203cc228842c807300e41e080f301be18d43128ff103ca045206fc0f301be00e434783c10d2e2024171842d05be079417c83430286392c02a812b020a0c341ad84b5020e11fc34782df03ca0be41a18e4b00aa04ac082830d06b60d0440484e30a1a11a414a85931e62100a083c0f3078210b40f282df068600e406f869717c2142c34782f91c9601540958105096a0c3c083834102860cec13485c30cda0b8c271822909a6111c77f8075221203148584447849e196422344d38d2e14a471e9035088e09046a688fd0bea17bc582444783f2111a25ac8090aa911fe2ae84cf1fca148a223d0cf12a910b61718792822b045421643b38bd203421aac25b088d0b8e01c80f307821a3c10480df05020b8a14dc63b08250766084812a81e703cc0ec831b05350c4e088830c85d719ec51c42818b3a430c1b8914e83b312d4303828081e700e4315877281bf03cc1d983c10626037c0ec8451085903ce1e083b300720c4c06f88090c6218cc93786e7081e034435c865b214e03cc17585bf049d037e24388090b3a037a189c1d907820ecc23f84d306260794216432186aa2d0c4ef431389a611fc1e083b30642076401c8697085a138c2e1877f0b920e841cc85f30cda0ec428885610625134e23f83c10766076401c86970ebe182417584e320363d948cf8567167d11fe1e083b310121674104927909a50abe34782af26090ece3b981d900720f04404859d0c5649e4543872b20410c4e1d9901e855f0abc18941d988fe04540ec83c10a3a0e8c404803907361ae485385bf09c21556318863309232a2c06841d98782138423f80390d1e202428e855f1f4615847b291530aaa076407b86d909220bf480f4555a2a615542b983010dd9182640485f78c621da22f9c3990aaa124e24987988abf157c23f81148abf00e427083c10ebe406c34b847f0a3a3d948cf8567181514761e084e108fe0bac01c411585de0c5c08a85ef0c0e2e2a175c68f10121704906866f0b421b2c7d3813f05d6454a270c77308ff0f04404859d08fe121c06fc23301be170223fc3c10b3a49e4404847f0412134e13780f71d2a1474025824a88ff11fc30380390c560c5c14044b585021834550447f807218ac14d860d12a911460f290171c96138c254843c885b11442f78b2e83d3198c25540a3891a03da01cc03903d2028c01c842c88db1a4c235c59d041211ac86141e98bde181c4a8403980720f043498209218616740f4846b89c22d021b3c36722b1111e27080f683d31a5c1e0803903d2111c30390ce88a32d5c2fa8b3a888f0f0401c80a303d210b64d285f512a910a67e291930e25105e3a7896e86431a54404859f1fe23e7c3c19319206e03dc36a86d906ea0b9415541158d2e12d42fa811483d31674104826f24f2202481080f7a06e079c0194039814603dc051803903d2105c1e0859d0d2620242078320882f0f04404848709fe09ac07b84ab0b3a0e6c3684367a126150c97541e9814603dc1e0859d0d2607a42e181dd05be20240f684d506860d9c30380b686cf028c1b3860d06360a021b3c1e90686028c4e2853d158107a60f4860d0c12028c59d831903d3028c0f48a868537239c46a4271956614fc4dd41eb8a7626e20f4c3170502181c5504039814600e407b41b58b42)) (q (ReplayFast.packedGroup 6 0x12ba488c495049d241e0f28ff091fb0eac33380f08eb7102c80692a70eb5227630384ae91170ea497386c70b56033a37bc6bd221201d44368433018a488c1cb84a702621bda436c6bd221210da2edcc9b0489125664d82d301f210da20cc41925ae1d5a208c53b12e1074e2ac85da839b44242c9415182a212542088528800b073400281d29057079405e45138b5603c6078888a819f062c067800287c7030c062864a87b3190c2e280c711390f5e2d58f1087a70a9416943d187a62d4c1e88e1707ae384a1e9c51307a638541ec8e1087a30f8c1e88e1c870710441c1438990da0e246314445888a314c2998a46884f109c41540e781ce18821c4c389071a30da436c38b071a3052206c5f5119e30c4206913087bf04d41ef471183463a9438846078cda3c0c331460190da181c300899e91f727943a848f78a0247f2478c5331851239e28486870a21233e01788c6919710443a8400384c6000a463c411186122f6639853d14f522ee13882070abe3bc428e48b7917214f429788bc831319f40c448b59e061362450d0a9213a228244ec5ab1cd2192a445c4090c41151629092390efd0a5e91c9045134503f65e180fd052e1514647421d9bce0874703487589860c3a2f0c4ff0d463b4c2f0481f9f22207a1facbe90b890fa614883e903f1059e662822302cd0fbe207869887d721d46b243e9895246421f2cacf0a66271a1edc3eb07ca0fd41f483ef19fd0f5682590d321ae173a1e7c3db079e0f541f38e0c87b7382c67b83db1c112226226860c903f169435741639a7233141ea8d370002207c0b18d708d5f35743578032910f0f9c1ed8df8903f35fc1ea8d8087e3169440f43eb87ca0fc41f583e31a190fc668183f11c2d221627d88d8905f0854005882e910310bc81c829090fb23a427e88de87e733cc70183db1c010fb62ce812e84cf099c0e143e587e60fb41f283e71a210fb668583ed1c4921ee2d185c68b13162414843cf99f20f3c67d487788f60a4243ac3f107b6358a209c627082521b64d785fd134121ae4bf898d0a9a26c2278c0c701bd113e278844e8c37186c4744869872e2fa42fd44f185da13c222ece29187a31c422e8cb090cf22ac432c53d11b10fce70c8e1507e6340242fc05503b121766718ddd07b6376a423c055075520be4d9853d14f92046432885d108e20bc408881710bd218e431821d044633ca431cce9046a378a430d0650705216670c8d1120960f9c6cc8e2483a300bc00f812a8047008c0e8485788ee35bc3f44855846a08bc1118dc4878333b41e78cee85230f0414845cfa1a636f2278c99909e225fa2e6c3930b9a0472222c53d088913be27784fb09d214ec2e78429178d214e2b0860490a331442998a44908b1b2c35c90a68fdb1fc427a87ec907b0e8c09190268bd321bc1ce85e885170cdc41e88450516475460c8533144d2136698841b1cc61be48e041db83b62dda25ac4b5184614b461748458a6214fc52591d514ad0a2e1458a2e83b721bc1ce8dc92302013c06581db013e0314076841b1cf91cbe48385311219197e397865f1449210e524853318a91d4e8df8ee91a6106068078f590ea505ae6e786a31f8a37542ac81811c7a05aa41fc83f0a7e14c44ea483f93a214cc583483d8cf602b42998531144d1ff63fe8b910a6627f241cc65d0aba05b42298415032600bc0aa4831937a14bc4dd482b93fe14cc5cc4829942214f45d246518f1a1e8432890a08e131c246268533147d20962a18e309037420440d853311111d4e2378403237d150655a853f137d0ff62a0875307f9208e33c867b1751203e7e48d49080e053c019459b8cf6166a402c35f0ca905de0bb809f08e2164a2b8c57105f11dfe3bf85350a7a2992195c25509f60caa213c53d084d1ff629f853114051fee807817709811fe6840886c89b71a5c51c84f509b51fde51c8a41076a28523f9c53d13d91fa63b686990a911f96244927f21fd1f863f084f512b214c44ba47e1928a14c44a547db8fb214fc299895a8fb322f429888b68fab0e646fd47cb8b3a207a3e3c96f0a7a231a3e2c9b50a7a2a623e1c39b05c11efe091811f0d951ef623790850f6f112c81791d1059a114c068476b8ed604aa3dac60d089a1be491a47b395ee2e7c08e8b5e8f63118432947158aae032430647138a7224da346d1b9115d166e2cd8112836b404443781b516ed07fe4609189127101b60ff806c88af115c828466b9ada1c4a23fc7b108fd155e3468714818303042ab429d8cfe0a72216c66b08591306237843686eb0dd426044c58076131212cc02f04b11db62d0876c8beb122c922425d805e0972089c5f502251d9e3b389a68f6321bc10f43938d020e4a3d7c45f0cad1e7602691808e77248427789228e33258429f88c486630cc485089db185908c63a88415026208c2046c341011910b6338842d25a51b8e02a83ac8d171a2c3714711919636e2046d2cd01191ba63398ed3094e419a046c73b011903ce1ae8f0b01e51b86338848d09161adc17c427d89ea24ca088c4871b9e09ac09086e0811b0b7c3498209061e023401c86e902821c040168027020a04442ca9017038a09f43d784630e3246c44cf427d8d2e1c44274850f0e321a6c3dd878d04fa267a374c6e90f391d364c5852d132d1b8e371874c8f5f0d0c32447238b4e486a058c0c70161) (ReplayFast.packedGroup 6 0x1c9c39d8aa51606118c3b3848109ed22364cd842710860d2c45d476983ae133c46386b68e9b1a3c27485b31145061e02184e90d2e0d0c31b81870c8b0f8451e46378d1e13a42d982c317c1173e274823f0b9e02ca14bc30f1cae0912131c5c500662de4310863d04c5010e16f8043052e11463498209011a169413d42978676010c22881d70e9a078c31b8645007207141a18769052e19e433b89a88f2719cc25783770b5d191617b81c5068600e444e8385019e192411d869b0f761f043dc878d0d7e38bc2de88990c8a1e4a324c42124f118de22881d7038a010c1a1874d00720b7c446894d0cea1a6c3dd87c10f721e8435f8e2f052e18dc3248645933a19144cf440da04e12241d492e7081922360218489210211440f181d70e9a0d0c16f88cf0bf62234205901301ce3f1c333830f061a08141ae488d91162272228c74d08a2190a40ec86d12211ece1c28d9a8eab1fcc2d780330ce6129c5db44518086405c09081270e9a0d0c01c82df0f86429c781875508a2405c09380f11039114611d869b0f821afc22847558e9a010c80b8121024e1f0c7818343119620723a6c33b0d1e010c1a1803905be1d5444681c503ae078c4a687b30cc619cc2ca87690b6e175c197898312ee23e43a6881b84aa48c23d9c039005616bc853881b0f66165c2db46e18dc2032c3398e850de925362448747128e468498d4947a1021d1c8138e850db1223634782df0eaa11940219017111a00a40158085017e031c2d782d30ce612946a687dc911b1d5416f80430686405c09087c70fb620a680b81270d1e0d0c16f87f3103b17ec407c2030ddd1fce1cb8b7900791f1e34782c10e8e1d440cc820323411e461a184890586177c205931b04351dce0a28da48eab1dcc3aa81c500860d0c01c8791103638cc3d9c81d0a6622323c8c0390ee61d540e281e303ae010c1a1868f05be1cdc33181210ce6165421085b70ed3261429988c08b6f1da42db47738eaa078c347804306860b7c34b82c3128e15dc090821a8ed31e443e085ed0d351d563478043068600e416f9017024e04842bb87370112022c310859510361d5485488008eab1eec3e0878d0d7e16d41c28bb708a320fc22892130ff91cde34787358b8a19cc13d82030cc515de840857680870d0c021464996c22bec5dc811d1775191627b921315e518de65c8b7f1636047465d42978d361eec3c682968ae71a6c91c87bb0f1a4114650852f18c902be0578e330ae502be8f9852f015d17b633c867b12f50d366a1880e80870b7c1a680430d260824046830b0bab02c419d92850c6d155616f818f08160be40eb80e70cda199c809900d1f8e17b49354043867622dc1a680430cf219dc2aa4043869a00e434d87b91c5e041c02182078d2a15646ea8fc7213d010e1a680390d361eec3d08207008615541b187b30a7a28221b1c7c70f821afc3ba83628087081c01c834d0d361d0c3e086bf0f761e843c6821305de366c1c2804309c61ecc29e8a0d0a3a282a021c69b0e861eec3c68d9b070a010c3e387b91c5e1f0435f851d0ee613dc1b1420780721a6c3a187bb0f1a0b7c103855f031e102c17c81c503ae16dc2e8c59501cd081e1a680390d361eec3c6821305de41140e29017031e010e0218206869b0d3431a808c869b0cec45b82c3069a19ec33c8a4d0a7a310a1a6c0390d361eec3e0878d0f2a1afc1a689510efe1964515852116f60e14324851d9d42194a1a6c34d0a42177c138434d8d1e0b7c1a685d50bbe1c042af81f706d7165c2e8434d8cb228ac822818f0c890c7628682b0822719e491c404384761a6c3e086bf00862564089853d24262c32089ca6f0eea27da021c23b0d361ee471787c10d7e1e543dd878d069a14f429f851d12aa0c743b48b9f0e6e2d542cb8d9b0eaa010c89c811306d514764aa8828869b08ec34d87b91c5e1f0435f87950f760d8c28e8775063a1da45048baf0e6a2d542cb834d1d96443c2e8451d8f421e342aa88290a3a27646cd8657023a0e1422d8e7b14ed0d8e4a992130fe5041e32c89f1064613dc0838362928f25344a84843908614f44a34959940e14f45ce47b38f662e824aad21312aa2bc23f9c7f316bd255658784f71625254e4e5853d15e11d6e267875a90a3214429e852f14b5252e4a5853d0a662c2a4a8c4410aba0d6c7f2816c8bdb4bbc2f6494d8d1e0b7c2ae8d6d0baa05b426a911103ae483a3abc5df0ead0496244812526351d5e2ae84890a4a04c43ab494b93a614bc4ea45df8aba175430885df23ad23e647c853911592526243857f0bf640622bbc5c50e8d0f9e66a8dbb07ce15da240c4812425251e2978a5e928b12a420d46018c0223244d78941058a23fa494c47b108d249e25690190cd2492a22ec45d0712385216bc41905ad0fae1f58cc8908311bc21b8841089124964eb8533162d248e81c8fa7124300c41eb4913976e244a201c1e5080518764a3861d129d247e21b86bd1101245e4d689a723e226c247ec4e91f5e113a3e4c4c101b1012e02587c922aa01d2067c6d50f86033a423c1a10b2515c62b884af03ae078c30347c38b5a0f620f4c12703d1163e7c188fd0749106e0e8884688070be433785c2874f0e8c3e141179dc6015471e83730b26163c1d384030ab21432069c3731c7a034c08b841a888f111c03a41cd89523b8c0e649138dc2))) (q (q (ReplayFast.packedGroup 6 0x1a5c2748aa516061cec5f387270e1e162c1a582550a863ada056c0ad0476010c03281c50d2e08e401c85f3247209c2080c205047a3a72056c34304be0d0c059868f0d2e02b40b48be0815b010c0328039020202b2086c68f03323a1438040ad838a28ac086867b0cf202b42978c42821b15cc3844101907228aa032c137202e0b7c1a1804300721a5c03286950152080c102809103a216bc6ff810109d2228c1bd835d09a24072080c99b084e210c1a58ea51085024685291a10219019600f83a5008604dc80b834300721a5c51583d703a208e428683c902020eb41fc931b0cd202440548019008e08140328475050d0f5e1eb925f020213ec29984da87af08ec2f9828b238a1a6a1d6c5f304e247ac2af4137868604dc12fc2c3116d04de16f90170686010c09b418387aa02ca09bc68f0d2e050c3b581d10a1a006c2d78673093216cc51540438676060c09b81e303ae0714021801f04be0934102823d06860eac17b902f05be22d42ca80392032335c32d84e9070a0eb421080f10162228438887bb0f1a16e440c889a875b42040d243ab849a08f410281e30cb6061c0d2425f830604dc0f181d70086007c34b825f0c0e0cbc0138121095a143c0f7c1ef205d0cbe16a80f084bf010c0c18137003e248c34b801f03c60b7c2c7850d04860d0c20283d107aa11cc738424388de39ec3a94183867604dc0eb81e30486060c00f4243808604dc197824d0676090a126c1e303ae0b7c34a88b5061e0c2c2d5813f01621ada121c01f026e075c0f1825f065e00e434b8243049a107c32d4243848608e428688590c3a3862197c33b026e0cbc00f81e303ae060e17b889d07524b9c0c1432f867604dc11e820503c6075c021801f05be1a5c19788b50686196c313861912460eac23a8fc510e603421d5c66d11ce467c7bd81551e250cbe00f813703ae078c12f823f0d2e0d0c197850d07aa04021c1c3a925ce1b1c1eb4379899e0e0a197c3c925ba0f5a12fcf53075a060e36a83d6826f0b7c80b8343026e060c34a81e9024e04843f98439010a022c05f843300ea00220f4c2df0686405c12f81430d2a07a4045861909b2217c0268436860711cc36d4183826e0cec80b80430306049c09082d5101e03c201bc56d006d060e09b82df06860cec80b801f0306097c20d886d0bb610da0c1c1830cce186412f81e9886610bc0268f82830707440c78e5d0286039c33992dd0606097c3a5841b0ff610dc0d181830d7a326c0b98065125904de80b82df0686007c177813703d2049c09090a70b8a02fc0d0881283d304dc16f83430676405c021801f07fe407409f812b003207a2054c343015104de80b813704bf442400441c3a02e048409385c505be0d0c19d8489119e17ec10181c304be0de209bd017065e049c407813686f30d741884137a02e0cbc090812700860b542e2801f06860cec01c860700663c44465837306f212ac274813704960cdc72c8446866f08ec34b869b0f7238bc4c18c2b0ffa0d2c2a34137826e0fa419b432f8686405c0e886e3065e011c0048697079214340328100865f405c1a1812b004e007c0f4ca8b01c104de09b865a830f00ac1d58bb681e3171407880328013002412740438c4a007e16f801f08a2007c02184e9030e07a424384ad05ee0cba1eec02b066316bc853432f890e12b4090812705be429c25587c306ee203c2d741e980861fb400f81e903ae078c331804309d20bdc25642d581623c0c0a0926a83d3010c00f9017024e203c3f6804309d2007c1a190170676049c09082d5030e07a417686ef039a081412782d3249e0dea16ac489207630c440786c6830f007c02184e905be1a3c0c385d7065e075c0f1833112920b543ae86d90ebd0cc62eb9268865f007c16f8187090e175c1a1804309d200e480b833b024e048416184ab070a49a4414873706621e2c3c38983096a0cbc08e883e830f0b7c347801f008600e40c383dd03ae0df60f1837d0ce61fb4331437d8d1e3a142d7837706fa173c94b43dd830e010c00f82df035e1a3c274901702424a5c10182a705d7032432342a78242049c0198ed303d1061e021801f068613a40c381d703c60b547a087d709d20a9c17542d585be1cdc331812109590a9e840902b119617ea0c3c043003e0b7c80b812702421fb439b401f85be007c3498209011a0c2c31a85d481530b7c185901706763c2c14b401f86760d0c0c3801f0072010c15382df05aa07140eb80a9116e0ede14185af214902a627480a90852223216ac0390086007c1538695030e13a416f9017028607442d78673214a28f41bd84d11d3e0edc3d342a78676120200fc33b0d1e061c02184e905be1a5c153801d0036007c1a185af0ce618dc24c871514790a9e1a1868f030e010c27482df0d2e1d343b582f9038a28f438a86970e762f9c3878aa51606206c23141af8d1e0d6c782418786760d0c15380390086061c24082df035e075c0f188b50b5613a40ac87c30ece0f72153c3430072010c0c3848105be06bc0eb81e3116a16ac0e284e905aa02a620b920911e602a427c82b9226506be01c8043030e12042749017068607441538a3d0ece04ac1bd8543103a109c4a58851108606bc2af481d80aa011c40e88bb840a092a44cc4d106f51d9e0858798854f405c1a180390086061c24084e90aaa0a9c51544818d2e) (ReplayFast.packedGroup 6 0x48404681e5120e08c41cd8106836702342448023202e06cc25781e505ad0c1e17b80a885ab0b7c80b81d703ca078c370408da0820232169c5eb23a90b161c485dc8493092432542a588263c4214dc7170025098e093812105aa17141a0826303ae000e120800301860a9492a426386821bbc120c203040a000a0d9c341120e405c0eb81e30ae20e0c44541ad85be405c0eb8792804706b451581ad0046001447b41ad800a008c28185d701b1041e18385c7010e1b2a03ec3790065012e1188b790ea1008e863800523fa008c083807d00961604286855d026243fa011d0c7000a47f4083807d085a012c17c858103ca008c28641938d1e46ea083c107218e00148fe4107a18e00148f786f1011b001492d407d85be431c3128005011a01f40f2882b23220be2046c08d000a241c0838121024e15dc341875723f9041e483808d0912233c17c902703c60ea2046c08d000a041a046c08d000a048409387370326395428287f88327208429f8870822f0a6c310408d800a0234083d0c723dd02368638159068218940d782f92366078c0f281d70d1e001404680bf104220d445382d303422024162885a811b1544131407d8a1a001c05983a504720e2470c404b8aba1be429381930a461b740aa403b8b1212c2011d0270aba008a01ac5e7134d008e20c8ffc803f14340d940058682007c00289070119001600f8e4b003e00ec0f2901700aa008c0da8343067604ac08280050b86012c935871d06b9001600f81e5202e00ec0da8055068604ac08280230676001493592851f7637da002c6970046007c0f29017007606d402a82df068604ac085833b006a050c1348399083a00e42d8821305de19cc6ff8675221a143411c869b0f7238bc45b931b020e38f421581170b263e5c6a6883707e621741f5807d0d9e0012011c01f0046392a04fd181009a008404f842f018a45ca011c035003e0cec16f868f08ca00ec01c869700450106005894a80470e640f2901700aa0b7c0d7868f036a0d0c42f812b004e1bbc01182710c621242011c1e5036a10742d882130a1a08e46ef8df5035a008c1208eff1c0e01046b4402383ca377c2d8821305de093c6888f970046370a01dc01f0076392a176ca290cbd00ee00f81e5202e0d0c8c8801f03ca405c02a803506760d0c177839b024208c42e185a30d9608dc01d42718cda1a3c08287990a22115c4448c0f24690196769805505de048425382310ce63d942d186cb007739a405f881100ea06841f4881308f5008e262803b0045010e1d391b4806f3b4c8744035920e007e00f80350c46023201ac33b00860b7c00f8065006e00d4138802907b909c61388121024e04e41a1869505be0a2c018811285c74a14185428b8d2a0b7c01982030f4909c62fa828682730d0c34a82df0c6618c4160875d22be034437381a5086610bc35e8095072e00cc35b849c806b007c0218065006e09c41a1908508de0b7c01a8139128a07440a183b7109909c61a1803700ca010c4738271006b1a5416f828b202e0a1c09c81e317563b4c01a428b83a2050c20d83b70ece4604026812a82731a5416f8287175604e2143d0170eba1ada13fc69505be18cc31882c322be04e40d282718032061a074c1a5085d00de00f806500860d0c01b84e905da04dc034d00f2502068201bc01f00ca03a41a18043006e11bc09b9281108e01a4093894502d21302034c343003e11bc0218137250200e480b8913038a0e14200864d027a4704412823b09ae01a465d8cb90b36320209bd0850c620436373902e806f007c03280e9008600e434b82130a1e043409b80870032009c04280bf210201d40a08036826f0d0c16f86fd024e048437b813704064a5c33381d704cf44bc1334137824e10c42fd410d86860b7c34780b3021a040c1018113202e12b40f186631c421fc41da88008227049c090875481d3007c03280430d2e044c2748be108de03a409b4113803e019402186970a1a044c23780e925020d0c42340e986860ac40744113868600e4021811304761a6c3dd878d0d2e143403285450efe148420281c52142405c1c2886d10b1044e02182df068602cc08681f70072044c3e087950f761e343bf85210cb2428c13f87f7076a14e4620425f82d24a044204169a502027a089c69b215219ec63d85351885019602182df0d2e019408981690d2a121c138825f09d212b493484e9054e3de447e42718d2a178212fc4870d2a0d0c01c82df23ea47e43b286772472071480b812102aa19cc1c087da82d305a403284e906861fb413881d703c6198c12f84ac84e305a403284e90686405c12fc8fb0fc105a6089804300ca0d0c01c8169038a078c12f83f904e20b8c3a8840c84e308ec91c871882d3010c0328113047605a401c869b0f821e541a1901704be0fe4092828b0e31097e11d869b0f761e8430492570e3105a611d80390d361eec3c683430d2e47e43b290a1070a089419b411382260d0c16087da8227010c16f868f00ca00e4086820302260df4274820305be405c3f682a682270b7c021810d04061a3c03283430072044c0e2894d05c616dc2cc85971345044e02182df00ca405c1a181210f8e1f6a032c34300c902b685291a11f890196056804300ca071401c811309d228ac21480391456044c27788b8822717cc13881130abd02b61a180ac826f)) (q (ReplayFast.packedGroup 6 0x2b3c12a81451b4106b64d98539150106562698540830f059c4644185a046076a0c0c373235d04e655c853f138d04de13b89f8826b20c4299853d15750406561853b157103e618d897681e314dc61e40eb9f2a0612069cad10a72271a054cac30a7a271a03ac60b24cd01ae0ee81ed00d5001682f886680070cec00186850686034c03a8005100e000c16f86910412472c09f92cd068200143cf80eb01521a441048297035e18fc31580d10836394407c8495246a070a075c1270dfd034e001807505be0d040028343202e075c0f1879f103e02fc4108835109e22940d08d7880eb000c34282df000608248e5800501a601d4955834304360162069c343000a30d403ac0d300ea000c34982df04120c2c8e58349000a1c04970866d0b2a16941a192d30a5214941fc8543117a0c9c4d640d380ea00141a1844480eb0b7c001820923961a4c18583431f8e034c24492d3252e4a14785801b00ea4492069c34300061a4c16f82090616472c96683410e024a5c955866d0b521694013801b202e12bc2a880d301d63c2c11f912481d708248e581af0c7e3e6403f80eb0d7a4492048c09106ca0f9a001d04100050246678888707810236460899d096625e2001c33b000501fe2348432807b29e429c8cb08047275c29c8b1880070d0c0014021869618e2004c2b91281000e011802106820b7c001800900fe0234078809103ae078c3ae81870079024634a82df0046405c054820301221dac0e8813681e30d0401181e50b8603343de84030b4204ac4738766811b008403f86950012000c1a0802305c20eac0f4407f80fe0bdc03f80090006001407880590682023401140f1804201fc00480230b86033433380a9040a04ac067c10506ba49aa03fc07f0012008c00180210682001480b840303c6097c02c407f801201fc0118005019d0236286841b0ff501fe00480230006008416f8341000a405c20181d703c6163c0c389230a1a090c3ad81a30a1a08e42b680fd1c3e37044a0819512fe0ed44ab40098042002404680f1024e0484011869500fe0d0416f81130fe600a414540f1811a049c09080230012008434a800305be001439a81b3210a224c2968894811b002424380210d2a0b7c0029017011a373c66b80f103ae0934324815903461bd411e80850162208442d846707bd002600482f70042002409c80030202008c0eb807f0bea16bc1a082df0e0219a425687610a1d002609c80210682000c01182df202e049c09a8667030206b4377820500120a0c84085fa80134a040048f2d089106b610182668303049c37b81cd10d904e60108341004604e40908127065e075c40741398042405c0eb81e30c0e12b4011834100060cbc287802703dd04de02a879c81e3008c0d6807f83ca06d2001c0030042190a001c02105be000c34a807f01e20c1c102813903c604da09cc0210682008c001807f0d2a03c4183820505be04dc02a8047122104de34a812b020a0d7418640f185be429c09081270f8501fe16f901700fe075c0f188b508420f62001c023004200140018263019f063c22240038682008c001855506fa000e010901703ae008c0f183411226033c0138607095a0b7c28780030cce08fc14d820508d20922010c341004603c401081810c4a04e413f80f10042060409b813980460b7c312868f214e049c17b87f3036a16bc01481388303008416f81af0d1e008c0788625026a0604347876b00aa013421b830308690606078868f0042189409a813783ca008c54580cd0256009c364413585be008c09082f7252e06d41018112820f4aac187402185be1a3c01180f1202e100c0eb81e3020e0084312875d007a00ac1988186820f189414189470b5e061c26a4021a02e078c07884030d1e0b7c01181590c4a041c09a85071f0602cc08183d1004246045bc8434826b0604011410788061a3c16f80050166040c08382d5010a220c410889f026a12ca083c137004503c61a08106807b136401980f123420ddc01e4271806e171a083c023066e09c41bc838302de0a0c83e8107050d0e0e1bc837d800a11121bcc00506f20cda138c3370d1e008c0f281b505c2405c16181d104e2027c2e3427183a21a3c1d0885f04e204aa19bc68f05be008c002833703ae07940f1837d088a155414185af100e13521bec33703ca075c34782df00460df43c8894c86fb001419b81e5038a0b7c347802302b202cc003810306fa0e241c1838505ee244a1c4ca791702329c25b8772870716f43c687ab077e484c492437d96fa29b465b8c9d18fe05141da8da4866f008c0028337088a15544a88058866f0014011833710510de62eb82c118690cde8408fda85c307940da882b0b3e1b7c1cc83a103b20be433782e10742171a171c50f089e370a0c0c50d030104f637c813d0c8d008e1a18022847f08fc171807483870e9405984771146144422e40238676008a0d9c4892102233c09086b70385008e8208022820f0b7c0a18090811b0b7c852848f202e075c0f2807f0eba4684618407fa0fa405c0f1869505be09342c68205027e1e9a011c00501b2023401182df000a06cc0908127020e0cdc025867506f207dc3a883f900fd0de63a883f906220d2448b407f80fe0de41be8a710bd6288a03fc07f06fb14fc4b1407f94e201fc53a4379986e14fc5364337a1021da40e14107824e) (ReplayFast.packedGroup 6 0x7c093868f0d9a028403f84ab1b26113c1718e071a22224441d40a18006122c253804b9d8e078a01dc037003e048416f804b007609948248489094e028405386990fde1f7440187d70fea205c3f340a7803e048416f8037009600ec82484a71d29012e98a843d10de1c9201dc01f024e048434782df007615dc025403b803e048434782df000600ec339848b014e1a642788700814f007c16f868f007619cc1ba85c6807700ec00f4093806e000c168801f024e048434782df05620dec2b18ec70126029c06f8177028e147c059863507aa38dc1ba86b100fe036a06fc0a705be007c0498265000600dc168931701be19b431a8e3705ee08642fd880901b5037e093912c81b7002c3ee40a7803e0b7c0498037056241241ba859d05ee171a049c003003e00dc763812102820ac4053809306ea122c0f140a7803e1a3c01b82df024205041588003012619b41ba848b01420abc2e48ea70e01028636f86990179024e34782df000601ba046c00b042a4b0a03fc0031ee900ee001812e806f0b7c347801f094a19cc00182d1024e048401b85a513ea41243458e3703e2147c042800b258620b418d8834806f007c00181210282129434782df00dd007e19d8341003e18ac049866d003e18cc34782df0006023200fc037003e024c0f2868f00060bbc168803b00fe18d405080a701b6125c06f815517c200fc01c805881bf405c001868f012619b405082df009e1c2a06dc0030d1e0794049801f006e00ec03f8635014204f4053c2d10cda122c244848d0962056c1cf8d93089e147c8a781451c0e34447a788908143024c01b803b202e028403f803b006e18d40c28a3c80ff00ec0d18003006e007c049866d03ca01fc5f081ef0d9a370c0ff8a3d00ba089c2cc9017038a16dc02c40a197d203fa03fc03b00060b4401b801f0126079434782df05de122424684b102b60e746c9844f0182040c059803f1e3a07e201dc037003e024c158837b0ac600ec31a8641084601fc049801f006e0ac41bd856303ca19b401d86350c82108c06d868f02b2000c16882df091612c41cf8d930166051c0fc914f0142161c2348f4f014e037a06dc18500ff01fc013802b093101fe234807f0d56164a01dc01f0562024c00180db007604f206dc68f003e00dc1bd856305be489c049866d0af20ac40ac800305a20794258803b073e02cc03c81f9014238ec2c38621055e18041ad807f0fda037a01bc341006e036c515801f0126000c158813c81b7024c01b801f0cda1a3c80b82df00061c047a780570961029e28f800b11ea23fa01bc0371456024c06d80a7091212340ad848b006e068c00f90170d32113c06fc8150fad00de01b801f056222da01bc0370c5618fc00f80930916123480b8699017e24a201bc341006e28ac049866d0d1e0b7c00180df0c660236046901681bf024c244848d02b607bc01b801f03ca000c17782d10d9a405c8d9844f007f381c6c58df51b5200fc6b4408d81be1c0201bc01f012619b434782df00060ac40468631244e064c0cc80370472030405981e925c621620f4c3a507a202ca0ccc1930d1e024c3368579003e0ac416f819904e239e42e3419381261a3c04682df0c66000c246823f202d023600f82b10126000c0f7808d027b405c301873c811b1a3c049866d0af2007c0f282df000612341bd84ed0c420abc0469016822f04f42c8403b8d1e19b42bc81990b85007e2878341003e405c04981170076143400186030c7e1904336868f05be128c7c281470166453c1488f4f003211a201dd0170006045c0728603003e024c01d84990c6a20e201dd0172366000c08b80e502aa1a3c049801f0c7e0b7c24484a31f0a051c059803b02c61f6208bc01f0c6a07a40499017003e18fc315863510721434001848b094612341f783c51f0a02fc43b8810803f143c1a081ef202e1a3c16f800301ca007c220808d9d4e4a5a00fc01f202e07bc00180e50c06024c0c98498803f007c80b81ef000603940aa86030d1e024c16f91b31072126425181031f0a02cc01d81631156230c458808d115a22cc31488c4803f024c00181ef202e180c072866d03ca007c0c9805d0931007e049866d0c4a1a3c16f81170e8e007a08bd01703de000c049866d03ca180c08b41ef8126405c347866d0af206660ee866d05be000c38082ad0421064e34784a3176e02cc18f88810307160c234835b0d6500de7a9803681270d0404981ef03260b7c4fa9017000607c402b8182832707bc049868f0006405c73383410c0607c4024805703c5060e16f89f5000607c402480e50332060c180819283070b7c34780b5030508fe06f929683df07bc286423d800608f20f7c0930d1e12bc0f79016847b0d4493d41ef8006399c02b90c0816f26cc2998a7e812702dc16f868f0ce6024c2569049202e16fc0f7810307aa10120a2c1a3028a20ec102c0391b8502de04982df0d1e19cc82484ad05621a3c16f90170b7e07bc08183d5016d07be0018f8483d30614286409385be1a3c33990170b7e024a0f2c34106761a3c16f8e351c6e0794336870083cb1a3c31e92f483c702cc1ea8fb107b602ca0edc9c71572023c54141d785a208520d9c4df1782137c0d941cd9cce3efa0e1c63d0c7603420d9c2b715fd010e2cf86df00863e7a0d7c43f0a7e23c20a2c2d115062b7c54989c7098e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d423784c102d2006c04a82bf0a1a211a046c00303d500de00f8ff1006e01e434b800500061d8408a4079a322405a01bc33b003e000c7f881eb07320e8400f807900061a5c2e1866d05a200e404384e904721e6401b8548810f000c84e83630f8901e634b800500062b145428a9515622b8456e832b15c9019634b800500062b1429e89c8803f019474a801e80df0c6c49e893b258e24fa00fc01f00ca4abc0938121017a06d42e386cb0676420418d880c803f019434b8059255e049c09080bd036a001400180790b8e16842d186cb046e007c73480bf067602c4840880d1022209c351847906960f3a032c0650d2616740da82df0dd2405a032c3a30d2e00140019017024201942e1801f85be000c33386cb003e02c4857406587460e6c42292a5006d016634b8005000623ac4a1404b91c20c6c49c404188d219aa01fc1b3098d00de04480bf018e03248558064800b0d0c002402b83d60c6c271401f837a1b2c0638210800b0cec015862b0682007c0158005006e00fc0019237003e0b0c00f802b000a38d434780370096000c168803f0bb2076428f804d0081012e00182d1000a38d401b802b041a007c16f87230bae17ec02581a3010e0214404800b258620b440588330576139201fc68f05be16743e581d910be07b42e340378682007c1618059202e0014001806f1e9e013c0728e35006e056c00182d105de147c4518511007d016680b800300de039401b801f02aa0162037c0370056007c16f9049091e22da01bc02b003e405c1a0804a800b0d04015862b003e00dc001802b00960b447c2800480971a3c16f80030f96121c03f8127009500de1a0802b0c56405c037801f00560b7c8e5813f0256013472b8143000600dc31a826905a2147c417406f8682007c01582df214e16a424383f10e461a3c00185d3202e049c2fd80bf254a01960398809010a023201bc01f05be00ac3e5859d0d1e03fc80b402b800600ac01b8043836249ea01bc0370056000c80b803b828649ea01bc02b003e0b7c8538487037a08f2015c02b05ee00ac021803b003e00dc31886330d1e0b7c03282c322be0b7c187813f0256006402a80e880cb010c0158a2b003e04c402ccdd5116d010e1a080430d1e00ec01b801f090e0a7c160863105be429c8b985d70c6600ac0018059059e3c3c90091fd01f2065202cc6330d1e0b7c02c811300520f0a02cc01f00064c5c2eb8ec7018203d400581ac8087007c2eb81a300760b04015812702420b7c85380370c621a3c00181b50d9602fc952880d1d8e08dc408847900ca024201dc625006f0d0401582f70076007c01b8059060a28f4001802b007600dc00f8059060a010c3478487053e01bc1688d7710fa02ca037c6cd0e420b4410e8144808700dc0158043003e00ec02c80030e42050c13482d11d8e228c10a814480b315844448116808700dc015801f05be429c09081270b4616840198e691ad500ee01582f70056007c34782df006e010c01d81d1028616bc266830e807700dc00f804300061b34168802b090e175c01d81a31d8e075c41d8cdb1b6236bc6da8dad01ba0a6475e4043806e00ac00f80430f6a1442021c01f05be000c85382c10bae048409381b50d9608dc763881110ae0fa201bc0030056007c16f861f006e010c02c82c3147901660a186cd05a23e8c2b0863b02623a0476383c71baa075c8a9812b009a002c05b404385be187c00190a70bae048409385ad0b8a39a41fa8ec701660f1c05f847d07d100de00f868f00860282015c341006e007c01582c3147a0f8400f402b80b2405c00f80030056180c34782df0c4a21d40e6402b806e144400f82c3202e000c00f8f8500b218940ee81ed02b201bc013802b010a02fc842881119463cec0d081630fad016601b801f00b20b0c3224059a02e00dc00f82df0006016430180a7015e28f4852816f036e0eda057c7b50c7a3e140599151112e11a444040a78006405c02c860301ca071401b801f05be212405390a50ace21e40aa852a814f1b3427482d1015e04e44a084df058a37f202cd01700b2007a037c72b084205f202cc68f05be0c2c187835b027e1334395859f05d500de1a0801f090e0b7c8538003202e06dc01b81f1009702ec9214037803e121c16f90a70b7e12ba00fc33b003e0bdc01b8633003e000c0258143014e18ac108404b806e18ac00f868f006e18cc0018059042200c474d84a5094e21ec025405985be1a3c00f8121252d00de00f82f7068200dc001806f00b2045404fc31b064501be01b831d003e037c16f868f006e01bc097810303a23974339841b013d04be0e885a5031e455a053c0a7003d037e1a080df1c6a007c98b803700060b4406c80390016233418d88ee8207167407fc85f0b8d037e037801f05be036e95591ca814f1a3c16f81068143167c42f80bc80df007c01b81430d1e0b7c001806f252a024e955830c80df007c001868f05be024c085810500dd024e34782df252d00de1a0803680771a3c14f4037803e049c34782df000600dc049803b0142029c06d866d0e160b7c00f80a104ca024c05380df1c6e00dc06d84a70cda08645db85fa81bf18d405040db85be12ac4fa8868814f0b7c00f80a1012600dc34780a70cda129c3af820d0e01029e0508093003e049c09082df0ff20bea050c03b0126068c01b800305a2) (ReplayFast.packedGroup 6 0x40a07fc7770f1a1a5c552806d18fa00e420580ff01cf1a4c2d2802d01cd05161dc814480cb1a5c0ac8015120601b4477803900ca24cc3dd912080cb1e3434b8c7d0072072c01890450cd219c4246877104124a5a018c78d02ba47fc865401580de01b401c831711da00540878031062e1a5c29d852f084a243481490091f8a040c1e683f904aa0ebc9024031821e01b418b88ed00721a5c032890b0cf614bc34d890d0f821afc018891b093e484c25d4031862e00e43ba81c0802b01b418b88ed00de00e434b80151b9e175c351811f12360e140188103022a4284486878b067e38bc39f83cd1bd2145c665403184d613fc21c80310216074c39740158d2e056418b890b0cf601b447687df0fc601bc01c86970d361eec3dc878d0e821e84717877902a2055c4868485032a246c19f83cd03de040c108859924720954868838f070e1aec0e3861705ba145428c8015097a0ca4735913483df00e431a81c30ee211c43d98e98832b0c5c486890b0e3607020abc0390d2e12242ad815712361a3c22085b30aba0d6c0c186e482af1a5c0ca41518d2e10949028317121619ec01c869b0f821afc3dd878d00da23b4221838b0ee2084431187af097501be8a6806f0d2e279a037d14d03f2055c243806d00de1a548a6869718fa16c429b852d084a24d4800870702a2203c1a6415180da1a5c8a68537084a14b449a814f0206166486884fd11de00e448d833f213a1eec3d081e9163e095430a414f890e40048098151029e10e20f4c78d02ba432c08c838519b24062037d14d062e0ef48a681f902ae453434b806f02df14dc212406f891e01b418b88ed00721a5c800806f03d20cfc7e4816f069a0f341fc81030466166412a8771228e185a0f4c6971236065619f87750799055e8a6869713ce45340fc914d032a055c2968934832b453418b83bd02af1a5c8a681570a6e109463e868f005a1224800850f0329055e8a681f9229a1a5c48d803903de06cc3dd87b91c5e055c8a6852d126a453403680390d2e086c08c81e902ba23ba0f4c69712360a4c5934157862e242c0ab81c1867e2402076c0030f8a00e434d87bb0f1a01b421380ed0a7a27344fd908c81db00e434d87bb0f1a000c03685b115ee447c91d908d173e07a41c285a5213639ec0e080ed0e62405a0f2cee90891070684d827900b9051634d87bb0f1a1ddc0f240ff828a03fc0e08b2a81ff03fc1c681e583ca16f2028c15100a107060e08b2481ff03fc9158af684231a6c3dd878d16f6432c48a42078cee2eb20f2c5b50cc20c5c0e582f109422bda036c34100d9077e25f81f7248101b61b7806c83ab082413786ef0d7207940ea41b787620d72036c69718fa00e42d8806d0412434405b81b7021e14341c68e190dda077c8a88f1b0b4e48620dbc69718fa01b410480e303c60d140db41e38dda092c3a286ee836f00e486880b70d2e31f40368209040e12ec17f81b704ae0714108891b036619dc3e087b924721afc71781e30205084631f86410c6a0a3423480ef216244947ab8c5e80db06dc3b8859721a202dc036869704ae31f401c82cb205e196c21284750d920e2c8d1891a80db434405b87710bda12ec8b487bb0f821e343ca86bf00da15aa0dbc69718fa0d140db42078d2e31f4165862b0c46091c48d8103038a19dc91c41f98a6a043a0f7d14d151e13cc45f40b381660c5c18d8a8c83071a3c0c141eb85be009c05891ba83d32e8418d8abe83cb04fc8e541e38cee1a4c34b9205016e322401c85a504f619c43538e3122c2150c1af900d0775075e1c29096836f000c34b8c890a7245320d9d25d169d06b64bb831713c106ae1cb840910c1020e1ae808283430c8c18b8320805b00b41738203252d022e0cf81790866022c070415182a2144a0ccc4890de6102c8009013201a053c2e286ad0555065608586c0832712242b48e74831709143828eff08690616842846f081610cc04c80e080bf122402f8e7a82971224205814b18620e1401685d10b69014620580508303102c2254177a54a352a0b6c2df214a169419d820682d70dbc1a34161925e0c6c46b4159816e48120aac1611165051e001802a828b2e2c59181ab09b904f62d286d0826b14cc46e412f8b2e309208bce2f22b1045627f816a822700bc24940878b52021a085c48b0afd01fe03f8f6881f7167c14240b58d2602d2046c0fb0bf2178a034c48900d20b5c04640a7a14a123c0534103922a0c5c49e40ffa2c62d1207cc53b084903a61cd83a321021ae412c86cb0e8d037e84084890882157406f852306b6114c35440df8882317c1ad8fca81bb14fc21240b789ea09f418b890a81672a7c18c8b2a815f1ad45c940ab876a358a053c2fd09cd028633d86790eb2208a04fc66d0f7e12ba04ac48707361e64048c3a307362112046c069204d021e173821880f3373c135848709fe02ac3cc812880df24144874069815608c2033c40b00ce062c22c816c80cb311418b8728806f102c0c583e3089a112200fc3410686007c01b86930206405a01bc33b0b9200dc7f8805900ca007c34b800500d20e641d090170256042c3cc87610a2101a673c818105da123c61840379fe201640328697006e007c28680790d2e0014034809e80cb01bc01bc33b003e000c01b888511a900de01c801f0d2e00140018037017a0194043808d022a)) (q (ReplayFast.packedGroup 6 0x2632009c01305ca00c43478359067a0c3497085791d060ce2018c0130016000c003891b0062010402f8003135a269c4bf8069131a14cc0cd40698cfe000c01285430d4a1f3c3c782d32409017e00185b1067e3224299853f131a1094237805e8083004c018800b12fe190c00589af031a269a018c00305ca16c43498209239a00b413d92ab0cda12bc19e81f503c5004e005800312fe001c2d880690d1e00b402089a70026022c319863101a201ec4c685330a62322421280310c0901ee244849f00f620e2045c9ad134e02244d7808b131a14cc6448345240a173447f408b81be2542009c00b002618944d740138386031406185970006002c009898d0a6614c42428c89084a071c23484e91d321b9490283850a8615ac3bd8e928027000c2448611002501060058635135a166404580410c5626ba045c63f0c820344001898d0a6614c4644842508d2025c85840418c820824001848908824b4c970814f23961094020833480d3002c001897f000e246c07989a7011626b43218069131a15342989159084a1f3423792050bd61942034c003135a165c33f80890b6212240ba88ff068a481403485eb23aa11bc0ab417584aa18543cd87a306962cb416d85ba8117165c001891b0cfe002c044818d135e05d44c6854d0a6614c42428c89084a11bc04592050b260ed4274829d0cca1df416d87d309722cb20bac0030912064c237840b030a05d41a341938006109490281bb08850636001891b0016064c4c6854d031a0ed490241938006165c0c98013802610920c9c489123640349028543076a0632079c2090d2603cc0acd26d23f5053e001801392ba4812003c00b02ba001c00580030365001e003800b02b2004c4d34089879a2d8a03bc17b0195004e0058003133214dc29c852d084a32244c680890aca48142f580130c6618947e481a501a226b41fc81d71d31004e001800b133214dc2128089240a17ac29c8c890a5a26342449001123619f40a789ad00ee2cb40c987970f9a0674353915903ee0d242a180130a46101c361419383d20d1457f40778cfa0f341a590690f361f3412a80770e820d141518aec829f0dbc0a740898016000c4cc852d131a122429c8c890a6e109410d811f01121a3c3198193005a06940bd80d102ea2d3421b40898006246c00589990a5a26342448539191214dc21292050a1e2ce42f581c7070a00b46cd86670f160224717878706ce26b2003c00b000606cc0038003032a48120d9c1b3133100d601a89ae800f002c00189af02b226642d89205089e001c28784611c4a11dc0e0868f005a279c0e3c10b0d820e7c09184b08383246c9538e271786122480681fc82b3002c0ae81590b62002c4cc8209090e1a4c00185370a721094644900103aa01fc37741b38a72066e19f8c88832b002c00189af123217f40058999125625041b685370a5a258c4c6834511fe053c0e582b904ee26b20acc159001605720acc50f01c61a4c0168209124e0564255808d252e00cc1b8908e82bb266429a8970811b0ba4082808c82b3006c1e58671252d055e3288796828b2cb45ad814516b1054e3c687770b7a0bc4250405188de01420a5c34b028f42249094145825e1e543c787d10f5a049209ac7b124220e4a092c80520d103b61f183d281770dcc1554089a01a01749118454810b30741da8c3880db02ec03f40159f6e405a005c06d002a03b43ee85b1003200a40f88085011200e4952800a81db005434b800304ad023610491ca802b049400a8003011a05540a280ed09c2373c09080ff077503b6036800302aa016433b8697026a051c55280ec826b24cc00182df026a13d4496413591de234c33b8039213a48ec3dd893d0a661e3449a815309121a4c2644125802a000c0468155028a0c6c09288650006373c09080ff02690496001831b02aa219418d800311b6049427a88d4824b01b4001831b02aa016401c85b1213a1eec29f85330f1a1e840b088dd024a07140dc90450d26238a092c003119a0cec80b88d10296049447283f90591054e47788d3223e24ea0a2c015000602340aa8713063614e446f408d86860052037c68f06b20cb2018c475234d005603780150062019634b8c8918fa14fc29e8425021e13fc1358dcf00f2042c09486b91b6d00c60328697002a32240378c7d00da00e42d8853f0a7a14cc212810f126a122403d8159040e1224477869b0f7600c44814065862e1a5c00a8c8900de31f42d8853f0a7a14cc212810f121a122403d815900c901ee2ad868f085a19742ef92d306a63f1c31582012395019618b890b0cf600e434d87c10f2a1a5c00a8c890a7a043c299890d0a7e10940378c7d0b62246c3ba890105ca0194081807b21a247543b886930412472c082929680cb0b94244855b00723a948069013011a017c1b0835f02a60c442c1857b033500560a2810f00ca005403786970a7614bc21289352052040c0ae8157123505762b2902910a6155c30681830cd5055e34b867716ea48120a2c065002a01bc34b84ff04d6373c3518119023e0e1407f8935028a05462988424828b01b4477810b0872040c19f8903123a0b6c39940ff9b9e09ac27f81151f8a097421c4065802a01bc34b8065021e14bc49a831d021e14bc49a86970a761094552806d11de00e410381b30f76051419f87a100da23bc58f80ff0dd6) (ReplayFast.packedGroup 6 0xcec91e8015008e01340278057011a123c2ac8dd51f8e02d4273404d8d260b7c0f9807f0092472a023c11305be002c82085a5214a111200ac00b2082044c16f812f003a0084021923d202e011c00a804d00aa023419d81311ba9005600e811305be04bc0108043202e050c357812b002a04fc95940478b62001c089812f003a008402190170286002c82082df11fe48f419d8693000a169440f90a51bfe018442f804d07ca01240e48971203a011c950896307220272021c2df02210086089834302260d04820800b02260014010801d0d2604bc16f80070b62010c4b8807301ca4a5c031820f1e9e013c0438437098217ba046c9712302021e29d896280e7002c8208007022616c405488ff03920b7c80b80db002a013402a80d9008f130408b4015841e044c80b833b20821a4c0028015019e0762021d0410016001c010801d0d26044c16f85b10676119402180e50c0606e494b80631e9e013c8c081ae80870b7c80b808704ca17ea010c1130686044c1a085b10016001c820811305be007434985a50e0208340108673067638d4310837f0086039424c805d01b1010e16f8673202e39740c780d88043169433986630e8e12341a0812706760be40ad8623009e00fc168851f1b4636146af8165119100760898343000e044c09780210d2a0b7c2d8801d00860d040238603039a01241158ea72039012633682df099a2262023c5b10016001c820811305be1d7419d8695202e00540e8814300aa01340569181008e0402021c1130682002c0039041022604bc01084ff1b9e1a5416f800506760bdc76390a7054e06f418592a1042a23a200ec11305be04bc0108695018216c40039041000a0d04024833b0086011c0728073003a49ec185928501c101ce0f9814e808f002c003904111fe072408982df000a405c0a1927b00e60c2c02392a1011903066e78121090e09ac2e540498016001c82081130b62001402188ff007e0b440e480490251010e00390410016271c089812f004205b408a402182260d0c0979041000e16c402180d70182044c1a0800b000e410408980050c8623fc19d82f7004203d40a1927b00e6015402687c881eb001447f833b004226b40e482f70c86049c76381690ec233946a78963046a023c09b402195462b9c07f8adf00422a4a06bd041000e04f4089834101ad01ce0058007208223fc0e48113000a00540828309250a4a84039808c81af002c003904102260014097804306760bdc0a581451d8e054407a800700164104089800506760bdc0a58ec711fe05140e4820b19ca08d46eb8e8925423c3c43f92ab1b5a37646a78d9f01ae36320a8d27b01e905164e385330289052e47f85b1135e00fc168812903922a8c57380ff02962a4a021c11305be410400280070b620cec17c834101ca010c0a7c3ff062101261688049003a06c482f83e300e501260f88049029b49ec82f4145959e14fc0c08ab8827b16c4060412f82260d0c820800b06d901b6243806d248504a63668dd6822f0b4401f851f1bad04562998ace8227001c086d04118f903ce1a080f2820f242418a8930818b031445540ff8cfa19fc56440f385be0d0c06182f901e3039494b8ea72375039e19d82bc81bf237c49b8315121d03164598315115d024e049812102fe3a6c94b40c38286024e0499295020d02766e8823519c1025e6d5822319a1023642a856f19b9001e0019293000d01be447806e80f70ba46a84069995e14dc61d40518a0a3a4201ac2e70406399c0df843a806332b429b8c38802703c46584007a08200c40058003002625c40038051135a00d44d383951f8a0fe490285eb071a425a01ac00b00a2001c0098971006200d4104826f0c5a0e547e2810d08290146005801312e20e540058007002625c40188051006b00d40058003135a26bc1ca85991f8a0fe430987a30f12451490240358016000c1ca902901f100c60058003006a269c4bf801312e200c44d692050d0217ac851904323a900c6005801312e20e540058007002625c401880518b62000c29d853d084a32240c28050806b00c4315800b0062004c4b88007072a188c104869302b218b4317835d06ae0b948e682cd252e4b84817838104b500c6005801312e2001c018803500bf0c741ca40358016000c4d780351236269c4b8897f0906481411c838d025e05140a987968063002c4d78013000e1a4c1048031135a002c001897112fe481428691450f1614bc717898d0562246c33f80410d4d00c601885a50d260824172870080830d240ac40318016000c00989710a7614bc212853d131a102c644834501cd004e0038003001616c40098dcf006226b408a898d0082017c0348089149e0cfc0a640698006002c4d386a3070a481403c85eb07f645ec84b842504aa0fe4237809d11fd017e6e784870d2a0824046826f045a078a020c00b0006004c0038031022a26344d685d712361a8c1c2826b1b9e13fc4d78041134e00d42b590970f16145408b40418016000c4d78599090e0234902812912ba109411981c68063001c009826b1b9e13fc00180310c460dbc03c8113067e10e412e89208063001c00986a3070a000c2eb891b09fe002c4d78031134e00d42cb867d0ad61e2c717878520d2456489c836b0692150c11040318016000c009800704d6373c24384ff011a04f407f810b02a2))) (q (q (ReplayFast.packedGroup 6 0x3dc0cf840b0482062a020c001000e0a8410f802980021a5c644802901b900de05b90d08053000434b8c7d002600a425d846f0f6d00a601a8001000e0a8400986971912246c33b8c7d00720194299853d00e6043c1ce81fb0912016c2ad8103078a3a940148349039e1dc201ac001000e0a8434b8c7d09d2013408784fb240900c6477831711d90006000810c804b14f40214009a49e0792000c063001200f40048013208200042eb8fa3111e0d6c4b8802381f21584234816b246a1b940bc84530865000603180250012008c0099041002e01e43b08000804b004c0319041001200942128411005f13fc04a86a2804b00344b8852f131a40a4321400d89fe01c2004c063002600242fb802f00c6002400680132082011c00b897f134e0004902850d04721ce490f400980c601840099041001a00940044001884a23fc644812d02360002012c05f12e10026820800d12fe23fc4d78971134e48142868239076a03e401280ed00123802012d2dd1b3200c2006c06300260144006802f08fe011c4bf9205134e10941da8025002e0b1a012c8ff0c621894319806f1c6e26b41d9808904aa37c2006c01300a2003448c40118d1e00b40128010801b004c0288063001a1a4c10490210b3a0a04071914f038a079c8248f9f0d8a465416c811901120bcc47f89ad0e5a095439f804106490036006868f00260144031897f005a00dc19f8025011600d492d4037802601449028c8900220372012c04d073a060c21b89e300ed0046026839d0306247a006c01300a225fc902891b135e23fc4d389670be2003490981470f5a1ea41a4834b0f1e38bc044808122b207dc2a1886b00220ccc87f400d802601444d38063240a26bc2f8891b12fe259c01b8025172a14c422f902d131a1b5c0c487ad0a860d243c7926101020504006402582be17c4028849b0aea10741ce809f229240440f386c50cc6047c07b836903562efc8ea80250f2e153c2a687a107fa424a01bc9a7135e17c44b3891b191214cc29f898d084a00dc5df91d5004a1e5c2a187a124423ff201bc59f006d000604780010d7a02948d9824e803b06748f2801d0e1a3b3a014c69b0f821afc28e401d823a4794129834e8027004c8209204802700748a68012804740dc2cf802900b900768208c7d003a410401186330c621b9c068865b08e605ba00ec10d00ae01540119041002e004c04380af206e0b9400e859f007a01f409f901d013a06b201ec03d2041021e02b80550046410400b8013003602bc03ed037019a1dba02ed0371fe21e0c94686d51f3d00f60f3803c80af004c27e80392082015c02e802f04761a6c3e087b90f2a38bc3bc8a91151202cc78083b50a960d240ef814880bb001c02b801310960c6c18c8b2880af008c009904100aa005c0d0904100460154009801700ba02ba02ac0070542004a011c0230976004a018d259085d004e0098030807b082413786b91b6e03da017c69321b6025c017401380aa004a017c69321b640841408057259d009633f915923064752009c10d005e001c82080230a6a004c043802502b9004e57180130a3500be0119041000e00bc5718ad7002e034a017c0072082008c01785350a72004c82080071342005c6444013997a00f40098c71107a0e7402e85e9204e1b0c20381a902e23bd2017c51b1866005c5a840258d1e4104003807d0ace18ac3128fc9232e009484f82c12072029c4d0813f005d01f6347904100c649bc02e8035081e40dc3f28225006603a42a9403589121a3c2cf8635006a1d1c2ff906505d20b9435c80bb00f902762b29290811b228c288808c812f0824140408d92e2068c644812d2286250202ad04100a901a602985c880ab084c63e402380aa008c8a64055804600c682089988047410463e8461208214b429c85350a6e008c27e8055006201a40879041084a33341ce8c89024645241a68073926a0c5c4864069807201cc5a38069213901ce212839d1912027c2e040558a6e41042128055004601cc042c59d0eda2d02039c4fd00721184050869b00d31f0435f865280ab008c018c0070541008e82080070a72008c4d08537084a021c0ae8ccd1912047c091817b03522112011d04100aa1a3c031846b0a6a14dc82080630046021402e803100d201cc60e4085989231b463480738be204d202ec50f0099008e29a904100c6008c2f88f9f00620e7463440238a6e410402a806320ca1184327802308ee021470e40238a5a14e429b80730b3e14d423080230cae1eac3d6871f0ec6021c02e82511c56071405e9011070a2f8462483f718d1021e296898c8047008c5758199162101ce5078a9b176606645ca4063a082018a02ac063123611b402a4063800e2682030c6930b3a408410483550bc9015629b85350a5a118413680610dae3294018805518d1018607e854b183a312402ac489073a2ce2026c10b087a028c98a40459ba608bc10b8cef1bc2011483b8d5b04e637aa023c22924b21702021c10711b100be09d809e8037006c017813f036e1b4a014c2e50039008629c80c4803b17042e1805709b100660038748802b025c10b822f19a5002e55481631381001e2d8800b000e4104089801500520064860833b109e0014454885b01620d041a5817710690056089834302260d04010801d0d2604bc08982df2082001c00585b10086) (ReplayFast.packedGroup 5 0x94307815d08de46fc423800920264a0200bc01700020b7c00682f903da077482080230df60084014802b8002000c01589630a7e2322014d1bf01d6403a010c34105be000c16882f9067608e47c280250072016484e80210f7238bc47188d109ee234a012c23905a200fc4d78e0700ea02a2011d0410a1a005c00082df001a0be40f681dd0676410400283410006032c6e485bf073a009493d802325c20ffc184402385be000c17c833b000a008c93d91b31f0a00a401690ff0b0a061c474402d854a3e72014d05f11d100967c282d1029a04e4011c1550a7e058200bc001001a41040118be10a160b7c0d182f903ba0cec002834100063e1493d802510c60a249508311061204cc3818155002e29ec4fc834b141d00960d1883b040a034a011c2df00d60be2010ce07046a3442006c0010006001c006801d80962682006c2df00061a24079809305be000c17c834101e100060068c7d00020d1400e8051001a0094062401d80020d14006802101bd004e33685a10025005e5348a4714f613ac52840138d2a1ae43c08032801b00041b7800c80230ab4041400f8d2a01ea006c00d0002065c009400d80020d140088001068a003400990410002078400b850d001e1a3c19e8295005a158c077801d26060a3c04c8eff1176034200ec68f0b66070c07d847101a9003e0078643001e167c033929f088900661898672802f00040f0839d0b91004e0008345000e003415480510e8500360008345001a004682082f4801b000400c800d0a1e113c026801103f24532008c12d0346266408d808d1b061a34596400d8d124574350839d0a11000600086970026003400885d71f46223c087835b004500460098001000e0a8401b800d0d2e31f42fb84bb0d1e481400884250a76043c2be80a10412167431a85e50af214c4732830900e609d47fe401180021a5c9028013000e0a840068c7d010a0044087850d0562011a006c0010d2e001c1508029002e000425d80010d2e31f400382a1008200f43b8800d084a246c33b8013240a15f427d802f021d00360008697123600e401a909d0f7238bc3e086bf0f2a1eec3d08013000e0a84020800d021e00c463e8213024a45948ac8191003a040c8148046808300a40008697000e0a8400b80010d2e0104212891b007200dc84e87c10d7e12ec8688039205901060148001000e0a8434b801700021a5c00382a1006e31f4020810f0a1a021402180478a5e01ca021c001006212ec00382a10d2e246c01c909d0f7238bc3e086bf0f2a1eec3d08013005231f41098771024a45948ac91750caa150c0c8845b05660cfc930801d01361f542c886cb0206)) (q (ReplayFast.packedGroup 4 0xc029800e802b0004004800b001a0cec00980050d2a172400d854901220982009c6870011003e0ee801302f9003616f800305f207740f6801309b1002e00486950002000c003800b003a1a7c76380170682002434a800105be0c3c261800f00060034301822c801b002434a800105be0c3c0038003003a140c1a181ff0346039c00a800c802f000400480070006002c00e85010002000c1a1803a801b27042998acc8017002434a800105be000c003834306760be41a0801d00da180c281869f03463e148a8800d061e3f1c26184cb00fe013c005816711810036003800100060b7c4a782f91f0a0d0c004801d0a06068c34a869f067607cc753804f203a3f1c26581631181002600082df0012005c06d800d041a1674349904902121d3c00c834300d204aa00cc34310bd005e004869300021a74002800d0012000416f859d0d261c04107869d0ce60be40f681dd0cc60cec1a1802b0fd20d7400c400d800e0004001801d0d0a00260008343002e000417b8017000200340049041003e03641a09317003e0cec002800307da23fc2e384a924b200844b18941056a255c4d8897f134e232449583b50696023c02292a11ac100865578adb1596076c30d80aa801300040068017208206d400f800506820b7c00180c307da19a42e383a10a1a) (q (ReplayFast.packedGroup 2 0xd0c00080bf000e00241a08003254a002c006800501620b7c34981eb0f961674824833b002213343f58049034e228c0b9400d8d0a002e16f80030002032406380bf004e42ac18880b120820012004d2930001001e00080070ffd00060058009000202e400080070006004c00e400b800200240058015001a) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30119 : (runProg 6 (evenMask 217) (s30119,get4 s30119 0) p30119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h91 h94 h96 h100 h116 h119
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s30119 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4032 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u27 27),(R Z4982 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R Z5700 u100 100),Z1897,Z1897⟩,⟨Z2680,Z7714,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4612,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1107 94),Z5066,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2082 u100 100),Z5806,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4785 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),(R Z5248 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2271,Z6859,Z2271,Z2271⟩,Z3475⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5584,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z7075,Z2472,Z2472⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R Z4998 u100 100),Z977,Z977⟩,⟨Z1928,Z5726,Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7828 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z295,Z4708,Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5124 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u58 58),Z5828,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z476,(R (R Z4816 u12 12) u76 76),Z476,Z476⟩,⟨Z1447,(R Z5328 u100 100),Z1447,Z1447⟩,⟨Z2336,Z6892,Z2336,Z2336⟩,Z3534⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4892 u12 12) u76 76),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1757,(R Z5613 u96 96),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z7332,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4300,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,Z5016,Z1002,Z1002⟩,⟨(R u7 Z1990 7),Z5754,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u119 Z2869 119)⟩,⟨⟨(R u71 Z319 71),(R (R Z4745 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,Z5154,Z1207,Z1207⟩,⟨Z2217,Z5868,Z2217,Z2217⟩,Z3351⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4836 u12 12) u76 76) u96 96),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5366,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u46 Z2370 46),Z6935,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3591⟩,⟨⟨(R u65 Z856 65),Z4915,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z5650 u96 96),Z1791,Z1791⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7483,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4492 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,Z5036,Z1067,Z1067⟩,⟨Z2047,Z5773,Z2047,Z2047⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4762 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z5189,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,Z6798,Z2238,Z2238⟩,Z3422⟩,⟨⟨Z653,(R (R Z4855 u12 12) u76 76),Z653,Z653⟩,⟨(R u28 Z1612 28),(R Z5515 u96 96),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2433,Z7002,Z2433,Z2433⟩,Z3651⟩,⟨⟨Z903,Z4944,Z903,Z903⟩,⟨Z1828,(R Z5673 u100 100),Z1828,Z1828⟩,⟨(R u119 Z2658 119),Z7581,(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4052,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z952 91),(R Z4986 u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1903,Z5709,Z1903,Z1903⟩,⟨Z2684,Z7769,Z2684,Z2684⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4628,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5079,Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z5811,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4789 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1388 91) u92 92),Z5268,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6867 u116 116),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R (R Z4879 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R (R Z5592 u96 96) u100 100),Z1723,Z1723⟩,⟨Z2498,Z7167,Z2498,Z2498⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4176,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z981 28),Z5004,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z5730,Z1951,Z1951⟩,(R u119 Z2855 119)⟩,⟨⟨(R u7 Z304 7),Z4732,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5132 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z5837,Z2177,Z2177⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z487 u76 76),(R (R Z4823 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5346 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6896,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3550⟩,⟨⟨Z811,(R (R Z4897 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1761 u100 100),(R Z5620 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2548 121),(R Z7393 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4400,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1019 u116 116),Z5020,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2010 71),Z5759,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u119 Z2875 119)⟩,⟨⟨(R u71 Z326 71),(R (R Z4749 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1220,Z5160,Z1220,Z1220⟩,⟨Z2223,Z6727,Z2223,Z2223⟩,Z3357⟩,⟨⟨Z620,(R (R (R Z4840 u12 12) u76 76) u100 100),Z620,Z620⟩,⟨Z1553,Z5382,Z1553,Z1553⟩,⟨Z2406,Z6942,Z2406,Z2406⟩,Z3610⟩,⟨⟨Z877,Z4920,Z877,Z877⟩,⟨(R Z1815 u100 100),(R Z5655 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7503,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4508 u100 100),Z141,Z141⟩,⟨Z1074,Z5040,Z1074,Z1074⟩,⟨Z2058,Z5781,Z2058,Z2058⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4766 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5196 u100 100),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,Z3428⟩,⟨⟨(R u46 Z667 46),(R (R Z4861 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1659,(R Z5525 u100 100),Z1659,Z1659⟩,⟨Z2441,(R Z7032 u116 116),Z2441,Z2441⟩,Z3665⟩,⟨⟨Z908,Z4948,Z908,Z908⟩,⟨Z1832,(R Z5678 u100 100),Z1832,Z1832⟩,⟨Z2668,Z7634,Z2668,Z2668⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4076 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,(R Z4990 u96 96),Z966,Z966⟩,⟨Z1914,Z5713,Z1914,Z1914⟩,⟨Z2719,Z7799,Z2719,Z2719⟩⟩,⟨⟨Z268,Z4640,Z268,Z268⟩,⟨Z1129,Z5087,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z5817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4793 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1392 91) u92 92),Z5275,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6879 u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3505⟩,⟨⟨(R u7 Z725 7),(R (R Z4883 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5600 u96 96),Z1729,Z1729⟩,⟨(R Z2505 u128 128),Z7294,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4236,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z985 28),Z5008,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1973 u118 118),Z5734,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 Z2859 119)⟩,⟨⟨(R u7 Z309 7),(R (R Z4737 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5137 u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5850,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u119 Z3257 119)⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4828 u12 12) u76 76) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1479 94),(R Z5352 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6919,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3566⟩,⟨⟨(R u65 Z840 65),(R (R Z4903 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5626 u96 96),Z1765,Z1765⟩,⟨Z2560,(R Z7432 u116 116),Z2560,Z2560⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4428 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5027,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5765,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2897⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4754 u12 12) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1230 u96 96),Z5176,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2228,Z6779,Z2228,Z2228⟩,Z3382⟩,⟨⟨Z635,(R (R (R Z4844 u12 12) u76 76) u100 100),Z635,Z635⟩,⟨(R Z1576 u27 27),Z5390,(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨Z2423,Z6973,Z2423,Z2423⟩,Z3617⟩,⟨⟨Z888,Z4926,Z888,Z888⟩,⟨Z1820,(R Z5663 u100 100),Z1820,Z1820⟩,⟨(R Z2635 u55 55),Z7514,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3884⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4548,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1079,Z5049,Z1079,Z1079⟩,⟨Z2071,Z5786,Z2071,Z2071⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1302 28),Z5225,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2247,Z6834,Z2247,Z2247⟩,Z3445⟩,⟨⟨Z683,(R (R Z4866 u12 12) u76 76),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5529 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u79 79),Z7060,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3691⟩,⟨⟨Z913,Z4969,Z913,Z913⟩,⟨Z1836,(R Z5685 u100 100),Z1836,Z1836⟩,⟨Z2672,(R Z7671 u116 116),Z2672,Z2672⟩,(R (R Z4016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z4994 u100 100),Z973,Z973⟩,⟨Z1922,Z5717,Z1922,Z1922⟩,⟨(R u119 Z2757 119),(R Z7813 u116 116),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z289,Z4684,Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5117 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2131,Z5821,Z2131,Z2131⟩,(R u28 Z3091 28)⟩,⟨⟨Z440,(R (R Z4797 u12 12) u76 76),Z440,Z440⟩,⟨(R u28 Z1409 28),Z5296,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u46 Z2304 46),Z6887,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3521⟩,⟨⟨(R Z780 u12 12),(R (R Z4887 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,(R Z5609 u96 96),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z7299,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4272,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z5012,Z989,Z989⟩,⟨Z1977,Z5745,Z1977,Z1977⟩,(R u119 Z2864 119)⟩,⟨⟨(R u7 Z315 7),(R (R Z4741 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5146,Z1197,Z1197⟩,⟨Z2207,Z5856,Z2207,Z2207⟩,Z3322⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R (R Z4832 u12 12) u76 76) u96 96),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1499 u125 125),(R Z5358 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6925,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3583⟩,⟨⟨(R u65 Z849 65),Z4910,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5638 u96 96),Z1787,Z1787⟩,⟨(R Z2584 u58 58),(R Z7459 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4456 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5032,Z1046,Z1046⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5769,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u119 Z2914 119)⟩,⟨⟨(R u7 Z337 7),(R (R Z4758 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨Z2234,Z6788,Z2234,Z2234⟩,Z3388⟩,⟨⟨(R Z649 u79 79),(R (R Z4850 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u91 Z1592 91),Z5410,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2428,Z6983,Z2428,Z2428⟩,Z3644⟩,⟨⟨Z894,Z4936,Z894,Z894⟩,⟨Z1824,(R Z5667 u100 100),Z1824,Z1824⟩,⟨(R u119 Z2652 119),(R Z7537 u116 116),(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R (R Z3979 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4580,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5054,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z5794,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4777 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5239 u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2254,Z6849,Z2254,Z2254⟩,Z3469⟩,⟨⟨(R u94 Z692 94),(R (R Z4870 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1698 65),Z5556,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z7070,Z2459,Z2459⟩,Z3716⟩,⟨⟨(R Z938 u27 27),Z4977,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,(R Z5696 u100 100),Z1871,Z1871⟩,⟨Z2676,Z7705,Z2676,Z2676⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4036 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z945 91),(R Z4983 u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1898,(R Z5703 u100 100),Z1898,Z1898⟩,⟨Z2681,Z7723,Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4616,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5071,Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z5808,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1385 91),(R Z5249 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2274,(R Z6861 u116 116),Z2274,Z2274⟩,Z3489⟩,⟨⟨(R u7 Z713 7),(R (R Z4876 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R (R Z5587 u96 96) u100 100),Z1706,Z1706⟩,⟨Z2485,Z7078,Z2485,Z2485⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z978 28),(R Z5000 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u46 Z1929 46),Z5727,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u119 Z2852 119),Z7843,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z296,Z4712,Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5125 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,Z5829,Z2164,Z2164⟩,Z3211⟩,⟨⟨Z484,(R (R Z4817 u12 12) u76 76),Z484,Z484⟩,⟨Z1461,(R (R Z5340 u96 96) u100 100),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z6893,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3545⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R (R Z4894 u12 12) u76 76),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1758,(R Z5615 u96 96),Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z7351 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4304,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,Z5017,Z1008,Z1008⟩,⟨(R u7 Z1992 7),Z5756,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u119 Z2872 119)⟩,⟨⟨(R u71 Z321 71),(R (R Z4746 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1208,Z5155,Z1208,Z1208⟩,⟨Z2219,Z6713,Z2219,Z2219⟩,Z3352⟩,⟨⟨Z599,(R (R (R Z4837 u12 12) u76 76) u96 96),Z599,Z599⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5375,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2401,Z6937,Z2401,Z2401⟩,Z3594⟩,⟨⟨Z859,Z4916,Z859,Z859⟩,⟨Z1805,(R Z5652 u96 96),Z1805,Z1805⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7484 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4494 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5037,Z1070,Z1070⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z4763 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z5190,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6802,Z2239,Z2239⟩,Z3424⟩,⟨⟨Z654,(R (R Z4857 u12 12) u76 76),Z654,Z654⟩,⟨Z1614,(R Z5519 u96 96),Z1614,Z1614⟩,⟨Z2435,Z7018,Z2435,Z2435⟩,Z3654⟩,⟨⟨Z904,Z4945,Z904,Z904⟩,⟨Z1829,(R Z5674 u100 100),Z1829,Z1829⟩,⟨Z2659,Z7584,Z2659,Z2659⟩,(R (R Z3987 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R Z4987 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1905,Z5710,Z1905,Z1905⟩,⟨Z2685,Z7771,Z2685,Z2685⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4630,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1116 94),Z5082,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2117 121),Z5814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4790 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1389 91) u92 92),Z5269,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R Z2291 u76 76),Z6874,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R (R Z4880 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R (R Z5593 u96 96) u100 100),Z1724,Z1724⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7168 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4192,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,Z5005,Z982,Z982⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,(R u119 Z2856 119)⟩,⟨⟨(R u7 Z305 7),(R (R Z4733 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5133 u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5841,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨(R Z488 u76 76),(R (R Z4824 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5347 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z6897,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3551⟩,⟨⟨(R u1 Z814 1),(R (R Z4898 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),(R Z5622 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2550 121),Z7398,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4408,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5021,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2012 71),Z5761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u119 Z2876 119)⟩,⟨⟨(R u71 Z328 71),(R (R Z4750 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1221,Z5163,Z1221,Z1221⟩,⟨Z2224,Z6732,Z2224,Z2224⟩,Z3359⟩,⟨⟨Z621,(R (R (R Z4841 u12 12) u76 76) u100 100),Z621,Z621⟩,⟨Z1557,Z5385,Z1557,Z1557⟩,⟨Z2407,Z6950,Z2407,Z2407⟩,Z3611⟩,⟨⟨Z882,Z4923,Z882,Z882⟩,⟨(R Z1816 u100 100),(R Z5656 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2613,Z7508,Z2613,Z2613⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4516,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1075,Z5041,Z1075,Z1075⟩,⟨Z2059,Z5782,Z2059,Z2059⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4767 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5200,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R Z6816 u116 116),Z2243,Z2243⟩,Z3430⟩,⟨⟨Z679,(R (R Z4862 u12 12) u76 76),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5526 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u79 79),Z7055,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3670⟩,⟨⟨Z909,Z4951,Z909,Z909⟩,⟨Z1833,(R Z5679 u100 100),Z1833,Z1833⟩,⟨Z2669,Z7636,Z2669,Z2669⟩,(R (R (R Z4000 u12 12) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,(R Z4991 u100 100),Z970,Z970⟩,⟨Z1919,Z5714,Z1919,Z1919⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z7801 u116 116),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z270,Z4644,Z270,Z270⟩,⟨(R u7 Z1132 7),Z5113,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4794 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1393 91),Z5276,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,Z3506⟩,⟨⟨Z758,(R (R Z4884 u12 12) u76 76),Z758,Z758⟩,⟨Z1734,(R Z5601 u96 96),Z1734,Z1734⟩,⟨(R (R Z2506 u110 110) u128 128),Z7295,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4244,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z5009,Z986,Z986⟩,⟨(R (R Z1974 u110 110) u118 118),Z5736,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u119 Z2860 119)⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,Z5138,Z1182,Z1182⟩,⟨Z2189,Z5852,Z2189,Z2189⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z493,(R (R (R Z4829 u12 12) u76 76) u96 96),Z493,Z493⟩,⟨(R u94 Z1481 94),(R Z5353 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6920,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3568⟩,⟨⟨(R u65 Z843 65),Z4904,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z5630 u96 96),Z1771,Z1771⟩,⟨Z2576,Z7440,Z2576,Z2576⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4438 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z5029,Z1027,Z1027⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5766,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨⟨Z334,(R (R (R Z4755 u12 12) u76 76) u96 96),Z334,Z334⟩,⟨(R Z1232 u96 96),Z5178,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,Z6780,Z2230,Z2230⟩,Z3384⟩,⟨⟨Z644,(R (R (R Z4845 u12 12) u76 76) u100 100),Z644,Z644⟩,⟨(R Z1578 u27 27),Z5398,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2425,Z6976,Z2425,Z2425⟩,Z3620⟩,⟨⟨Z890,Z4927,Z890,Z890⟩,⟨Z1821,(R Z5664 u100 100),Z1821,Z1821⟩,⟨Z2637,Z7515,Z2637,Z2637⟩,Z3885⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4560,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1082,Z5050,Z1082,Z1082⟩,⟨Z2072,Z5788,Z2072,Z2072⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),(R (R Z4774 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5229,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2248,Z6835,Z2248,Z2248⟩,Z3446⟩,⟨⟨(R u94 Z684 94),(R (R Z4867 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1692 65),(R Z5530 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u79 79),Z7061,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3694⟩,⟨⟨Z914,Z4971,Z914,Z914⟩,⟨Z1837,(R Z5691 u100 100),Z1837,Z1837⟩,⟨Z2673,(R Z7680 u116 116),Z2673,Z2673⟩,(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z4995 u100 100),Z974,Z974⟩,⟨Z1923,Z5722,Z1923,Z1923⟩,⟨(R u119 Z2758 119),Z7823,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z291,Z4692,Z291,Z291⟩,⟨(R u7 Z1143 7),(R Z5118 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z5822,Z2136,Z2136⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z459,(R (R Z4798 u12 12) u76 76),Z459,Z459⟩,⟨(R u28 Z1412 28),Z5302,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,Z3524⟩,⟨⟨Z782,(R (R Z4888 u12 12) u76 76),Z782,Z782⟩,⟨Z1746,(R Z5610 u96 96),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z7300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4284,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z990 28),Z5013,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1981 7),Z5748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 Z2865 119)⟩,⟨⟨(R u7 Z316 7),(R (R Z4742 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1200,Z5149,Z1200,Z1200⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,Z3323⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R (R Z4833 u12 12) u76 76) u96 96),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5360 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6928,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3585⟩,⟨⟨(R u65 Z851 65),Z4911,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5639 u96 96),Z1788,Z1788⟩,⟨(R (R Z2585 u54 54) u58 58),Z7461,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4464 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5033,Z1049,Z1049⟩,⟨Z2030,Z5770,Z2030,Z2030⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z4759 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z5185,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z6791 u116 116),Z2235,Z2235⟩,Z3390⟩,⟨⟨Z650,(R (R Z4851 u12 12) u76 76),Z650,Z650⟩,⟨(R u91 Z1597 91),Z5417,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z6985,Z2429,Z2429⟩,Z3645⟩,⟨⟨Z897,(R Z4940 u100 100),Z897,Z897⟩,⟨Z1825,(R Z5668 u100 100),Z1825,Z1825⟩,⟨Z2655,Z7548,Z2655,Z2655⟩,(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4590,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5056,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),Z5797,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3021 57)⟩,⟨⟨Z386,(R (R Z4778 u12 12) u76 76),Z386,Z386⟩,⟨(R u91 Z1378 91),(R Z5241 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2256,Z6851,Z2256,Z2256⟩,Z3471⟩,⟨⟨(R u94 Z695 94),(R (R Z4871 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1700 65),Z5559,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z7071,Z2461,Z2461⟩,Z3718⟩,⟨⟨Z940,(R (R Z4979 u96 96) u100 100),Z940,Z940⟩,⟨Z1879,(R Z5697 u100 100),Z1879,Z1879⟩,⟨Z2677,Z7707,Z2677,Z2677⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4042 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z948 91),(R Z4984 u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1899,(R Z5704 u100 100),Z1899,Z1899⟩,⟨Z2682,(R Z7725 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4624,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1110 94),Z5072,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2095 57),Z5809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1386 91),(R Z5255 u100 100),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2280,Z6864,Z2280,Z2280⟩,Z3491⟩,⟨⟨(R u7 Z714 7),(R (R Z4877 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5588 u96 96) u100 100),Z1712,Z1712⟩,⟨Z2487,(R Z7126 u116 116),Z2487,Z2487⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z979 28),Z5002,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1931,Z5728,Z1931,Z1931⟩,⟨(R u119 Z2853 119),(R Z7844 u116 116),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z297,Z4716,Z297,Z297⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5126 u96 96),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2166,Z5830,Z2166,Z2166⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨Z485,(R (R Z4818 u12 12) u76 76),Z485,Z485⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5342 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6894,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4895 u12 12) u76 76),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1759 u100 100),(R Z5616 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2544 121),(R Z7381 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4372 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1017 u92 92),Z5018,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1995 7),Z5757,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u119 Z2873 119)⟩,⟨⟨(R u71 Z322 71),(R (R Z4747 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1209,Z5156,Z1209,Z1209⟩,⟨Z2220,Z6715,Z2220,Z2220⟩,Z3353⟩,⟨⟨Z609,(R (R (R Z4838 u12 12) u76 76) u100 100),Z609,Z609⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5377,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2402,Z6938,Z2402,Z2402⟩,Z3606⟩,⟨⟨Z864,Z4918,Z864,Z864⟩,⟨(R Z1813 u100 100),(R Z5653 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7490,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4500 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5038,Z1072,Z1072⟩,⟨Z2053,Z5779,Z2053,Z2053⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z344 7),(R (R Z4764 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5191,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2240,(R Z6804 u116 116),Z2240,Z2240⟩,Z3425⟩,⟨⟨Z657,(R (R Z4859 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1623 28),(R Z5521 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2438,Z7027,Z2438,Z2438⟩,Z3661⟩,⟨⟨Z905,Z4946,Z905,Z905⟩,⟨Z1830,(R Z5675 u100 100),Z1830,Z1830⟩,⟨(R Z2663 u116 116),(R Z7586 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4060,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),(R Z4988 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1908,Z5711,Z1908,Z1908⟩,⟨Z2686,Z7777,Z2686,Z2686⟩⟩,⟨⟨Z247,Z4632,Z247,Z247⟩,⟨(R u94 Z1119 94),Z5083,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2119 121),Z5815,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4791 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1390 91) u92 92),Z5271,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6876 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R (R Z4881 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R (R Z5595 u96 96) u100 100),Z1726,Z1726⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7213 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4204 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z5006,Z983,Z983⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,(R u119 Z2857 119)⟩,⟨⟨(R u7 Z306 7),(R (R Z4734 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5135 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5845,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z489 u76 76),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u94 Z1475 94),(R Z5350 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6898,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3563⟩,⟨⟨(R u1 Z817 1),(R (R Z4899 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5624 u96 96),Z1763,Z1763⟩,⟨(R u121 Z2551 121),(R Z7409 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5024,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5762,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u119 Z2877 119)⟩,⟨⟨(R u71 Z329 71),(R (R Z4751 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1227,Z5166,Z1227,Z1227⟩,⟨Z2225,Z6733,Z2225,Z2225⟩,Z3375⟩,⟨⟨Z625,(R (R (R Z4842 u12 12) u76 76) u100 100),Z625,Z625⟩,⟨Z1568,Z5387,Z1568,Z1568⟩,⟨Z2413,Z6955,Z2413,Z2413⟩,Z3613⟩,⟨⟨Z886,(R Z4924 u96 96),Z886,Z886⟩,⟨Z1817,(R Z5658 u100 100),Z1817,Z1817⟩,⟨Z2623,(R Z7510 u116 116),Z2623,Z2623⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4524,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨Z2064,Z5784,Z2064,Z2064⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4768 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z5206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,Z6831,Z2244,Z2244⟩,Z3441⟩,⟨⟨Z680,(R (R Z4863 u12 12) u76 76),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5527 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2450 u79 79),Z7056,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3689⟩,⟨⟨Z910,(R Z4966 u96 96),Z910,Z910⟩,⟨Z1834,(R Z5680 u100 100),Z1834,Z1834⟩,⟨Z2670,Z7639,Z2670,Z2670⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z4992 u100 100),Z971,Z971⟩,⟨Z1920,Z5715,Z1920,Z1920⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7808,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z286,Z4668,Z286,Z286⟩,⟨(R u7 Z1135 7),Z5114,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4795 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1405 28),Z5282,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u46 Z2297 46),Z6885,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3517⟩,⟨⟨Z774,(R (R Z4885 u12 12) u76 76),Z774,Z774⟩,⟨Z1735,(R Z5606 u96 96),Z1735,Z1735⟩,⟨Z2507,Z7296,Z2507,Z2507⟩,Z3784⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨(R u28 Z987 28),Z5010,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5737,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u119 Z2862 119)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1193,Z5141,Z1193,Z1193⟩,⟨Z2194,Z5854,Z2194,Z2194⟩,Z3318⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z4830 u12 12) u76 76) u96 96),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1485,(R Z5356 u100 100),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6923,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3581⟩,⟨⟨(R u65 Z845 65),(R Z4908 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5634 u96 96),Z1773,Z1773⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7442 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4440 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5030,Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z5767,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u96 96),Z5180,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2232,Z6785,Z2232,Z2232⟩,Z3385⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4846 u12 12) u76 76) u100 100),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1579 u27 27),Z5399,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2426,Z6978,Z2426,Z2426⟩,Z3633⟩,⟨⟨Z891,Z4929,Z891,Z891⟩,⟨Z1822,(R Z5665 u100 100),Z1822,Z1822⟩,⟨(R Z2638 u55 55),Z7518,(R Z2638 u55 55),(R Z2638 u55 55)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4564,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1088,Z5052,Z1088,Z1088⟩,⟨Z2076,Z5791,Z2076,Z2076⟩,Z3018⟩,⟨⟨(R u71 Z368 71),(R (R Z4775 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,(R (R Z5235 u96 96) u100 100),Z1322,Z1322⟩,⟨Z2250,(R Z6837 u116 116),Z2250,Z2250⟩,Z3447⟩,⟨⟨(R u94 Z686 94),(R (R Z4868 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1694 65),Z5543,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7064,Z2454,Z2454⟩,Z3696⟩,⟨⟨Z915,Z4972,Z915,Z915⟩,⟨Z1838,(R Z5693 u100 100),Z1838,Z1838⟩,⟨Z2674,(R Z7683 u116 116),Z2674,Z2674⟩,(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z975 28),(R Z4996 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u119 Z2761 119),(R Z7825 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z293,Z4696,Z293,Z293⟩,⟨(R u7 Z1146 7),(R Z5121 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2147 46),Z5826,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4813 u12 12) u76 76) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5310,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2332,Z6889,Z2332,Z2332⟩,Z3527⟩,⟨⟨(R Z783 u12 12),(R (R Z4889 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1755,(R Z5611 u96 96),Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z7303,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4288,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,Z5014,Z997,Z997⟩,⟨(R u7 Z1984 7),Z5750,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 Z2866 119)⟩,⟨⟨(R u7 Z317 7),(R (R Z4743 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,Z5150,Z1203,Z1203⟩,⟨Z2212,Z5860,Z2212,Z2212⟩,Z3326⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4834 u12 12) u76 76) u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5363,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6933,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3586⟩,⟨⟨(R u65 Z853 65),Z4913,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,(R Z5644 u96 96),Z1789,Z1789⟩,⟨(R (R Z2586 u54 54) u58 58),Z7463,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4472 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z5034,Z1058,Z1058⟩,⟨Z2041,Z5771,Z2041,Z2041⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4760 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),Z5186,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2236,Z6793,Z2236,Z2236⟩,Z3413⟩,⟨⟨(R Z651 u79 79),(R (R Z4852 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5509 u96 96) u100 100),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2430,Z6988,Z2430,Z2430⟩,Z3647⟩,⟨⟨Z899,Z4941,Z899,Z899⟩,⟨Z1826,(R Z5670 u100 100),Z1826,Z1826⟩,⟨(R u119 Z2656 119),Z7557,(R u119 Z2656 119),(R u119 Z2656 119)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4592,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5063,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,(R u57 Z3029 57)⟩,⟨⟨Z387,(R (R Z4779 u12 12) u76 76),Z387,Z387⟩,⟨(R u91 Z1379 91),(R Z5242 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2259,Z6856,Z2259,Z2259⟩,Z3472⟩,⟨⟨(R Z700 u110 110),(R (R Z4873 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),Z5575,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z7073,Z2463,Z2463⟩,Z3722⟩,⟨⟨(R Z941 u27 27),(R Z4980 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1893,(R Z5698 u100 100),Z1893,Z1893⟩,⟨Z2678,(R Z7710 u116 116),Z2678,Z2678⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4044 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,(R Z4985 u96 96),Z950,Z950⟩,⟨Z1902,(R Z5705 u100 100),Z1902,Z1902⟩,⟨Z2683,(R Z7728 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4626,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1113 94),(R Z5076 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2112 121),Z5810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4788 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1387 91),Z5260,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2289 u100 100),Z6865,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3495⟩,⟨⟨(R u7 Z716 7),(R (R Z4878 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,(R (R Z5591 u96 96) u100 100),Z1715,Z1715⟩,⟨Z2489,Z7158,Z2489,Z2489⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z5003,Z980,Z980⟩,⟨Z1937,Z5729,Z1937,Z1937⟩,⟨(R u119 Z2854 119),(R Z7849 u116 116),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z298,Z4724,Z298,Z298⟩,⟨(R u71 Z1167 71),(R Z5127 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z5835,Z2171,Z2171⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z4819 u12 12) u76 76),Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5343 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6895,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3548⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z4896 u12 12) u76 76),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R Z1760 u100 100),(R Z5617 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),Z7392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4376 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5019,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2007 71),Z5758,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u119 Z2874 119)⟩,⟨⟨(R u71 Z325 71),(R (R Z4748 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1215,Z5157,Z1215,Z1215⟩,⟨Z2222,Z6716,Z2222,Z2222⟩,Z3355⟩,⟨⟨Z615,(R (R (R Z4839 u12 12) u76 76) u100 100),Z615,Z615⟩,⟨(R (R u94 Z1547 94) u96 96),Z5381,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2404,Z6939,Z2404,Z2404⟩,Z3609⟩,⟨⟨Z871,Z4919,Z871,Z871⟩,⟨(R Z1814 u100 100),(R Z5654 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7499 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4504 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,Z5039,Z1073,Z1073⟩,⟨Z2055,Z5780,Z2055,Z2055⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4765 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5192,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,Z3427⟩,⟨⟨Z663,(R (R Z4860 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5522 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2439,Z7031,Z2439,Z2439⟩,Z3663⟩,⟨⟨Z906,Z4947,Z906,Z906⟩,⟨Z1831,(R Z5676 u100 100),Z1831,Z1831⟩,⟨Z2667,(R Z7628 u116 116),Z2667,Z2667⟩,(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4072 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),(R Z4989 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1911,Z5712,Z1911,Z1911⟩,⟨Z2689,Z7798,Z2689,Z2689⟩⟩,⟨⟨Z267,Z4638,Z267,Z267⟩,⟨(R Z1125 u118 118),Z5085,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),Z5816,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4792 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5272,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6878,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3503⟩,⟨⟨(R u7 Z723 7),(R (R Z4882 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1728,(R Z5598 u96 96),Z1728,Z1728⟩,⟨(R (R Z2504 u110 110) u128 128),Z7287,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4208 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z984 28),Z5007,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5733,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u119 Z2858 119)⟩,⟨⟨(R u7 Z308 7),(R (R Z4735 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5136 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5848,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4827 u12 12) u76 76) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1476 94),(R Z5351 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6899 u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3564⟩,⟨⟨(R u1 Z823 1),(R (R Z4901 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),(R Z5625 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2556,(R Z7421 u116 116),Z2556,Z2556⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5026,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2016 71),Z5763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2878⟩,⟨⟨(R u71 Z332 71),(R (R Z4752 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u96 96),Z5170,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2226,Z6764,Z2226,Z2226⟩,Z3378⟩,⟨⟨Z632,(R (R (R Z4843 u12 12) u76 76) u100 100),Z632,Z632⟩,⟨(R Z1574 u27 27),Z5389,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2418,(R Z6957 u116 116),Z2418,Z2418⟩,Z3614⟩,⟨⟨Z887,(R Z4925 u100 100),Z887,Z887⟩,⟨Z1819,(R Z5661 u100 100),Z1819,Z1819⟩,⟨(R Z2634 u55 55),Z7513,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3883⟩⟩,⟨⟨⟨Z164,Z4528,Z164,Z164⟩,⟨Z1077,Z5046,Z1077,Z1077⟩,⟨Z2070,Z5785,Z2070,Z2070⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4771 u12 12) u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,(R Z5223 u100 100),Z1288,Z1288⟩,⟨Z2245,Z6832,Z2245,Z2245⟩,Z3443⟩,⟨⟨(R u94 Z681 94),(R (R Z4865 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1672 1),(R Z5528 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u79 79),Z7059,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3690⟩,⟨⟨Z911,(R Z4967 u100 100),Z911,Z911⟩,⟨Z1835,(R Z5682 u100 100),Z1835,Z1835⟩,⟨Z2671,(R Z7641 u116 116),Z2671,Z2671⟩,(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z972 28),(R Z4993 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1921,Z5716,Z1921,Z1921⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7810 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4680,Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R Z5115 u96 96) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5820,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3071⟩,⟨⟨Z436,(R (R Z4796 u12 12) u76 76),Z436,Z436⟩,⟨(R u28 Z1407 28),Z5290,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u46 Z2299 46),Z6886,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3519⟩,⟨⟨(R Z779 u12 12),(R (R Z4886 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R Z5608 u96 96),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z7298,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4268 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z988 28),Z5011,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5741,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u119 Z2863 119)⟩,⟨⟨(R u7 Z314 7),(R (R Z4740 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,Z5143,Z1195,Z1195⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,Z3321⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4831 u12 12) u76 76) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,(R Z5357 u100 100),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6924,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3582⟩,⟨⟨(R u65 Z847 65),(R Z4909 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,(R Z5636 u96 96),Z1782,Z1782⟩,⟨(R (R Z2582 u54 54) u58 58),Z7457,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4448 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5031,Z1044,Z1044⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5768,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z4757 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u96 96),Z5181,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2233,Z6786,Z2233,Z2233⟩,Z3386⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,(R Z6980 u116 116),Z2427,Z2427⟩,Z3642⟩,⟨⟨Z892,Z4935,Z892,Z892⟩,⟨Z1823,(R Z5666 u100 100),Z1823,Z1823⟩,⟨(R u119 Z2651 119),(R Z7520 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4578,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5053,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),Z5793,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4776 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1331 94),(R Z5237 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2253,Z6848,Z2253,Z2253⟩,Z3449⟩,⟨⟨Z689,(R (R Z4869 u12 12) u76 76),Z689,Z689⟩,⟨(R u65 Z1695 65),Z5544,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u46 Z2458 46),Z7069,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3708⟩,⟨⟨Z917,Z4973,Z917,Z917⟩,⟨Z1839,(R Z5695 u100 100),Z1839,Z1839⟩,⟨Z2675,Z7701,Z2675,Z2675⟩,(R (R Z4021 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z4997 u100 100),Z976,Z976⟩,⟨Z1925,Z5725,Z1925,Z1925⟩,⟨Z2764,Z7827,Z2764,Z2764⟩⟩,⟨⟨Z294,Z4704,Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z5122 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2154 46),Z5827,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z473,(R (R (R Z4814 u12 12) u76 76) u100 100),Z473,Z473⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5327 u96 96),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2334,Z6890,Z2334,Z2334⟩,Z3528⟩,⟨⟨Z799,(R (R Z4891 u12 12) u76 76),Z799,Z799⟩,⟨Z1756,(R Z5612 u96 96),Z1756,Z1756⟩,⟨(R u121 Z2538 121),(R Z7318 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4296,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,Z5015,Z999,Z999⟩,⟨(R u7 Z1986 7),Z5753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u119 Z2868 119)⟩,⟨⟨(R u71 Z318 71),(R (R Z4744 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,Z5153,Z1205,Z1205⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,Z3335⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4835 u12 12) u76 76) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5365,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6934,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3589⟩,⟨⟨(R u65 Z854 65),Z4914,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z5648 u96 96),Z1790,Z1790⟩,⟨Z2596,Z7469,Z2596,Z2596⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4484 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,Z5035,Z1062,Z1062⟩,⟨Z2042,Z5772,Z2042,Z2042⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4761 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5188,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2237,Z6795,Z2237,Z2237⟩,Z3415⟩,⟨⟨Z652,(R (R Z4853 u12 12) u76 76),Z652,Z652⟩,⟨(R u28 Z1611 28),(R Z5511 u96 96),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2432,(R Z6990 u116 116),Z2432,Z2432⟩,Z3649⟩,⟨⟨Z902,Z4942,Z902,Z902⟩,⟨Z1827,(R Z5672 u100 100),Z1827,Z1827⟩,⟨(R u119 Z2657 119),(R Z7562 u116 116),(R u119 Z2657 119),(R u119 Z2657 119)⟩,(R (R Z3985 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4610,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5065,Z1103,Z1103⟩,⟨(R Z2081 u100 100),Z5805,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4782 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),(R Z5245 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2269,Z6858,Z2269,Z2269⟩,Z3473⟩,⟨⟨(R u7 Z707 7),(R (R Z4874 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5576,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u46 Z2469 46),Z7074,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3742⟩,⟨⟨(R Z942 u27 27),(R Z4981 u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1894,(R Z5699 u100 100),Z1894,Z1894⟩,⟨Z2679,Z7713,Z2679,Z2679⟩,(R (R Z4028 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30119 ok30119)
