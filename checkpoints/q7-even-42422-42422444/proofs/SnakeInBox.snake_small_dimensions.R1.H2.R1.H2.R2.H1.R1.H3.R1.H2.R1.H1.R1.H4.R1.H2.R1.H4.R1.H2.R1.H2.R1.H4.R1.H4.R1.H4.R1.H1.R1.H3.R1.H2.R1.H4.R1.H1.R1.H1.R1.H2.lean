import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643325963) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 8412670155297269645356) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 7010528434717234380808) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943823) (lf 891813887597920312) (lf 16040943823) (lf 16040943823))) (node (node (lf 900799099506311300) (lf 100067101294636) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 1117002670965063734) (lf 11879686315) (lf 11879686315)) (node (lf 13758922892) (lf 6125057699778824273932) (lf 13758922892) (lf 13758922892)) (lf 3326221)) (node (node (lf 5435957257) (lf 16644866148) (lf 5435957257) (lf 5435957257)) (node (lf 12416622741) (lf 1117018065336041544) (lf 12416622741) (lf 12416622741)) (node (lf 135804250415255) (lf 909808493958610964) (lf 135804250415255) (lf 135804250415255)) (lf 3440955)) (node (node (lf 8043618171440365453450) (lf 837764092583575592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102266662387868) (lf 1117021365750022244) (lf 102266662387868) (lf 102266662387868)) (node (lf 195719848542244) (lf 7305739405685070168100) (lf 195719848542244) (lf 195719848542244)) (lf 3539307))) (node (node (node (lf 1335429) (lf 1053944576715079738) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 1117019162968637484) (lf 56627600613411) (lf 56627600613411)) (node (lf 40136939708425) (lf 8781478916191355863048) (lf 40136939708425) (lf 40136939708425)) (lf 679987)) (node (node (lf 80999653353768227677749252) (lf 125356405981236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 139653010604086) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 7010591487311040937996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326231)) (node (node (lf 10403094675) (lf 136349911154716) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 139653010784332) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 828744800177422358) (lf 136903762043093) (lf 136903762043093)) (lf 3342663)) (node (node (lf 88521223348365) (lf 136351924568104) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371806279240076607646) (lf 5903624711100845686792) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007335) (lf 7010555472807673069606) (lf 15504007335) (lf 15504007335)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 136354743484427) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 1117004869854134324) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270277) (lf 5903624713299868942348) (lf 14564270277) (lf 14564270277)) (lf 16712130743)) (node (node (lf 253969) (lf 126456320278586) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 136354475753530) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134467) (lf 7231817312605183361044) (lf 14430134467) (lf 14430134467)) (lf 3227941)) (node (node (lf 954848892909928580) (lf 7379517370382741323804) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 8486529211176512684116) (lf 3825655849) (lf 3825655849)) (node (lf 1558297154224275482) (lf 6494019610548032061466) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424597)) (node (node (lf 10805829787) (lf 126458870415400) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 675614716265152520) (lf 15235326147) (lf 15235326147)) (node (lf 16711999717) (lf 7969876236634862157862) (lf 16711999717) (lf 16711999717)) (lf 12214255627))) (node (node (node (lf 1105927) (lf 11543085096) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 139653010587700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 6051225687487578062860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204243271870)) (node (node (lf 1433739) (lf 128657088397396) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 1117009269242888264) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708308) (lf 7305658332095684329492) (lf 118761551708308) (lf 118761551708308)) (lf 3440941)) (node (node (lf 963870386419851398) (lf 1144030864054321180) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819325107) (lf 136354476015706) (lf 12819325107) (lf 12819325107)) (node (lf 1859683) (lf 6494001601647080685604) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 2617548835) (lf 7527091331768779194412) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 7305649318299359805448) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411962027) (lf 7231979457584931782704) (lf 131407411962027) (lf 131407411962027)) (lf 2031623)))) (node (node (node (node (lf 548869) (lf 136350984929291) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1144030865128063020) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 7305703361494888349704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718415) (lf 101161378644024) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 119858310889516) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 1117004869988352054) (lf 11611234445) (lf 11611234445)) (node (lf 6376005711) (lf 7453223273088327909388) (lf 6376005711) (lf 6376005711)) (lf 3260687)) (node (node (lf 9731940489) (lf 16644915306) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1117021363870974024) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 6272586621870053474326) (lf 972895731106496662) (lf 972895731106496662)) (lf 3350935)) (node (node (lf 18143888236557) (lf 136350984929320) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 139654621642858) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789637) (lf 7305766427282834440228) (lf 15369789637) (lf 15369789637)) (lf 3309935))) (node (node (node (lf 1597575) (lf 963880277192015879) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 7379517383576880857140) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 7969849198544423469064) (lf 48933703852101) (lf 48933703852101)) (lf 2023603)) (node (node (lf 81000834017453136196747268) (lf 17047126068) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449600047) (lf 1117021362663014454) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010118275088) (lf 828739302619283468) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3277083)) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8634112166567665778764) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622493385) (lf 972859988790345750) (lf 123709622493385) (lf 123709622493385)) (lf 3195211)) (node (node (lf 720662262378037388) (lf 139651399090216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516145) (lf 7231790284410349322248) (lf 516145) (lf 516145)) (node (lf 16577781959) (lf 8781442903887011250214) (lf 16577781959) (lf 16577781959)) (lf 9060024331))) (node (node (node (lf 2483200005) (lf 17047683083) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 8486457135990288580660) (lf 31338833174537) (lf 31338833174537)) (node (lf 972888033719779464) (lf 6493920523659648335884) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577781975)) (node (node (lf 385035) (lf 116561655005256) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 1117021362931449914) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 6272613642368306118676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260711)) (node (node (lf 954862087519248516) (lf 8633895967397272535068) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136351858475188) (lf 8634112170965712289876) (lf 136351858475188) (lf 136351858475188)) (node (lf 14698561690) (lf 7305739400187512029210) (lf 14698561690) (lf 14698561690)) (lf 3359063)) (node (node (lf 12819095707) (lf 1035953265466703912) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 6789095448238279049224) (lf 14161633475) (lf 14161633475)) (node (lf 1876169) (lf 891803991993270310) (lf 1876169) (lf 1876169)) (lf 13422878792))) (node (node (node (lf 581639) (lf 13422362664) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 1144039661758087220) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 7010456379322219577356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3252619)) (node (node (lf 1695879) (lf 15034138710) (lf 1695879) (lf 1695879)) (node (lf 6863008549520194945170) (lf 1117010368754532424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 792714903646765076) (lf 52232775721031) (lf 52232775721031)) (lf 3244337)) (node (node (lf 32437539397651) (lf 1035951070067343388) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824091) (lf 1117021365078933594) (lf 12550824091) (lf 12550824091)) (node (lf 15504023779) (lf 7453232293481722200100) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 6272640657369000624136) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857656139946) (lf 882802289357127728) (lf 130857656139946) (lf 130857656139946)) (lf 2080779)))) (node (node (node (node (lf 548875) (lf 1026919677798285323) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 1026943871886327852) (lf 125906229436549) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 8781442887394336833544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773485231) (lf 891817185193279550) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 614411) (lf 16644407340) (lf 614411) (lf 614411)) (node (lf 11611185293) (lf 8634031089679745056822) (lf 11611185293) (lf 11611185293)) (node (lf 7449731147) (lf 7305658327697637818380) (lf 7449731147) (lf 7449731147)) (lf 3195157)) (node (node (lf 11879456905) (lf 810733698323644444) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1117009269511323724) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 6789149499130388987926) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195205)) (node (node (lf 1279039888305635340) (lf 123157382332456) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866527) (lf 6051162634893771505672) (lf 140200551866527) (lf 140200551866527)) (node (lf 125909249589412) (lf 891802891542118436) (lf 125909249589412) (lf 125909249589412)) (lf 3391859))) (node (node (node (lf 1335443) (lf 1053952273296474184) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8633895980591412068404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 7969876220142187741192) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 135255098540210)) (node (node (lf 112711552835717) (lf 126456051843126) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 7896107285733515526202) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 5682272796012252938260) (lf 6107619411) (lf 6107619411)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 8633850931400998748188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 139654621397068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9150593986187843240136) (lf 6789122479731647971354) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3539277)) (node (node (lf 4228128799) (lf 123159530078248) (lf 4228128799) (lf 4228128799)) (node (lf 1441185969377509408) (lf 666607517949919240) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 131407143526567) (lf 7453313359374526644262) (lf 131407143526567) (lf 131407143526567)) (lf 10470121500))) (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 8634040095779488186420) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 7305577262904345001996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130745)) (node (node (lf 647215) (lf 126457259802696) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1117004871196311624) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 7305631310497920057364) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3457321)) (node (node (lf 10256777044238822162438) (lf 1008916278163341340) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16644513972) (lf 139654621462612) (lf 16644513972) (lf 16644513972)) (node (lf 12913148743045081579550) (lf 7453223284083444187168) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277145)) (node (node (lf 1297054836638056464) (lf 7527082324569524437036) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55530505183301) (lf 7231844327605877866504) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 7453313361573549899818) (lf 1925227) (lf 1925227)) (lf 14362402902))) (node (node (node (lf 1630343) (lf 14630469672) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1144042960293019700) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 693631313797922828) (lf 42336231399437) (lf 42336231399437)) (lf 3211529)) (node (node (lf 7600842271574581133446) (lf 125358956118106) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11363446580124630417428) (lf 1117012567777820744) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 65427317907527) (lf 7231979442191768993812) (lf 65427317907527) (lf 65427317907527)) (lf 3391797)) (node (node (lf 85232590957989897410068490) (lf 8634103132980131954716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 139653279383652) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772475619) (lf 7969759141945038684196) (lf 15772475619) (lf 15772475619)) (lf 3359079)) (node (node (lf 12013854883) (lf 7822320301741961707564) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 7231871349203642138632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 7305766438277950718008) (lf 1957999) (lf 1957999)) (lf 98959536488459)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139650056749067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 8486529189186280128556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 7453313342881852227592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1949872) (lf 7969885260326791331908) (lf 1949872) (lf 1949872))) (node (node (lf 1663115) (lf 116560312827956) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1117012566569861174) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 7969759128750899150860) (lf 13893198023) (lf 13893198023)) (lf 3211543)) (node (node (lf 1543675923) (lf 981870486713860124) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1144031966787190860) (lf 101717107957911) (lf 101717107957911)) (node (lf 189121973370952) (lf 6789194535126662774806) (lf 189121973370952) (lf 189121973370952)) (lf 3211591)) (node (node (lf 88521223397517) (lf 981884780365135912) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196298414) (lf 7010393326728413020168) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13208400242012121219110) (lf 6494019617145101828134) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539315))) (node (node (node (lf 1089541) (lf 16644833291) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 8633977045384704884788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 972852292208951304) (lf 110514274869385) (lf 110514274869385)) (lf 7986667575)) (node (node (lf 7527046286980976582794) (lf 116560715481146) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1117002671233499194) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 6125012668180596998164) (lf 14698586323) (lf 14698586323)) (lf 3244321)) (node (node (lf 10182981059645083369476) (lf 8486313007608072929308) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 1035951073825439828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 720660608143589402) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260753)) (node (node (lf 6375596059) (lf 1035947767908483112) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 6493929528659879837704) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 8781478932684030279718) (lf 131407143297191) (lf 131407143297191)) (lf 11543830572))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 1026943872423198772) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206509478091) (lf 666609716973174796) (lf 129206509478091) (lf 129206509478091)) (lf 17114775790)) (node (node (lf 1302673) (lf 117661435084876) (lf 1302673) (lf 1302673)) (node (lf 12550840499) (lf 1008922878185996360) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530389) (lf 738671708118220820) (lf 119311307530389) (lf 119311307530389)) (lf 3260715)) (node (node (lf 118209782145171) (lf 1117004868243521564) (lf 118209782145171) (lf 118209782145171)) (node (lf 32439015923739) (lf 139653010866262) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101264032) (lf 828750297735561248) (lf 15101264032) (lf 15101264032)) (lf 3490139)) (node (node (lf 1008894837821505680) (lf 8633886968994110799916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 6272631650169745866760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 7305739412282139934768) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 15301959780))) (node (node (node (lf 79791760605864921497911300) (lf 15704342568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510458404) (lf 7822320307239519846454) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758972100) (lf 7010483400919983849484) (lf 13758972100) (lf 13758972100)) (lf 3326217)) (node (node (lf 3288473613) (lf 15436873830) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 136354475868232) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 7453376399873705295892) (lf 119311441748167) (lf 119311441748167)) (lf 3522869)) (node (node (lf 120409073868947) (lf 1117019161894895644) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532061) (lf 136355147153514) (lf 1532061) (lf 1532061)) (node (lf 15772442787) (lf 792723699739787300) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 8486421102795223040044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 7969741112153366380552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1648378493358686254) (lf 882806687403638840) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 15032713227))))) (node (node (node (node (node (lf 90117) (lf 16644137000) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 8486457131592242069548) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 6789194527430081380360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943791) (lf 909828285167910968) (lf 16040943791) (lf 16040943791))) (node (node (lf 109960357789828) (lf 109962706092076) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292621) (lf 1008918478931460150) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 6272631652368769122316) (lf 1695823) (lf 1695823)) (lf 3162383)) (node (node (lf 3288604689) (lf 17047519332) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1144039663100264520) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 81370169344020) (lf 118211661586583) (lf 118211661586583)) (lf 3473723)) (node (node (lf 8043618172539877081226) (lf 981879282806915112) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 1144042963514245220) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 7453313358275015016484) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162479))) (node (node (node (lf 1597573) (lf 136351924568075) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 1117021361991925804) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 7231979435594699227144) (lf 48933703852103) (lf 48933703852103)) (lf 1666396739890462770)) (node (node (lf 81000833945388945089052676) (lf 126455917625396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 7231952416195958210572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162395)) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 8486529206778466173004) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509769) (lf 7305793441184017317910) (lf 123709622509769) (lf 123709622509769)) (lf 3457353)) (node (node (lf 10805813397) (lf 954873077803057192) (lf 10805813397) (lf 10805813397)) (node (lf 4228325425) (lf 6124985639985762959368) (lf 4228325425) (lf 4228325425)) (node (lf 16577847527) (lf 7305703377987562766374) (lf 16577847527) (lf 16577847527)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 139653278367755) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 1144026467618357300) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 6051198665889813790732) (lf 119310502109321) (lf 119310502109321)) (lf 17114783975)) (node (node (lf 385041) (lf 16644522042) (lf 385041) (lf 385041)) (node (lf 3288719401) (lf 139653010636858) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 7305604288900155785236) (lf 14430134419) (lf 14430134419)) (lf 3162407)) (node (node (lf 954862087519248530) (lf 7527091322972686172188) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825639465) (lf 8634103163766457532500) (lf 3825639465) (lf 3825639465)) (node (lf 1558295504352788506) (lf 6789167515727921758234) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473749)) (node (node (lf 10805829783) (lf 128657893703720) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 7969669054559328321544) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 7453376409769309945894) (lf 2040039) (lf 2040039)) (lf 12214951990))) (node (node (node (lf 73735) (lf 12080021544) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 8486529193584326639668) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634004080183119200394) (lf 6125012663782550487052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162371)) (node (node (lf 1695883) (lf 16644735060) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 1144030867007111240) (lf 12282388627) (lf 12282388627)) (node (lf 117112082825364) (lf 747678907372978196) (lf 117112082825364) (lf 117112082825364)) (lf 3457325)) (node (node (lf 7896026205551422750854) (lf 1117010365801742364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325099) (lf 1117018066544001114) (lf 12819325099) (lf 12819325099)) (node (lf 6913040483) (lf 6789149506826970382372) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 7453223270889304653832) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407411765419) (lf 7305766433879904206896) (lf 131407411765419) (lf 131407411765419)) (lf 2031751)))) (node (node (node (node (lf 548871) (lf 136350985707564) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 1144031964639707180) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393167559) (lf 7453277314084833198088) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114718383) (lf 7305793463174249873470) (lf 17114718383) (lf 17114718383))) (node (node (lf 106507) (lf 15033794604) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 7896161326730020814902) (lf 11879686309) (lf 11879686309)) (node (lf 7449747535) (lf 7969732107153134878732) (lf 7449747535) (lf 7449747535)) (lf 3293455)) (node (node (lf 10805715085) (lf 17047568490) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 1144042961635197000) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068054) (lf 6125057705276382412822) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3408193)) (node (node (lf 15944730714125) (lf 139649519812648) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 5460866824533992112136) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789605) (lf 7305793448880598712356) (lf 15369789605) (lf 15369789605)) (lf 3342703))) (node (node (node (lf 1204363) (lf 123158724673543) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 7527091336166825705524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 855758702299824136) (lf 44535120437257) (lf 44535120437257)) (lf 1859795)) (node (node (lf 112709673787525) (lf 117659958689846) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 139654621216822) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 7969822179145682452492) (lf 1728595) (lf 1728595)) (lf 3326235)) (node (node (lf 14161207443) (lf 1008900885000323100) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 1117019165116121164) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930389) (lf 6051252716781923729434) (lf 136904298930389) (lf 136904298930389)) (lf 3342667)) (node (node (lf 1302559) (lf 1035940071326973992) (lf 1302559) (lf 1302559)) (node (lf 516129) (lf 7305577260705321746440) (lf 516129) (lf 516129)) (node (lf 16577781927) (lf 7010591501604692099110) (lf 16577781927) (lf 16577781927)) (lf 100064618266635))) (node (node (node (lf 4630683653) (lf 10469310492) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 8634031088580233429044) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 6789068428839538032652) (lf 1663051) (lf 1663051)) (lf 16577781943)) (node (node (lf 647179) (lf 119860189937736) (lf 647179) (lf 647179)) (node (lf 11879686289) (lf 139654621249594) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 6789122476433113088020) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 1237015) (lf 1116992773615435804) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1117019165652992084) (lf 136351858475188) (lf 136351858475188)) (node (lf 14698496154) (lf 7453313352777456877594) (lf 14698496154) (lf 14698496154)) (lf 3178841)) (node (node (lf 12819095703) (lf 136354743484456) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 7305604282303086018568) (lf 15235375299) (lf 15235375299)) (node (lf 16711983305) (lf 972868784883367974) (lf 16711983305) (lf 16711983305)) (lf 13422362635))) (node (node (node (lf 1122439) (lf 13690830888) (lf 1122439) (lf 1122439)) (node (lf 8633913991695749628042) (lf 8634112153373526245428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 7231817308207136849932) (lf 1679437) (lf 1679437)) (lf 3318163)) (node (node (lf 1433759) (lf 128657222615126) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 1144031966518755400) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 7305739396888977145876) (lf 52232775720983) (lf 52232775720983)) (lf 3309873)) (node (node (lf 50031738724379) (lf 136354475507740) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 1035953273654001764) (lf 12550758555) (lf 12550758555)) (node (lf 15772459235) (lf 7969741127546529169444) (lf 15772459235) (lf 15772459235)) (lf 3457381)) (node (node (lf 12013838499) (lf 8633895976193365557292) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 6494001586253917896712) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857655943338) (lf 891809488611885104) (lf 130857655943338) (lf 130857655943338)) (lf 123155771523083)))) (node (node (node (node (lf 286739) (lf 136351522545716) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 1053965469650599980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486430125394151096454) (lf 7010591485112017682440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452495) (lf 7969885257028256448574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1155211) (lf 17047060524) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1117009268034928694) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (lf 3227925)) (node (node (lf 11879587985) (lf 819740897712603164) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 1144030867275546700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 7305658333195195957270) (lf 1777753) (lf 1777753)) (lf 3227973)) (node (node (lf 1279038238836817932) (lf 1035926877187244072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833775) (lf 6272523563778688778248) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 7969885242734605287460) (lf 1892455) (lf 1892455)) (lf 3424627))) (node (node (node (lf 1597587) (lf 136353133191244) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 7822320306140008218676) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460469257547055112) (lf 891787498379329544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2023543)) (node (node (lf 6346382602072256233604) (lf 128655075131446) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1008916280176607290) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 7231799298206673846292) (lf 6107586627) (lf 6107586627)) (lf 3522845)) (node (node (lf 1220629) (lf 1116987276057215004) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1117010369559838804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638600) (lf 7010483408616565243930) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3178833)) (node (node (lf 6375612447) (lf 136353669611560) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8781316786604770230280) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 828753596270444582) (lf 127008828350631) (lf 127008828350631)) (lf 1105960))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (node (lf 10920724719606218145828) (lf 8412697181293080428596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 99740291233317385855918090) (lf 7453151215494289850380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16711884985)) (node (node (lf 81605370723245044590002182) (lf 128656283091016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 1144026468960534600) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 720657309608706068) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522857)) (node (node (lf 10256777044239291965446) (lf 8412616103305648078876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1531963) (lf 1117012568717344854) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 738678306127511584) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3342681)) (node (node (lf 123705863954589) (lf 7822230229749414133804) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 7305631303900850290696) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 7453340383171314171946) (lf 61030076604459) (lf 61030076604459)) (lf 1835143))) (node (node (node (lf 40134926016521) (lf 1835048) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 7379535399074901999670) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 6125039685380314759180) (lf 44535388872717) (lf 44535388872717)) (lf 3227913)) (node (node (lf 1187857) (lf 16644784218) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 1026943873765376072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 7305793440084505690132) (lf 52232641372183) (lf 52232641372183)) (lf 3424565)) (node (node (lf 120407194837147) (lf 1117018062383251484) (lf 120407194837147) (lf 120407194837147)) (node (lf 855786745484361882) (lf 1053968771675144294) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007363) (lf 6789194542823244169252) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 15235080355) (lf 1008916279237083180) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 7305658325498614562824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076833871) (lf 855785089639366712) (lf 61030076833871) (lf 61030076833871)) (lf 100059182333963)))) (node (node (node (node (lf 1106053) (lf 139650190983179) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1117018063456993324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 828737103596027912) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 972885277557784644) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 117659824472116) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1026943872557416502) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 765688908775505932) (lf 16040714443) (lf 16040714443)) (lf 3227927)) (node (node (lf 1812111379) (lf 123155771621404) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 8486484170782192386124) (lf 105015777091751) (lf 105015777091751)) (node (lf 189121973354568) (lf 7305703369191469744150) (lf 189121973354568) (lf 189121973354568)) (lf 3227975)) (node (node (lf 10805813403) (lf 123157516566568) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196298398) (lf 7305541231908302716936) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13208400238163494748198) (lf 6789167522324991524902) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3252619))) (node (node (node (lf 872488965) (lf 17047486471) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 1117002670830846004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270279) (lf 972852292611670024) (lf 14564270279) (lf 14564270279)) (lf 17114800375)) (node (node (lf 7527046286980775231620) (lf 117660227125306) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1117004870256787514) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 6272586620770541846548) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 117110136283283) (lf 8633886960198017777692) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 1053965472334954580) (lf 1515577) (lf 1515577)) (node (lf 1117015867454554312) (lf 6789140494130157486106) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3342673)) (node (node (lf 4228112407) (lf 1053962166686400552) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 6789077433839769534472) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 7305766428382346068006) (lf 135805189808295) (lf 135805189808295)) (lf 11543085067))) (node (node (node (lf 11074183301) (lf 128653330300956) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1035951071677956148) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 8781316788803793485836) (lf 120410282221763) (lf 120410282221763)) (lf 140204243271870)) (node (node (lf 1433745) (lf 15034056780) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 8412670170690432434248) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 7969732111551181389844) (lf 117112149942421) (lf 117112149942421)) (lf 3309867)) (node (node (lf 819742003734659206) (lf 1144026466007744540) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629418) (lf 1117019165787209814) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843360) (lf 7305793446681575456800) (lf 1843360) (lf 1843360)) (lf 3162463)) (node (node (lf 123156108132508) (lf 1116991675177533484) (lf 123156108132508) (lf 123156108132508)) (node (lf 117111478853827) (lf 6493992579054663139336) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630363545428901930) (lf 7453313364872084783152) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 15436144742))) (node (node (node (lf 9740205152083120300038) (lf 2031656) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1351104630041640972) (lf 7896107283534492270646) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713499443340) (lf 7231844329804901122060) (lf 112713499443340) (lf 112713499443340)) (lf 3178765)) (node (node (lf 5435957261) (lf 15705309290) (lf 5435957261) (lf 5435957261)) (node (lf 12148170917) (lf 139653010751560) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748119) (lf 891794095449096212) (lf 119311441748119) (lf 119311441748119)) (lf 3408183)) (node (node (lf 6862900449933387776138) (lf 1117021360918183964) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482925) (lf 139653682036842) (lf 1482925) (lf 1482925)) (node (lf 8634112179769926238370) (lf 7969786163542802956324) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 1351717) (lf 1117004869317263404) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 8781397851398063046664) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503516619794991923246) (lf 7453376419664914595896) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 125351036780555))))) (node (node (node (node (node (lf 155653) (lf 810742494416699403) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 8634031084182186917932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 7010555456314998652936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718439) (lf 8781560007372927746104) (lf 17114718439) (lf 17114718439))) (node (node (lf 109960827576454) (lf 112161729380396) (lf 109960827576454) (lf 109960827576454)) (node (lf 11611234469) (lf 8412634131997808754742) (lf 11611234469) (lf 11611234469)) (node (lf 5436465227) (lf 6789140486433576091660) (lf 5436465227) (lf 5436465227)) (lf 3211535)) (node (node (lf 5436088337) (lf 16644882534) (lf 5436088337) (lf 5436088337)) (node (lf 12148056213) (lf 8634112164368642523208) (lf 12148056213) (lf 12148056213)) (node (lf 135804116066455) (lf 1071938082557263892) (lf 135804116066455) (lf 135804116066455)) (lf 3506491)) (node (node (lf 1286173) (lf 123156845396008) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 139654621593700) (lf 4228341815) (lf 4228341815)) (node (lf 1603336999258325028) (lf 828752496758816804) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260783))) (node (node (node (lf 1204359) (lf 136351925231674) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1144042959756148780) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 7305766411889671651336) (lf 44535120453641) (lf 44535120453641)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 128654940913716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8634103147273783115830) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010252525584) (lf 7305739392490930634764) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3195163)) (node (node (lf 14161191059) (lf 6715389547731715719196) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1117018065604477004) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930391) (lf 882787995705966614) (lf 136904298930391) (lf 136904298930391)) (lf 3490121)) (node (node (lf 10805813389) (lf 123158724673576) (lf 10805813389) (lf 10805813389)) (node (lf 4228325409) (lf 6493920521460625080328) (lf 4228325409) (lf 4228325409)) (node (lf 16040911047) (lf 7453277330577507614758) (lf 16040911047) (lf 16040911047)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 136355146424426) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 7896161325630509187124) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490495625) (lf 6124985642184786214924) (lf 13490495625) (lf 13490495625)) (lf 17114783959)) (node (node (lf 647185) (lf 17047175226) (lf 647185) (lf 647185)) (node (lf 3288703017) (lf 1144039662160740410) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 693635711844433940) (lf 14698569923) (lf 14698569923)) (lf 3211559)) (node (node (lf 954862087049461892) (lf 1008906382558543900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 1117018066141347924) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 7453250302382673575962) (lf 120410684874907) (lf 120410684874907)) (lf 3490133)) (node (node (lf 12819112095) (lf 16644833320) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 5903651732698609958920) (lf 14161600707) (lf 14161600707)) (node (lf 1892553) (lf 891803991053746214) (lf 1892553) (lf 1892553)) (lf 12482723851))) (node (node (node (lf 188423) (lf 12214255656) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 8634103146174271488052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 6272586616372495335436) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3187075)) (node (node (lf 1302663) (lf 17047388244) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 1008923977697640520) (lf 12550824099) (lf 12550824099)) (node (lf 118761551593620) (lf 6789194534027151147028) (lf 118761551593620) (lf 118761551593620)) (lf 3522861)) (node (node (lf 1269787) (lf 1144031963565965340) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 8634112174264247173210) (lf 12819325083) (lf 12819325083)) (node (lf 7181475939) (lf 7010510435711887654948) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 2886000675) (lf 7896026213243641315372) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342661) (lf 738665111048454152) (lf 112713432342661) (lf 112713432342661)) (node (lf 129207851638955) (lf 855780691592855600) (lf 129207851638955) (lf 129207851638955)) (lf 2031627)))) (node (node (node (node (lf 155659) (lf 900818890580885556) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 8486484153190006341676) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 792708306576998408) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203773485287) (lf 882809985938522174) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 221195) (lf 125355869110316) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 8412670160794827784246) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8781388846397831544844) (lf 5302214727) (lf 5302214727)) (lf 3326223)) (node (node (lf 11879456909) (lf 2081016) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 139654621364296) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 6789140491931134230550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 18143888187405) (lf 954862082686615592) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866551) (lf 5682227753418909384712) (lf 140200551866551) (lf 140200551866551)) (node (lf 125909316706469) (lf 882795692287361060) (lf 125909316706469) (lf 125909316706469)) (lf 3482023))) (node (node (node (lf 1335435) (lf 123158724673547) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7822239241346715402292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 7305793433487435923464) (lf 48933166948361) (lf 48933166948361)) (lf 1859763)) (node (node (lf 112711552868493) (lf 15033876534) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 7527172404258653405242) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 7453367388276404027404) (lf 5839167571) (lf 5839167571)) (lf 3375389)) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 1117021364139409484) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762026697) (lf 6125039693076896153626) (lf 136903762026697) (lf 136903762026697)) (lf 3440973)) (node (node (lf 2214846491) (lf 136353132675112) (lf 2214846491) (lf 2214846491)) (node (lf 3825606689) (lf 7453151213295266594824) (lf 3825606689) (lf 3825606689)) (node (lf 15503777959) (lf 7231952430489609371686) (lf 15503777959) (lf 15503777959)) (lf 112159246352395))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 1117009267900710964) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 7010429357724455305228) (lf 58829979623499) (lf 58829979623499)) (lf 16577650871)) (node (node (lf 385055) (lf 15034024008) (lf 385055) (lf 385055)) (node (lf 97318457409680) (lf 7822338331533634011208) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 7010483405318030360596) (lf 48933972254741) (lf 48933972254741)) (lf 3326247)) (node (node (lf 10256632915856606773254) (lf 1116994972638724124) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136351858475188) (lf 1117021364676280404) (lf 136351858475188) (lf 136351858475188)) (node (lf 120410617757850) (lf 828746999200677914) (lf 120410617757850) (lf 120410617757850)) (lf 3211609)) (node (node (lf 1318945) (lf 139653278367784) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 6789122469836043321352) (lf 1613893) (lf 1613893)) (node (lf 2040009) (lf 6789194546121779052586) (lf 2040009) (lf 2040009)) (lf 13691314252))) (node (node (node (lf 1237127) (lf 14227767336) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1117019163505508404) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 7305604284502109274124) (lf 44535388921925) (lf 44535388921925)) (lf 3350935)) (node (node (lf 1695903) (lf 16644751446) (lf 1695903) (lf 1695903)) (node (lf 1387139475112869924) (lf 1008926176720928840) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106488855) (lf 828743700665794580) (lf 48934106488855) (lf 48934106488855)) (lf 3326257)) (node (node (lf 85231410240267290920763402) (lf 139653010391068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 1053967672163516516) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 6789167521225479897124) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 15235063971) (lf 1116992774689177644) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 6789149491433807593480) (lf 125907840311429) (lf 125907840311429)) (node (lf 129207784521898) (lf 891809489551409200) (lf 129207784521898) (lf 129207784521898)) (lf 136349911965724)))) (node (node (node (node (lf 548883) (lf 136351521865739) (lf 548883) (lf 548883)) (node (lf 1026919682631049378) (lf 136354475638828) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 7231952413996934955016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9372022478413690945710) (lf 972881979022901310) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269899) (lf 100067638165556) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8412679167994082541622) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 6789167508031340363788) (lf 7449731143) (lf 7449731143)) (lf 3277077)) (node (node (lf 792721505079361672) (lf 837755296490520604) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091763) (lf 8043744298613848326220) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603593) (lf 747680006884605974) (lf 48934106603593) (lf 48934106603593)) (lf 3342661)) (node (node (lf 1279039888305586188) (lf 1053941275965161512) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551833759) (lf 6493884492663606050824) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808136231) (lf 891802892481642532) (lf 61029808136231) (lf 61029808136231)) (lf 3473779))) (node (node (node (lf 1597603) (lf 963886874261880843) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 7896107282434980642868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 7969885227341442498568) (lf 119310502125765) (lf 119310502125765)) (lf 7986798679)) (node (node (lf 7526974222789667537028) (lf 16644489270) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 8412616119798322495546) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 7305586274501646270484) (lf 6107586579) (lf 6107586579)) (lf 3178785)) (node (node (lf 46732801187861) (lf 1144008873821437980) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1117012568583127124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570708) (lf 7231844337501482516506) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211601)) (node (node (lf 2080595991) (lf 136353803845672) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 6051207670890045292552) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 7969822193439333613606) (lf 135805726941383) (lf 135805726941383)) (lf 327691))) (node (node (node (lf 10000375941) (lf 119857237147676) (lf 10000375941) (lf 10000375941)) (node (lf 10920724719606218129416) (lf 8486484157588052852788) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 99740291233317385788735498) (lf 666609716033650700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136905708208312)) (node (node (lf 1187979) (lf 16644636744) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 7896161336625625464904) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522401300) (lf 7231862348601457147924) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195179)) (node (node (lf 84023517546408279781031942) (lf 1117002669220233244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115755) (lf 1026943874704900182) (lf 34638576115755) (lf 34638576115755)) (node (lf 1576312102153994270) (lf 6789149504627947126816) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3359067)) (node (node (lf 123705863938193) (lf 8043591158634331406380) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 720650712538939400) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 7010591507102250238000) (lf 58830516477995) (lf 58830516477995)) (lf 1835019))) (node (node (node (lf 9740061023700435124228) (lf 15301640232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 1116994974383554614) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 6272613637970259607564) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3260681)) (node (node (lf 1140957193) (lf 17047437402) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112755220) (lf 1035951073020133448) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151174) (lf 882786896194338836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473717)) (node (node (lf 120409073885339) (lf 1144039660147474460) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532085) (lf 136354878718054) (lf 1532085) (lf 1532085)) (node (lf 15504007331) (lf 7305703376888051138596) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 12013887651) (lf 1117002670293975084) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 7453232278088559411208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503516619794991923246) (lf 7305793459875714990136) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960223064104)))) (node (node (node (node (lf 1138821) (lf 900822189384204346) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049348) (lf 1144039661221216300) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 7969822176946659196936) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 972886377069412422) (lf 811091) (lf 811091))) (node (node (lf 24740957921293) (lf 119858847760436) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449485359) (lf 1035951071812173878) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 6789194529629104635916) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 1812127763) (lf 1026906483658653724) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 1117012568046256204) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 792716003158392854) (lf 123709622509781) (lf 123709622509781)) (lf 3260743)) (node (node (lf 10537361557) (lf 1035927976698888232) (lf 10537361557) (lf 10537361557)) (node (lf 1144019321196232862) (lf 5534689829625983565832) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16040911075) (lf 7453250308979743342630) (lf 16040911075) (lf 16040911075)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 17047486475) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 8486421107193269551156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 5534689831825006821388) (lf 119310502125705) (lf 119310502125705)) (lf 16712130791)) (node (node (lf 139275) (lf 15033909306) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 1117009268303364154) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 6789095454835348815892) (lf 14295916691) (lf 14295916691)) (lf 3326241)) (node (node (lf 117110136283269) (lf 1116991674103791644) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 136354475966548) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 6272640667264605274138) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 6375596055) (lf 136354072313896) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 7231799291609604079624) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7305793449980110340134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12080701492))) (node (node (node (lf 13221666949) (lf 16644276252) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1053965470187470900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 5682272791614206427148) (lf 129207314784459) (lf 129207314784459)) (lf 17114775742)) (node (node (lf 1695889) (lf 16644669516) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 8486457146985404858440) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 738671709057744916) (lf 119311307415701) (lf 119311307415701)) (lf 3326251)) (node (node (lf 963857191810515078) (lf 1008922875233206300) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814629402) (lf 1117021364810498134) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101264032) (lf 882793493264105504) (lf 15101264032) (lf 15101264032)) (lf 3277151)) (node (node (lf 123156108116112) (lf 1144013272941756460) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111747289283) (lf 6789140484234552836104) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630361895557480490) (lf 828759094768107568) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 15435874315))) (node (node (node (lf 79174032212100) (lf 2080808) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 1008916279908171830) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758972044) (lf 7305631306099873546252) (lf 13758972044) (lf 13758972044)) (lf 3195149)) (node (node (lf 2214731785) (lf 2031840) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 8486529204579442917448) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 891794096388620308) (lf 135804250415303) (lf 135804250415303)) (lf 3359035)) (node (node (lf 8043492070650799079562) (lf 1144042958682406940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482909) (lf 17047683296) (lf 1482909) (lf 1482909)) (node (lf 1876069) (lf 7010591500505180471332) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 29140078370853) (lf 1144026467081486380) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (node (lf 16040943847) (lf 891813886658396216) (lf 16040943847) (lf 16040943847)) (lf 126453166161960))))) (node (node (node (node (node (lf 286725) (lf 900814492802809900) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 1117009267363840044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 7231916385199915925512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911055) (lf 972878680488017976) (lf 16040911055) (lf 16040911055))) (node (node (lf 109960827576452) (lf 117659287601196) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119232770189) (lf 8633995060882726027318) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 7305649320498383061004) (lf 5436465223) (lf 5436465223)) (lf 3244303)) (node (node (lf 5436219409) (lf 17047535718) (lf 5436219409) (lf 5436219409)) (node (lf 828761849185206420) (lf 1117019164847685704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108004270019068102) (lf 5903651740395191353366) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162431)) (node (node (lf 18143888236565) (lf 1035922479140667432) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 1117021365884239974) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848296484) (lf 828752497698340900) (lf 195719848296484) (lf 195719848296484)) (lf 3285391))) (node (node (node (lf 1335431) (lf 954873081494143048) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 139654621134892) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 855758701360300040) (lf 48933166964745) (lf 48933166964745)) (lf 2023635)) (node (node (lf 81000834017453136398098442) (lf 16644472884) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 1117018064128081974) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 7453313345080875483148) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3244315)) (node (node (lf 10403111059) (lf 7379472334386467536924) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1144039663368699980) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043081) (lf 891795194960723990) (lf 136903762043081) (lf 136903762043081)) (lf 3162443)) (node (node (lf 10537312397) (lf 136352864206888) (lf 10537312397) (lf 10537312397)) (node (lf 4228259873) (lf 6789068426640514777096) (lf 4228259873) (lf 4228259873)) (node (lf 16040911015) (lf 7969786164642314584102) (lf 16040911015) (lf 16040911015)) (lf 1105931))) (node (node (node (lf 4630618117) (lf 136355146457194) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 8412670159695316156468) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270217) (lf 6272559594774731063308) (lf 14564270217) (lf 14564270217)) (lf 17114783927)) (node (node (lf 253963) (lf 112163608428616) (lf 253963) (lf 253963)) (node (lf 11215841098488869093392) (lf 1117019163908161594) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 6125039689778361270292) (lf 14698569875) (lf 14698569875)) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 8412535038512355262492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416630964) (lf 1144039663905570900) (lf 12416630964) (lf 12416630964)) (node (lf 14698561738) (lf 765696605356900378) (lf 14698561738) (lf 14698561738)) (lf 3539285)) (node (node (lf 10671579287) (lf 17047486504) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 6272586614173472079880) (lf 15235342531) (lf 15235342531)) (node (lf 2040037) (lf 7969885243834116915238) (lf 2040037) (lf 2040037)) (lf 12483387450))) (node (node (node (lf 319495) (lf 12482723880) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 1117018063993864244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 6789095450437302304780) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3195139)) (node (node (lf 1433735) (lf 119861129461846) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 8412679177889687191624) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 7305703368091958116372) (lf 1761367) (lf 1761367)) (lf 3178801)) (node (node (lf 32437673631771) (lf 1117012564825030684) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824107) (lf 1117019166055645274) (lf 12550824107) (lf 12550824107)) (node (lf 7181492323) (lf 7305658340891777351716) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 11208532131) (lf 1008906383632285740) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 7969732104954111623176) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857656139978) (lf 7305793455477668479024) (lf 130857656139978) (lf 130857656139978)) (lf 2031755)))) (node (node (node (node (lf 286731) (lf 981883680853491723) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1117012565898772524) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 7969786148149640167432) (lf 127008023044291) (lf 127008023044291)) (node (lf 140203773485263) (lf 7969876249829001691198) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 352267) (lf 126455380754476) (lf 352267) (lf 352267)) (node (lf 11879686285) (lf 8486457137089800208438) (lf 11879686285) (lf 11879686285)) (node (lf 6375989323) (lf 6789149493632830849036) (lf 6375989323) (lf 6375989323)) (lf 3178773)) (node (node (lf 10805715081) (lf 774704900767809564) (lf 10805715081) (lf 10805715081)) (node (lf 31339772698647) (lf 8043735291414593568844) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270018969750) (lf 7010501420816051503126) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178821)) (node (node (lf 1279039888305635348) (lf 981883680853491752) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866543) (lf 5903588682303826657288) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369543845) (lf 882795693226885156) (lf 15369543845) (lf 15369543845)) (lf 3359091))) (node (node (node (lf 1597579) (lf 1026930675532202056) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 8043600170231632674868) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 882780299124572168) (lf 48933703852041) (lf 48933703852041)) (lf 1728691)) (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 7822320309438543102010) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 891789697402585100) (lf 6107603027) (lf 6107603027)) (lf 3440925)) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1144042961903632460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930377) (lf 6272613645666841002010) (lf 136904298930377) (lf 136904298930377)) (lf 3490125)) (node (node (lf 2214846487) (lf 963886874261880872) (lf 2214846487) (lf 2214846487)) (node (lf 466977) (lf 666607517010395144) (lf 466977) (lf 466977)) (node (lf 131407143526599) (lf 7305739406784581795878) (lf 131407143526599) (lf 131407143526599)) (lf 10469212171))) (node (node (node (lf 10000343173) (lf 100066027552796) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1144030865664933940) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130777)) (node (node (lf 647199) (lf 125357748158536) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 8486421118188385828936) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 7231844334202947633172) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3408169)) (node (node (lf 10256777031044682629126) (lf 7822320292945868685340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16644513974) (lf 1144042962440503380) (lf 16644513974) (lf 16644513974)) (node (lf 120410617757850) (lf 7969822186842263846938) (lf 120410617757850) (lf 120410617757850)) (lf 3227993)) (node (node (lf 2214846493) (lf 136355146186792) (lf 2214846493) (lf 2214846493)) (node (lf 46734412161093) (lf 7010483398720960593928) (lf 46734412161093) (lf 46734412161093)) (node (lf 136354878750920) (lf 7969786166841337839658) (lf 136354878750920) (lf 136354878750920)) (lf 14227767307))) (node (node (node (lf 1368199) (lf 14362001448) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1117021362528796724) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 7453178237092054122508) (lf 44535388921869) (lf 44535388921869)) (lf 3178761)) (node (node (lf 1695919) (lf 15034171482) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869908) (lf 8412697192288196706376) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232641470535) (lf 7969822183543728963604) (lf 52232641470535) (lf 52232641470535)) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 136354744500324) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789603) (lf 7453250307880231714852) (lf 15369789603) (lf 15369789603)) (lf 3539301)) (node (node (lf 11476983971) (lf 1116994973712465964) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 7010510420318724866056) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071985919098699946) (lf 972874282441506864) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 139648445939723)))) (node (node (node (node (lf 548899) (lf 136351522578484) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 139653010522156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489772093574) (lf 7305739390291907379208) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958065) (lf 891820483728162884) (lf 1958065) (lf 1958065))) (node (node (lf 1400971) (lf 109963242962996) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1117010367546572854) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 7453250294686092181516) (lf 7449862223) (lf 7449862223)) (lf 3162391)) (node (node (lf 1204243) (lf 918820090991149084) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1117010369022967884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854937160) (lf 7453250300183650320406) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3162439)) (node (node (lf 88521223397525) (lf 136351521865768) (lf 88521223397525) (lf 88521223397525)) (node (lf 860289795624386718) (lf 6789032397843495747592) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219142) (lf 972867685371740196) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506547))) (node (node (node (lf 7158066364012550996100) (lf 136354072715354) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1008916279773954100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 891787499318853640) (lf 13490512069) (lf 13490512069)) (lf 7986798647)) (node (node (lf 7527046280383705464964) (lf 17047142454) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 8633977048683239768122) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 675621313334919188) (lf 14430150867) (lf 14430150867)) (lf 3211553)) (node (node (lf 10182981046450943836164) (lf 8412526031313100505116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 1026943874570682452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117012018962530504) (lf 7305631313796454940698) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244369)) (node (node (lf 4228112411) (lf 123159932780584) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 6124994647185017716744) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 828753597209968678) (lf 135805726941351) (lf 135805726941351)) (lf 1138728))) (node (node (node (lf 11074117765) (lf 15033663516) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1117012566435643444) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 7969660049559096819724) (lf 120410416455883) (lf 120410416455883)) (lf 140204310388927)) (node (node (lf 1187975) (lf 17047289928) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 8043735289215570313288) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 7305649324896429572116) (lf 119311307530437) (lf 119311307530437)) (lf 3244331)) (node (node (lf 100615985488019) (lf 8633995046589074866204) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576050203) (lf 136354475982934) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843416) (lf 7305739403486046912544) (lf 1843416) (lf 1843416)) (lf 3473755)) (node (node (lf 88521290514576) (lf 1008905284120641580) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926090784102505085681668) (lf 6125057697579801018376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098570) (lf 7231952435987167510576) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15301640203))) (node (node (node (lf 9740205138888510980100) (lf 15435874344) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068262641749675245580) (lf 7527172402059630149686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 6789122472035066576908) (lf 112713566560397) (lf 112713566560397)) (lf 3293449)) (node (node (lf 2214731789) (lf 15302656100) (lf 2214731789) (lf 2214731789)) (node (lf 12416622771) (lf 1053965471529648200) (lf 12416622771) (lf 12416622771)) (node (lf 103367511405016791359471638) (lf 882786897133862932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3506485)) (node (node (lf 120409073901723) (lf 8634112140179386712092) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532077) (lf 139653413601382) (lf 1532077) (lf 1532077)) (node (lf 15772442819) (lf 7453277329477995986980) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 15235113123) (lf 1144024268058198060) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 747672310303211528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1648378493627121710) (lf 7453367412465659838520) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 109955994943499)))) (node (node (node (node (lf 1204357) (lf 981886979388424203) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8634112148975479734316) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 828737104535552008) (lf 48933166964805) (lf 48933166964805)) (lf 811059)) (node (node (lf 42334217805837) (lf 15033860148) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 136354475720758) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 7969786150348663422988) (lf 44535523156041) (lf 44535523156041)) (lf 3293463)) (node (node (lf 10134659219) (lf 1053928081825529884) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1035951073288568908) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 7305739397988488773654) (lf 119311441764553) (lf 119311441764553)) (lf 3293511)) (node (node (lf 10537361549) (lf 136351656099880) (lf 10537361549) (lf 10537361549)) (node (lf 1144019320927797406) (lf 5682263782215928414216) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007367) (lf 6789194543922755797030) (lf 15504007367) (lf 15504007367)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1053967666190827620) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 8633995059783214399540) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 5682263784414951669772) (lf 13490512009) (lf 13490512009)) (lf 16712130775)) (node (node (lf 139271) (lf 125356808634426) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 1117012566838296634) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 7010456383720266088468) (lf 14698602707) (lf 14698602707)) (lf 3195173)) (node (node (lf 810733704834072708) (lf 1144013271868014620) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813353) (lf 139653010849876) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909840411) (lf 6789149501329412243482) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 6375858207) (lf 125359358771240) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7305586267904576503816) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 882796791798988838) (lf 1892581) (lf 1892581)) (lf 12214919222))) (node (node (node (lf 13221798021) (lf 17046929436) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 136354475704372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 6272568601973985820684) (lf 129207314768067) (lf 129207314768067)) (lf 17114710206)) (node (node (lf 1302667) (lf 15034122324) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 8634031099575349706824) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708356) (lf 6789149498030877360148) (lf 118761551708356) (lf 118761551708356)) (lf 3375405)) (node (node (lf 963870385950048390) (lf 1117009266290098204) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 1026943874973335642) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101264032) (lf 891800692518862880) (lf 15101264032) (lf 15101264032)) (lf 3318163)) (node (node (lf 1335331) (lf 7379517379178834346028) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 7231862342004387381256) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962059) (lf 8781478938181588418608) (lf 131407411962059) (lf 131407411962059)) (lf 15704342539))) (node (node (node (lf 900799099506311300) (lf 98967589650476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 8412616117599299239990) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 720652911562194956) (lf 112713499443340) (lf 112713499443340)) (lf 3244301)) (node (node (lf 3288473609) (lf 2080992) (lf 3288473609) (lf 3288473609)) (node (lf 12416622757) (lf 8634103157169387765832) (lf 12416622757) (lf 12416622757)) (node (lf 119311441649815) (lf 8781541973183208931348) (lf 119311441649815) (lf 119311441649815)) (lf 3391803)) (node (node (lf 8043618172539944263818) (lf 139654621003804) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1417373) (lf 1117019166726733924) (lf 1417373) (lf 1417373)) (node (lf 195719848542276) (lf 7231952429390097743908) (lf 195719848542276) (lf 195719848542276)) (lf 3457387)) (node (node (lf 55528357437477) (lf 1008922876306948140) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 6789167505832317108232) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718443) (lf 7969885253729721565240) (lf 17114718443) (lf 17114718443)) (lf 128652189450280))))))
set_option maxRecDepth 524288 in
private def p27179 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ca05cc0930171057e036815e82bb01b40ae408180d60202713c0951c4d05f604a817c82f702540bd4181812a060220ac0710829105e0388416882301c42084e4b8786392a71cc0511c7138f60298e3c9c4301bc7104e8b80da3a2a79fc08d0236061c0b645778aee00da79ec6f50dc71e343714f3b834a042c049829101653ce603681c302b53c8e03681c31e453a2e0268e8a9e6f1ccc25246a9811a1aa220cc07108311aa60b886a904c13bd62ff865e8d533bd43544f35848a09246054f338c4e1972395c7090e551a8e3cf86a29e6304640a64f2f83ce0aec790c06f1e413cb60e180f08dab1b541304e2f812e38ba344c06b00a20202069c68901a51b26026806b0d913cae0288e409cc30144730407d804e008403e4f298d860292793c43f01013c8e791815a9e4b01b40ae8f23803e3a2a043c053010d1a563c386949e43169c11b4f1f8e2e19ba335c063012219ac7844f1d830a075a3c8c7910ee53c6e39984a6845f08bc0694e99853e3a62394c7a10e513c6604b82ab01e1119604c84648d07018c06986830f3e19bc03c80070f453b0e16580f08e37034c761814e8d0f034c34186870f3e1e6c337871b00ee00242014469813211a278bc06f055a03c278ac42b09413c460db808d1e213c4e18886ca9e2304741888ede9e1f00ec052468b81a61a2c786c75f0f1217e2784c48500c60ee47844f0b80c63c2621284049e0f034c343867300f11a3634680d29e0b018c0a74f038ba61152766c6730e6d19a603186689d3b1a0c06947a39d3a08b23c8c7a30f22188a760c063048600fc03a4eab81fa091c14c86cb80c63b043af86cb0456004c0038eaa9d83018c33b869f1d9908be760822e9e0309b41664eaf8032034c75786668db71d7c36d47138f361c4a390c7090e411b0e36180d28d0b1a140694eff891238d606984a71c6a1a0a77ec06301ea028403b8efb8ce619fa12ec35704b93a460378e909df3023c12e46ff8f461bfa77bcec50d713bd63c386d89de701ac0278e8a9de31cec384868086070c0c1a84ed9812604341468ed890b7238409a885a9ddf0ab411a46d18dea1e343684e91855a3a42776c68b01a51cfe3d1873e9dd70b4c1774ee985a60d72773c2d305d93b960e483a09d2b042c74a466d821219b274fc06d03963a7a76ec2d31db91b560698eaf0da9397e0288e5e9dc707942ca82308d8f1e6c3634ee18d7219ce3cd86729dbf01940698ec302a93b761768e7d06b91bf63d286fc8cfb1e8433e46e78dce0b1a76dc5811d47188c75187649db3015c0594ed78f421b52760cec10d8d3b3e0338ece9d7b034c05186c38d061e7c33d466d81260134059466b8e42034c336868c8ccb1b0c36586650cd619bc38f8ebc9dab1a1c069466981a61a0c34386650cd219bc38d8ebd9d7a01e2769c79b0e353b46365875f0e3d3b3e0f2822c8d37019407f825101a61a0c34386650cd219bc34d8ecd80ea00140a64ecb809e01f2764c04f00fd3b1e76180d29d7f3afc0694ec58f361a6a761c69b1d831e6c3434ebf8d1239440a646eb8cd61baa75ec00908093a5604981a11d291a5e3cf86969d77019401f80fd1d7301d474bc0d31d2e19ba75bc7870d513a9e75386c29d6b06d40a64eb38f3e1b0a352c7a10d491c5e3cf87169d63034c3528eaf8f421a1235ac6b503a105fe04a817e9d5b036416646c9821201f234ec69d0f0e1b22755c14d00ea3aa634b8ea78f3e19ba752c6b70d231e843484ea38f4a1e3a10ec09704393a8633586ca8ef71e8c3bd4e9f863a056a74ec6cb01a619ac345421d856a09a210ac2150042087274dc4430105060e04a81829d3307941154183824e060a373c0d30dce3a5e3cf86829d2b01540594e9380de0ae4748c1e70469020e03580829d1f01bc15c81e7046d3a36011803504253a2e087807c873702540c14399873603ac1cc4e8981da0e72743c6050cb53a161f184de9cfb39f437e4e838a421952740c1f103e618c273fc16b031d1bc63d186f089eb18d420084f49cfb1e943774e7b895e134273cc2d1044e0c4a3c9c7930c451abe35787418f3a1d023aac7550f4a1ab23acc63b0cb51c163ac87630e091cf639e8e778f4a1d5273ac11305991d263d287489ce739bc3184e718d5e1bce3ce86f29cdf00c4019857a9cdb0ad41324e6b8566099a331c3e908f112d625784b507ae0064387879f0cc539a622e84789ccf1454732c4ad099d398e00f803307e50a160f4828504c93986035811100f9397e0358447010538ce1e18e329cbb026424c83c308d1396e08f813e9cb3167c31847078f3e1c1a72bc07108261924208407f80d6043c03f4e55801200140008487084613b4201814f1ca71c74728c7870d39393e2098e4d8b3e16a431841eb83d607b431845098c92142403884990825392e0388499082139260e181d69c8f2df43228b569c8b12142524e43821e070c0ec4e41821e38fe035807c9c7b043c035844300fd1d6e3cf875a83bb047c0a041db83ba03640ed4e3b8c76195271cc06b0222020271bc06b088a020271ac79f0e6538ce04c849908c1143e28786270a1138c6108820b006d38be15b82689c5b07bc13245db889a176a3b3c7a30ecd38ae22685429c5316e47104e27825e05f2712c4bb097a00da711c2d5070a0d6a710c1ef056608f270fc2270682094a218c4010861) (q (ReplayFast.packedGroup 6 0x4126155827f208f07a413250459aae37646f89043838a409a81cc06d207141062b28584a07f017c7b4503d88de11b4627503b8e821df27e1cfc3080540e6038850ea06f127432c503582163152819c3c70cb216bc2095031807611bc051502f884a101a816c53f089d40ae2dc823ca05306d408e816ca04f0abc1cb50258202121438d4f4d80963d32811c097056a03c2810c5e91cb9407e08c811d187d1c6e032871aa03b017c01b501b8ae640663258630a02f0a5c0f1826f04bd405607780dd046e0084040500189324002763c1af1d8e054a809c1c906e20ad41cb501186e239b2807c641068a1952806c10d016d402e2b185809db7158c76d5009897e15220a4c12102f5050e0a4801f0285401e1f184e4a00b12e426f50038a563fea800c3c308253ffe2bf83fb8ed21df21f8c3f100460fea7fec6f905d93fee25c84e09ff3187c2bf4ff78972138a7fac64d0a213fce32683329fe312dc2704fef85ae0c1a7f6c3e90b213fae73e8eea8e031d043804fe98ad6179a7f3c45d0a8d3f9615a839c9d8712e42a342c985923b0a7f1c60b0c12074c2ad41d58c1603c20e9c1d503a603c20c9c13503253f8637e86ac9fbf0b4c1af4fdd83d2099a7edc091011e3f662b285dc9faf12bc2a14ee5856a0dc47724fd580ce1c7c7698ea11daa003c1164fd38126042c0784fd1803e084a7e7c3bb086a10423c8c7910b313f3602c80b49f97119423483bd09013c7e2028f1f00f13f2634b867a9f8f15c42f34fc5808210842028fc39e3e01da7e0c04d01693efe0938f389f7b071c093817a9f77191432d42d9825a0b640bd4fb9822238de0298e369f6f071c0ad4fb583760c440a64fb38b1e0fd41fc844109c13ec625f85469f5f04840e0819702f53eb60bd817f025e151a7d5c051088e02022bbc5790aed16d60198123024a10642d785b50c613ea62bd86309ee33dc40eb4fa78c8e19627d2c3c7078a18c27d1c72108053e861be81408dab023c15083570da93a9e753822c9f3f12dc26f4f9d8c1219627cdc2af05993e661578e749c93044c7244f9783c23b04753822a9c0b10f40404dfb8916121c7028dfb0b4a3e5621b84129f2712243b14f9180da072c0784f8f8c8a19727c6c03b085611cc03b8f8b9df6028a7c4c42f00ee3e1e33c873b094d3e1630786589f0711cc2514f818346075a7bfc37903ad3df674f801f1c7d1ad634b86b49ef7072c157831d072d3de62ff85ea9e5b01b47964f7781d6075a7bac2a31da93dce29e81709ee30dfc1664f6f876a100a300c60101e13db6273815c9ed71c242fa4f69877e0fda192c32d064a18c27b3c56b0bd90d6e169835a9ecb11cc0514f638ca60d3a7b0c43708213d7e2ff857a9ebb0c241a44f5b87760fca7acc03507e93d4e3b1868d0cde1c847a94f57885e01ea7aac1eb042d3d4e03c800908053bde27581d11dee053a7a8c4f302a93d3e3b186b49e9b133409b4f4b834e02ca79dcf3b072d3d262818e4e9e8f139c2c984189e8b19cc03c4f43893a0eec2094f418cce1bba79dc2bd0cb13cde3b18f369e630ed42024f29877610dc1fb4f278e66128278ac58f07ed3c461dd83f6877f0f041df86309e1f06e43b14f0b80ea3aa475a4f058c8a1962781c04f1c7d3bf621f86889da33b440ae4ee380ae3cea768c64d06610cde0d280b2865f0cbc31483369d973b442024ebb892e17e23d1c08b1e5112d603387a2845f019c11744b3896612d2727c0711c9d19ae246866a8ccb01a43324eab835e3aea284c5090a150976047825c9d3b040478a47a58912129a3d0c0911e051e7e1528f108f3b01a4771479b81163bf23ccc1af1e611e5e0388f268f2706bc782478d835e3aaa3c5c4871e151e260458f0e80f3018c03c407580c601d203bc06300ed01ee031807a82db02340b6422b80ce08aa052c08b014902a604580a884bf023c12f416f811a05ba0b8c08d02e1101603484048143022c050445181221142201c069080510260348408880f01a4203423180ce08c2116c067045905560328154829f01940a7415180ca05420a9c06502a50536032814c889f024422744538122114a051c08b0145029e04580a684c3023c1304455812211523c3c06d1d951e0e3ce87928eeb1e743ba47698f3a1da23a7c79b0e9d1b063cd86c08d271e6c34947638f3e3a72393c79f0f051c363cf87268df31c3437c46e58e1a1b92369c70d0da51ace38686b28e8b1d8c3a2472f8ec61cba392c7630e491ac63b186b08eff1e343bf47778f1a1dda391c78d0e451dae3c6876a8ccf1e9433347798f4a1de23b8c7a50ee11c26384878a8ec31c243b047538e121d4a39dc7090e751c5638487148ebf1d7c3c4475d8f0e1d723a8c7870ea11aee3c386ba80331e8400c47118f421c4235fc7a10d7d188e3cc86228f2b1e5c311478f8f2a188a333c78f0c45006633380189d33019c74c4eb5823a019475a4f3f835a3cfa777c06f1ddd3a0e31f8e829cd7025c7354e6d812e39b2142c0970509118604c84608177024c05d40b7812602da714c06f1c5108d6037823488c7026423144678132119a11ec06f047908e60378238846f01bc11b423b80de08ea135c09704d5099604b826484cf025c1334269812e09a2716c0971c59104e038841282b701b40ad416180da05820b1c06d02c502160358084816b024c05a40b38126) (ReplayFast.packedGroup 6 0x39c06b828f05990ffe235803b01ea0ffc674806f19c6039c06b8061059a185c1368d05054e1e8a1ffc0f5007601bc67180610036009c123829907fe1e8c66c826d0b1e085a5cec06b175d1b065d882070926109403586c1174601b45ce81bd08d6039c07280d700c23cdc082810717423dc45d246c1811602445c584771759081e6769115176201c488d8cfb00e201ac5d58ce70ca601b465a81bd091204040378ce108360184014801b19f242dc76a868d0d821b1c39d820707ea11ac25242078afa163c66b803f04860784103822b05d63d7267cc41b1a0601c40368cb500d62eac67381bd020201bc670806108d64474628847719f2151c82b84b90cde34dc7608cd6a23b01c40368cb500d62eac67381bd09120404030808b1e6d33fe0cd81d699cf01bc0388ce105320a9c673861719fd42de07480710116024462890b719f1446e86891149c47096c711511786fa0d4286fc7470df20bd2676d11500e201ac86f84dd19d72e9c675842519d9437e88a90df21a233b286fd11700d6109486f8ba6a2331a843b08554a22f445403890d119d544562ab87d2a22703fc12382990ec61c6c337800500e9381e2128e06a22310bc6fe5109804a006c1bd9108a21f079425a510da0ee161a67eccfd1b213b3e14f8ece9f2f090c7cb4efb9f0203fc038806f1ace324401f82750f123bec03a4f81857e091c8724d59804a006c18081a3027d2ec65d887d31ab23e02885cbcb06ee05ea1ffc29903c209d41ff4f4b81ae006c7a543ff8f4602941ff867f0d8e08b2863c23f218d44261bf813e9f03039406b8f810ab1441e07380d70599440632991009ab32ec43e990df0a561f8a6abcd59084a355a6aecd5b084a3572868c4dd21bd340e038806b175643a40378ce1083600a400d83f50b1e335c67ec2430f652ec60388bb119f92ece2c790d097632ec42128d028fb716fc3ed4bb180d62ec25d1c06b00de2e8c15382991766185c5d251058e3a3b4c7288ed5001a053a881c62b0c4a1432880c30106a143fe1528f12a1fb365c1218dcaa1f737f478ac4211bf134de014801b1e2931f62c7828d042d31b66368d37031631f2636c18d030e31b287cc697029943de3d48762a0b70ee42274bc5836a416a5cfc30106952e3e1008ee6971b2e345d08b8b03122e7a5c6cb8d171e062c5e24b8d831a061c5c650f58406161a3d6c06b011602443d68b9708ee3062879c7a70e3543c615382991842185c60150efa1d6305a78fc017000e3c7a876c5630afd13d625684f4a1d710942158df4a1d301c48748425085633ca874c07100d62eac20e8ba8a1cf1cec25150d58c820d1486a4fc5876a3f12872c07100de01ac5f990e39ace09346d14c0f847e090c60750e185a208042b1900b0c6e3a8a86fc025003605040a2c37d02894376118869d02a9436e13f82cc8fb71f6c3e484010fa1436612382431ae5435e12387b2a1ab01bc03682d706691ef63de83430f65434e20083d31be9434600d80270432433e1bd8216a19b111c04250cb9c7e008411a50c98cea1c742128403001201da863c29909691996332822c83f318ac31781f8a18b09ac1bb8266a1870ed420f8402a183078485fc2a7045942f62508f459e8a1cda7b5c04d1ed53a6e0298e9aa177127420950b98b5a417a85bc477216b0ef423050b38236062c0b750b18c8e196a857ce81046942b629f8170a15701940de8eeca1531304853c3cb0c61429614f82309ed7042404046dd84be3dac36e4dd39ba617d2851c49b0bbe0f2c23150a18a3a155a84fc77f0bad1d5e3bf8756a13b3f2c23e509b8ef21bba591c06f046e00b407847558aca159c59141918eaa064284cc605212f190c32c5095896e424e3268630a123013c0414e858a5a3a12178c3d309aa1d0c3a3876b0df2161430f82f0a11f0f4c846c5650afd422e25f854720021442844c45d08fd1cbe397876ca10f15947ffcfff0bad42162b287650ef2175a841c1ff058a09f2840c059017541fe5f68dad084236ba83ecd9b1b62174c6dc506f8aca16047fecffd0edd3a9e75380789b5334646cf83111ba935962e98da8861b0c346b24e878c863a1a665c52520d932f663382731a751e561ea87950e8a133a65dcccb197a06246254c69a0de1bda62eccbb18d20d5c62e507b8a52137a83cc58120ef1dac37a507585a20bba839c51d1fe1374e3af8eec98bb024c04a8c5d18d1367604c809308f9332604c80950a9532ee04b8cbb1b3a06240c58cc89b3b32ec0498097188e061c63a4cb1813202546584d1784b611346e98d17062236726a7c56504b611342ee4d0785de1be43a34cb18972153262ecd4f062232c4683818d18b941c62ce86309a9f024c04a8d2d197206346314d3383fe402a65dc093012e02546328d2f031a32ea666c5650b0131e604c80971ef131a6049809518d2353c666818b18f11bfe37f86fa98d331a4699506f8e8a1342836c63f0ca931c60c6818718e132fe2ff861898d332fc0c68c689a9f061c0c48c4c995733bc6a7818b195541ae15981ef046d41a6754814ca0cf0ab482f506580b202da831c1f503ee18c2830c08f052e3bb282fc1e7046d3e561dd8f94a0bb1654203505b823a1c6a82cd00908d1415e048848f0ec5415615281bf1da9414e0868283016d41460e4837102f5413e089904d838a03c2825c49d082d))) (q (q (ReplayFast.packedGroup 6 0x1da671cea900ed199678f866499c307948524cb78c8a12fc2834cb580b6051a648c3d5208131f6089855c987719343258414986f2d2c1ea8b2a983f10bc2534bd582123f025e9c04f03b92f4613f8bcb8b1e07a410b4bc3897215225e0c631077e2eee2ba803697730edc236844e976f169485d454583de39aa1cdc12f0a8a0e6a35bd0e3048e1ada5dac10f21992ece1ce8fa7072d24b60938e9e923b24745d98923040224b25d9c1fd03fe24da48ec90f123a080c4884bb182263dc25d7c1e704792eb6312862b1d020ab411b4bab85062ea602c80b28fb7023408e81b51d5d1eae08890cc8273021404180dd00461042013c595217d006e036801b004e04e43d58427084a34a23d5c06d00d62f0c2118bc081430634050401b804e2ea4036806b02721f6c00d8bb31769006e036802700d62ea400d86530f562ee40378bb7047e1eca5d4c01b0ca6009c09c806d084a006c5d487ab1a392ea6013806d0272109403790d71a291f6e03687db084210946924b9f833202d23e8c5bf07ed009e00d8bb1004d1f3625784ce8f5b078486347ab81ce035c16687a786f60d42142c36305091b0610985908d473be436d9060840f0c248094061899218c2013c7d30272009c212842700de039c2af80611bde1ecc73a828b21f9018603790d71b95009e013813909da01c403686c080930ddc1664027827201ac81c86a31875006e09c820700da01ac00d80270f562eec08c8c1b083a121c60a8ba9037a13cc5d58c0300c2010c0248b9718fa2f72030c7cd0f5a01ac3d5841b040e01b45dd8119183604e4243841d182a2ea40de84f3173e1a6434887a700de2fb403087d11a6e2f740f080190772306423b8b9701f643c438d47d180d601b45dd81190266039406b84cb026e06140ec90730fa11f3603587ab0836081c0368bbb0232306c09c841d182a2e7c34c86910f4e039406b802900360fcc1fa84cb0b1e2f740248f1d026d1eb65cf86990d221eac03581391836107460a820700da2eec08c841b0116000c3d68b9708d61f325d5c06b00da2eec0378bed0532041c8794ba98f5601ac60f4b9f8f5601ac09c820700da2eec08c849f183d1e9e3d5806b183604e4243820700da2eec08c8bcd0f4e06bc0828b9f1d8a2ea40a74b9f80d601b45dd81af00de2fb403080250d723b540e882a5053e06140c38c13173e2ffa5d4c4f3183d1eae3d580730f651eae09c842500e201bc3d590fb1b663b045d98d848f5719bc34b8139084a081c0368d210232127c70446a389e61f4224fc1bd060713cc0a7413980e20c0c24f813921d637f209cc20700da01c424f8d1f02320c0c0378daf007a106c00d80271bfa0404351866f0d1e3b0409c8d808d47127c181820700da01c468f8119175237f40808e01037a12243d58383039a035c00d86970d4605341848bab208a0d4c5cd837906ee35240599029031632925d5c07100de36bc0308247053243da3d5c06d00e2347c0378daf00c20cbc6f882a506221eac75f47cd81ae00a400d80b507e606145d547999ff60fca09ccd370b1e086426582eb0271028613a80a0893f0c0c1038ba9175a01c45d78bb30f3200f40368bcb020201d43378697093e435c68d81191f6a378c5e883091bda06f40a6449f80e22ecc5d6803d00de01b46898da3023201b4038806f1a2604043d380610f3201d4337869717a636ec14d81bb0ec6127c24287cd1df611dc6e14bd380da01c40378d1317a20c240a681bd1b912f4607380e501ae3dfc1cb4bcb86062ea40388bad00de371486b8dea975f0c0c0388baf1763194c3f14baf975e10bc2168e16975f38642158e1c975b039c07280d71ee12eae26581369753156c3e947999f0201c487286b7848635d2181c07100d6081c60b83030f321ada5d1c18d01ee028a3ccc07100d62e8c3cc8c34974701c403685130d83143c3e8430380d601c40368bbf0d820c0a5d0c043031604da5cdc0e5004a066c1b2817a8f33194c3cc46c180d601c460b86c10ca601c40358c170f33039406b911703ad1b06103806b00e21ade5e98c33020a01ac038806d177e06bc08c806f17e6039c07280610d82074435c86b71d8a1a943cc8fb5061230941cb835306ca3cfc5e546c180e201ac0c68b9b01ca035c038806b004a006c0c28187221602ca181cc3709d630d2147c62b09c5081e147820700e201ac5d08207051e0c0c88a8653083601c40368ba30d8214e25d2cbd117aa10745e94ba3851e081c038806b0f462e8c5d28bd31ab22eaa5d2c06b174a2ea46ac8bd0974b107403583031ab22f525d1c28f040e01c40358ba1982e305420e8c1a973f41445e447db80da01ac5de87b9883a2f02181c06b21d22eba147d11500e201bc14787db1b5e3384037807122120c0c7a591070f72359c64882751b451f6e3ed842b051e44540388dfd19f633f4181c65306052e7613a80a48fb70a3c10380711bea33cc3e987a31ab2356a3d1c1cd0ab51b0629d84d90a2219345cf43ff8aa21d84350428f884a1084103911519ea4404212820700e243ea103c41b0052006c14783f5040e0ffc20d87da87ff01c40369115083600a400d828f07e6135c288864d1ec633b2147d11521a21b041038bb100da0a3c2798cb6851f1b045d88207092601bc0368b9d196e338c0de83ff18aa11dc680828f19d202440309112851f) (ReplayFast.packedGroup 6 0x155c4fb83430402144c1784475826a061450e8b71170a40e42ab8b03042a27342898525068607f47c681431c96335c20e8cd887573ecc2eb43618c76196210dc377043629a41d590f7213211d41b0884d940a2d245488b430e5f080c2b1872da0f21d521b0d0f706c21cb4101872f0dea1d544ad8a928eab0b4419e82ec8e5f1594892472d92b6281a1b0c361168911d61bb821b14d20eac1b08a4c87570ddc10d837921ee42641d5872d08ea255c4988977129225c41ea82030ac60b4419e8ffd0b0911d622590f706f21cbc2b2847507aa2584426820319221d943bc85d70be21964319863b0c8a252c4b182d1095a1e3a397c37912b625ca23ac5651252250c4ac820305a20cf431d847505d91cb61bc895b12790eae10d837707561cbc22581350eaa27741ea872d12b6288a4eed0f721322a1c5948b2d05a240a431b85631efa1be4311897d895624fa3aac95b17011cb604f872c8e5f0ddc10d83ab026a1d543974965a13e1bd23aad0f721e21d541ea89610dea1d0c26a84d30a2618842568cb705de0bcc19e820313c925863b5908c8eab159487b909908961d541018961148618ec231865907920f2c2f886310bae0b3c3be86f305e525865448b2b05a20cf431b82ed0dea1bbc3bf86670bae12b42f88f05162d1d564ad89fa8e5f112c10d909921ee0ddc1d581350eaa258404f8361026a44845bf8aa70ace18dc168872f20e9258650d8a1912ca18ec2b384748eab1d5459289610c7611d623a86f492eb2a9c2e68a7e92cb40a44f44961a0522a12397c6ef0dee199c35891268757426422583ab147e27645328a6b07aa027c2b191068757112c397896107aa259404f83aa92cb256c4ed49619482256e5218f7d08c60f2449fc3650a911cbe5338361948618ec7be846307920f2c1b0863088eb1dfc32c85f10bad0eae23a872f2119086e1bc821b12c2086c5a7821b0756171c5a8493580ae02ea1d5c21b08960ddc5278b1316a228245a3809f0406173457183d12216410210dc379075625f41bb8a6906ee0de41d5893f126a256c878897f12ea290c10183d508c632444b6803500460f241de876d043643446c58d8f0e8a259425684e9099d0eae1d589dd0b8e2e224eec377075629c42258b2f144a027c5c183d50e591cc61e490a687570ddc53483ab08960ddc4ee8135030a43f4398809f222a1cb45c283cf160640e45b84731a1e22cc459382031486118c590803500460f241de90d1028e086c58c8cd519ae33741e984e915a614bc66d46af840226121d5c9dd21fa0ddc4fe8135030a43c45138a1d07aa285c521846300460f241de81470a9243446798cf702ca0d9450584e919e20eac357472d826a11d439687310e821acc2699127832612ac0b28548a22b080c1ea9114a24b1dac2c051238b86173457e5121867a2a9a4eec37713ba29a63608a4308c51b0601a80230d81290e07780dd224127761bb844b14d2159452183d513ba027c883c475220e1cb2890c2cd20a91b061e583bd0d81447e2c885c907e5447602b80b49c8f04d45ba8a9f0ace18dc168833d20ea1bd4377877f0cce175c25685f11c8e196288dc62109a5445e3a284d4a22b3244885c72f08e944261e5857aa20f1da42bf5101a0aa118a87ec4c702f2152287dc201201543de1c690f38c8e1972878c3c30932118a874c5c716f943960eb855aa1c70af430c4fe183263f8469450df8c8a18c269bc099006e04fc69b50d980460ef4382c4e3024204fa1afc70506bd298e2b38a62a1af008c10c40e9805203a423450d18a4a141e31f8506a19339f41ad50c78e8a1db281dd03b09a142a68548468a17f0d0c86f84d09a3b159468e50bd826a217a85bc3c9006618fc28890a905be056a856c03705ce42962618630a0bb18ec7ce473d895e3f5c39e84cea0ab126c30c4fdf9fbe39f4773504f8802165a822c7830efa1772733c3d31ccd216e2ab8481079a216a81cc52f0aad40ce29b8556a057171c29b5029867a41d21f2c3e50901216e289885b09a93f063c1877c9f6f07040784ec780ca3b1a7d9c3fb0b011abe09a84d50d5e063a7c6d0df09a93e060f782b304d53dfe06d80d904d600c40bd4f7d8c7619727b8c5bf0c293d960e081d89ebb040485e4f4b89fa40ca79fc05f1f653bde0d98ef68dab06dc36a4c1f8202307a050c10301413c7e08090c89e3b043c0424efb80ce4152735c0fd03a12e8624485548b6b12742da466b820219aa5cec11b174101160228b9c9c5b092486c4e09837242b2700c49520b937d607d8f649bdf0abc8274ded81f63e3212ec2a104b9372608287a48f4312443d0479d85461e723cdc03b0f3533d60f88cf497a3017c5e84bb9890a2ee25d5c10d17552e8e0218ba29b87070c0ae4dbb857640aa6bbc1271f6d359e0888f7c9ab704443cb478981ea1e225d6c5a117590a1615a82849ab30acc7164d37877a138a332c5950cc934a6046808f1fbd302e06d80dd04ce00d42314be398162f8c1238d76981708fc1218c0a84f7080c13d4d218a52155a0bac1751785344e0f382348dc309ec68986e09a3f0b7c1984d1d8402160268dc63b1a2b14ac32a4d138ed21602682c51f09bd340e1c190b099fb0ab411d4cfb8ece1b3a67cc031003e0862343c687000600447e1433782160cda67ac317047133b60f3823899d318bc19a4ce78cde)) (q (ReplayFast.packedGroup 6 0xddc4a18a5e875f06541d5837707d212e42718175128625ac1f484b909c6250c099854902ca112c2df8a1512c2204c3be87810de61acc17a83af031d204e5ba85670bae204c5be496183fa27124abca1703fa271a409c5f11025250e2ad84d19d2a12021d5c19502ea0ddc25c90fd0a9205dc268890112ae112c0ba84b90a9205dc4a18a1508962df440985f10755255e0ca84b902ea43f42a48177005223f2268c44b14ce134452f89438aca156c0eb81130216186424085f1079a3ffa3b4c0550901134652f8029866e118c01a8029004634da19bc0dd21c9086e25c805f00b6138a0cac19509a2086c1bb83371675134626885c70ed1249e67d82528ed30ddc493819504360cdc3b49099167d1da619b844b12ae17c459c85670bae1df43b4894292af0cdc5218957167d250e59b89ff1a6626c23cac2df0c8218c2268c21b128613443ca90f7032a0ddc5498b45140e2476101884d909a33323cac19516a1188615f861889a329340cac21b1286134431090f72132086c0ca863b20ba258423483c907960ddc1bc8631059e29745b6891d0dea2dcc50989c30ed634ca0cac4d10c4243dc3ca837712ca156c2ab81cd0a260de45378aa914462e040ca897a8f2b134431090f72132086c2328f9d0c6619144b285570a2629bc5ae8b8715522e0459684ad0ac60b443ca496589a22de24b0c21b1291134610d894909a10656101833d0329256e2568b5289a3086c4a184d092530ddc53444d18c4243dc84c821b1cba112c1bb895b0c763df482e83790cb20e4423485f107920f2c31882cf216e24a426885650bae1df4379891d92c224743aa894492c304d481482ef0686266a268ca9b16d62d7c5aa86390ace12bc26849298c7619642f890991251256e52f862121ee426422583791c8e25aa4abc469077a03a404c865f071e0e440788619021a1202310c21b0c4225261bb8336928f0cfc176494386ee24da49dc3d5127325843a184ce926f1b0452184689263037407782cc9257042c059433794860cda493c21b08ca248e1bb8a42866f11a47e5855b00460cda488cc5110b713cc62c484da0ee1d5241fcd0709a9116e88b876c85e30f542bf421b86ee0bc440985f1043620fc42685c908b6216c2e38b4c90b7426487b885b1222248c2e38b4a9247112c2b386370bae1df437987750eaa07f42cb89a3080226ba488c5c7140d216e2258a8f151629e42b386350802175c3be87750b2d2136178883f043643dc84c8377109a204c2f890f72132112c42d8f7d06ca1524255891105a2249c1d58b410ace248a493ca0114061594491c63709a1244622589e307562a3242dc44b140e2d141d5c56504060eaa41fc21b05e2204c2f890f721320ddc22589d31496292451685670c6e175c3be87690eea20fc52385c91466116c8278a44907f42645248d331319086e17883790436172441f885b1222171c4bd491188b643dc2e3813515522c245ae90290a2a12b4634485b8b8e29ba41fc83f08b6204c2f8837921ee4264225885b0b8e25e44a589630ace18dc16884ad09a1216e22d90f72132112c2e390331c8d20fe22d85c72066297a22dc64508af4024179c3650cb9086e178837921ee42641bb821b05e624ec498897112ee1cbc4a442f3902617c41bc844b05e6115c2b285d70efa1da44a18933125640e4847892688af204c2f8837921ee42644b789470ace18dc16885d712e61df47be897d0f050bce84c844b126e248c49c85650bae1df43b48d331221086e178821b1026182c1bc845706ee112c22d82f310b620fa459c6f50ed6402a42dc13521ee426442d8f7d06ca15242558957040622cc81486f50dee1dac3a284d307a617348058b0490b72de45548a230aae156c19e82030a2607340ca483f826a43dc41f8aa520522e045b686f71efa156c3a283911fa6216a4abca1f13d6158c49fc6370e830b447a0902885e7204c2f890f7127e3df41b28549201212ac17944d19f82175a179c63b026a43dc26885650bae1df4379874105e640a4269820307a617344ef44d1826a42644ab90290dea1bdc3bf87450bae13442b385130aae2daa4abca95154625d42b385152076175a49fc135213224fc2b285d70efa1bcc3b4902913da250e1018ccc927f2dfc8908aa70ace259483a48138cbe1964313893e88b743dc84c845708b6204c4ec8a3114d629bc31d8f7d0cb20e3c1b29009083229442e68617132a08ec51c82c5044e10046d1493d87fa165a409c3792132112c409863b1efa19641c883650be2152425589290aae156c28981d7021612041e684cf0e861dac3bf908d14c6175a494c44b13ae296452d85650bae1df43b48d331321204e22b8a5f0ab6426404c844b13b6204c5338a6d0aca24f42f885d70efa1da4494493d8cbe37bc30c49299a66265a178c2f111c9242e16882ec85e30bc448583790b8e25fa485c21b05e2115c0c285c90c42155c2ad890b205640240bb81d69217036c0898f710c31217e32583348c4343a4178c2f106f2217a23ac1131eee0b32178c90b06ee22a423a813505e10bce17a82f30676188432a851309a2431c2c04195826a0bd47c686f7079a1ac4240809b03290bc64948203121a24f481c85570a260bc41a1887c85e30bc446b493d8406271c1a182f50dea1dac8208d3307a62ddc2e28afa9253289c50b90391316) (ReplayFast.packedGroup 6 0x387e21184a09bf7125c2fd4df588ba15326f5c2bb047537a60e581609bab12142514dcf80be2b2a6d1c1c102f536560cc81c102f600947e94d8f820e128a6c4c0631e0d35c61ba80289adb16b47ca46ed820e0b1c251873b0dd9355e10983751cd934de67a841912ee00d419082389a4b06f42758aa49a47124c8614d07890e13b48614269891a0ee420141f784d209940fb85e699f706cc7354cf1837a3d4266ec3b5083e336e26683d699b315ac2f44cd78bfe17a266ac3830cb932de07f8078994319d403b4c9f9d4208c264cc5e308c532466d78c8b89e636da634c06f00da18b431283348ccf0b4c3334c038882138a5e6c4f30f250c4e16a838506252f161478590978316e452840a1808602825dec4871e3d011607c80449777047c6e14b8985523aea5c1c0651d7d2e062428dfa96f701948824b778b2a3b2c0134b73835e2a925b8c42b008201da3c9cf1f084a39443c98015000a3f0a5b6c08d17892d7e02e8e6302812d7631d8659057a3df25acc04f01011566294855896af04d47754b5580ba0fca0eac60903a92d4e15790e28353016402e81a888ff024c04c847e96a3025404c854c969f289c52d4b498c5a18941994b478b6e18c2555c56f155525be326896e93cb279452b427984b609e24f5c4b713d5067625c854d033a138a5a2c25b14c62d0e84d85d8968311944988a6a967f0f8425d84e2967717f42f44b398c92429259bcdcd1ada09d464a4acb81322b2a598cb311b9e327c1398d7a96632cc4137827519312cc664582711ae12cbe5138b249653035407082cc964f0aac1344b25897e424a360c6c108c52c8615582b10bd12c660298082962f071c0ae4b139baa328413a8d7c960b03ac7564afb94ba3e6a571c0471be92b4e0188fd095970ef401b446788ce15b41de85909557008401a911e954f053c0068762954b04640a74615821a1852551c5d304bd2a561e4846095230cd419881cb02b913065438a5b09812a3e15c8236951b13cc5e24a8b95960e145554a8785ae424a542c35710cd29fe768832e94e30b1470f4a6f981a37a42108dea94db355c5e6495b9402256c59a417382e61522535d05508c929a63258a270c61299e01e8076948b29145ee8e2d1ac529960fe825294c707f47734a61866a297e095863094bb036c06c839c94b719348524a4d85b60b7401b4a2785c2296a073c06f01ce289a30ac6150c31140628084fb0c61185606d80dd0c2929165268a4494b70b8c01b4a51857608da527c06722252936126823f17d9292e32684c305c618c2524c62f0661291e1c288c4948b367c7168c028d0f01a43434a43923a229a520c8b5068221ea51fc9d310c528e609181250c6128c60e2839c945b0d0c43946d583ca1b52513c06d01ca0e741974a25898a118a50fca1f11c5288e28a889a943f235428a88ec943b44341764a1b9a4a2ef42128d2294330eec20a4a178aca175a509cef10949270e372827884fb270c13e4a0b888211e2504cd331386420a502c4ad12750e3e1c7860b0cb5280e7f18658940312bc2588b328eaf1d5c71549dd93ba0bb22b9c573177527fe1ee84e293fb00d410b49eb8c922f024f4c73b0d7927961a189bc8a3f147c7f849e39de212824efc70d0cf51a8e14b86a28eab080c1e8875493bb41dc82047558eaa1bd43b590f493b71dbc3698e1e92730f3449c49d981a61d742a8478184021e023c1c2d10c721e0a4e9c33d068621924e6c5650bb1270e372876e936307fc43149af856e1d624cac2270b31263624d873108d1262e01a84c893073c0c224497d8406242a4bbcfa5083125d6863858692e718ec299850692cb259446644c1898238c24b8c5f107061d624b7c4c10c6125b6348871892cb1454474494785a207f44a349618be20d8239ec44d0e79255e2578e2a9293008401a83f2926f15a480c492396c212bc59e491d868621ea382c705114d1f2600d87c8908b2cf457c851516ad20ee23282e789360d82172c2e505ce00da397c09120491c1619e88b48c9f23ac22688d88be70aac1334507868e19521d5c3e906d30ef423142f385ca15bc318419583fa0bb20bac49d082103a61de8466813b01540594029805203a40ca4029832a0eac0f6819507560ddc25c854902ee43f40ba809d01320cdc014855b108a0da40eb80db0216044c240861907d20fac283861521ee0bcc53745078b462f021d5c3ab032a12e42a4809d06ca3df45bd43ab813a2de2179cb8114462e1c3978aa8813b06541d5809d03db14ac2ab409d832a0274074c0e906f2248c49b8468813b0eac0ca84b90a92027431d82f2813b065425c8549013a05d486c892308c5027653083ab0b8606540ba896d075612e42a485c706d20d941bb90fd013a18c40f683eb123907b625c864f09bd027674290010a0e2dc42b2846b089644240f680210e0a0f3484687650ede1de43728fdb1fb2175c2f882a30c320afc5ac8afb142e2ddc41d8957080209f42f98d951b12364404e81bf1e6d2476327813f1ff51abe10186ae8a0f148428343ab8756252448e49378792008c01980351a6d247652f83ab16fa0ddc49b90f716de285448e8a9e928700cc011813e9253192c2ba86309027015408680b28de718ac31386f28f03080c4c146f3846616f219bc0ed066d0ebe02e83f487570eac49483ab032a12e41f484e3075e)))) (q (q (ReplayFast.packedGroup 6 0x31946244aa78e6e1ccc7628aa6a26f10fc0425135887e16b480a841280d701ac08880f0a2670ddc63d5131811e0a8476a512f849e090c625831f188940761df901ca25b01bc75d8075188600e40f38041006e0efc6274e35a1b244b471a8c48a25b31647dc903d020a121425087371da609a427487ab18ad38d6242810500d202447838c59036638d2893c44516313c1e14a829705320a746238c451e0e316a86cc41d189e014c86c5125847e078414c848700d2041c06e849b18b2314c0489125188206cc3b18733224e107471b8c4ea24f121c2508e3720794496048848700d24454892871f1da63a8476a822b037a06e41848c3d1f7e30fa3edd1151892041c126803f00f219e439d87da9c8331241268107053a41ac163826f188d1f6e24191268d7f043c81a8b8b222a093401f911682c7058c61e407d80fa037421f80350b5a104a102c49318b105468948c450532043c0348bb51c6e315c62783b502a23cac7208c430072078411f8c55090e041c68387db0e321c7c61f8ed70d7e3a841158309062231341029013188d054614c8245061e3154683871d0e3e39447508151002608aa894cb7718b6043c15d85a71cc301f411b4b778be22ddc61e8e6122523122730cfb9189e12547928bb518ae430c38f8ea1021e39840428e3f1886008489682ad0b8a08da896cc45054e16540f0823106223134895c2af038a2ec2894c10f1c6e313c7928495176a021462b841b218644a462a4b7798aa316c0878e3703860ff48958c490f5639847208c57188600745bb80ef17612dde0358f171e3231145bb879d188d44ae62d84951e4a043c71b8c4f076a445420191299da61cdc893c107094d44961348f2589ce216c61e81c31e49448600f807ea22f040403c5115884a108c20e8b8b18ae38f4627511384de08fc1634727820e1c9c3998495084a129a36ec2a30db9443e1408b04a2170ee41db8c51189e442621c8086a20f023c8875105861243f66239013187d43d611f90f198863154874c595092a041c8638b8b1cbe315c84f84230e6e3b4c20390e389d2316286cc41b0105431e08382a7048e42de2128664a0e30a6425a87ad03ca310c1428c469e7317d423585d108c53a9e001800f1d4d3c4e21c80809df33c4c61e4ecb9c8e311a71cd06b188d2f665ec8c411e7235de0938d67987e32be0dc8c5897b306b46bb8c3e8f3b319420d8fb9189e10fc6288caf0b2a0ed47658fb9189e044404782a700ce16543ce8495076a0c247918c411c72312c6b38c4d010a106c2028bd918a938e61848f2318823ee462783b500ce09046218e390836315420281051da63b5470dc1b318b11e16154848b0822104c273859318b206fc2fc8ba10eba1e12102c1e304de081477c8cbb9fd63ba22d1c5a320e130e621b8bb6986330e461884251c3530e620e84211871319e6338cbaa14f13f427c8630948f291c45b504f81b238fa7c1c5050c6134067c18d0108e231527c1c47308da314a7a2c1011e8a413a61bc4871f052f0624e8bc10b7200d420c4b7f986e2dfa852c1af09da054a84fc4870846129a1fcc05f07f1426e0bd8548a1270edc849414780aa051a849c46d209e174c83cc7350e52114283ac3090f39415602e8146a09f11b46ea4f8990c621b409a884a9d5f04047c44cb98e362dec639c015080531b6096817a98cb0444042482184b602640498097012a027c64b8c65089a05ac410447f87d211fa5cac52909c1298e53181699e7a09e20b3c16702d23aba5c9c18b18e52e466368cb884e72e4c1398b9104de2e52139c27104e62f6a81dc0e101be0e5a5fdc099012e17b25f4cbe90ba62fea81cc18903a134d626e83f697b31c8469a4b9397262f6413a8bfca057400423e5025806a00cc1744783896211343c1877d0bad0a3e1f4828f1fd93d9e04b80991ecd40662b782091fd93ffe087868894b3148c2ab49d7823206f40a74991932229640ff89d68d5f1abc50881fd137d3ff630f82ec9d471c5c3a5457f9d4615fa7edcad9026a2542387c7170e1d3f660808b7099bb00a42a34a65914e080c480499580963372368c637132916663688a64832b0b4431b8227067e06542cc87710ddd3f462de8fd1064618c27e8c2b9215d3f0e1ca815c9f830cc419a81cb14c242540ae4fb397ca109c6c84f5980423d6205dc05501752d3e5a780369ee312fc54a4e5b87f214a41fa44df896e3fc426f805d1cb534c6839851d00ba137a59dc5711675319e7b88c67031634c27cdc121024a1522682c4b71a093e362fe8fc69ee306346334c63831a061c6314a498c4e2922332c4950cc934d60d881050d1931ee15b826a862718dc113831298d731ac0c5818718f531ae635818d1a6932e665c8c5098ef31dc6224cc780460202661ccc10312333a65cccd10312330a63bccb90312331a5bbcc4f188a314424a81e1076a107c5bb4c6798ee061c63348318ba620c275dc03f1d753d4601f8076823b04740a74f41a0c6099278fc1c906e23eb2783c1ef1e413b461e083f49d7f16843184ebb849a01d2756c03b00ed3a1600f8e8486bb0b541ae4e95811e02346324caf891612546574e8580660fd2735c03500660ba41df4d0b9a1a0c2c68547158e2a1a024b4c10503a1246e4a2891b044e25a2723c1ef056608d258bc127162d38b624c83c3083138ae00880170969) (q (ReplayFast.packedGroup 6 0x164c0728c5100fa2e2c21f80e518a203b406c8cc7082501f65c48073188a0a941148225189a398403e4b898b26039462880ed17123dce7ca8c4e971331540398c4500ce06ac0208b71171219bc11386970ec602340068c3f029a071c61e40e598aa01cc62280670356039461e81cb038e070c6268c3f18b23104152808d020a3dcc5c584251dfd3dce7b98ef8a14b10747b74f7398aa039461e81c7187e02340d58073188a019c0e18c41020a072c62682a518b2106c77f40e590b603923cfcc4d187e407c152831122dd0e2e3cf8b8a81cb31541c58c41090e04143c98b8b01ca315c3cfc0d921990e2e62a848700e631140a881c1038a2e2c61f8c59189a0404279879e81cb31542438073188a13b40728c4102a207040e28b8b187e3134080879e81cb315408280e50d421cec84f40e580e6311485280e507153aae2498eab18a13be606c80849d57125c2478c5b18a60f0c5db4e619d5201ea5c4c073188a019c0d58eb9011a30fc0e381c9171134de831826a97133be4626438b86223132081c26b08d20d4c7b940ff820603fc181cc4102a22e2a072c1ab0396072461e901f0606316203ec1cb0392459c61e407380fa072c0e18c4d188201cc5c5838b1cc101ce072807d0386310407e806318b2072c6268073035601d43398b891c8e311c898848918a92e2603e81c31882072c542cc4d07170c7c0abc3a51895039603e80eb01ca037c01f80411886313c0f38237046a192c1938157203901f61c58e6106122a1462d8c3d01b203ac03e8c51221e164c11b8021006a34dc040407d81d601f4488c5ad046d0e2e61e838b12212a168bb80d9004238fc542838b18792a160f381ef188e07c40398c410382071461f8373189a0d5c30b8981988e310c624829304de2602488cc41038a313462c81c1187e03ac4888237046a45dc2c9830918b63ad434f875f1711244662081c5189a070461f807303e207bc5428c4687172e2c03980fd0716316c8bb81e7188600fc03a866f0d2e24448ba8c4c922306ac0e48911203e053a1c5cb8b01fa01cc0d591511d56432c0018005007e2e0c621829d054645a4624838b188d432e0398eab01fa06ac8658075001a41a2865c06300e606ac07e8eab1e163ae461f82a903923132730c0d901d6432a039c0d901d601cc86580731cc2455c61e4e61a2da398403951738d421c84203516d81d608d401080d91c7e01ca730ce610b26169c2d68c5b18a2443e06c8e37189e0c240a88c4118aa12541da8105083a45b42028c4d0e3a0724728901f19e23162730c0d901d6398269bc1511882111c71b913518ae313c6288c55214a394c6834073835603ac5c5807320be41ac11d8c4322e6311c184912f049e316c04782a3187a312c18d8d3718aa31048a081010382407c5c140739716018c0d585930b4e16b462d8c51092a01cc61e81cb038e070c6268c3f18820aa404680fd0d1501ce2d38c5b0b5a314424a8b8b221e01cc62c510f97160364075823503ce310c126824f1892312c16685c306f60d22039cc5109e6316c2c981ab0612054c350872122e210240398011002a2e0c14e82a31892443c623517781d63c82542c373150945d61d38f2aa2e7310c1268f2a878b0f14271517189e6101a755c3091c8e311c151808f01d608d40f38c43004208ec06c8e3f17163aac24a85ad18a134de5c580fd189a06ac07580631a6e0c246898e470476310c62385ad0b4e314462d8495226219cc7a88ec7884a315269bcb8b01fa31340769169188609341278c491896185c62d82a922da31442d6906b1a6e311c273808f18b2125c763516d83560aa424a885b22d945be0468b82a2db2dec763808f22d7004462384090b2641aa8b4cb8b01fa31340758d132172417c628864b0b4e316c154849518b2198427987e91d8d459e75a8c3ea2cb391c0478c46a2c70c2411a438b9d220e2c824516190b630f28afce3f171524462d384e7006a24448aec49d0831456e1518c5b052e31242d39142a2b31cec3505157863e312c0a88c4106520e946265129855a419c11d912f1885438e0898f2ca18712141db84509e4b05446208105088e111462b8c4f213e3c8e24387371da6438c8614f0d804208da5bbcfb9189e0ed4184820502a231040d7841d080a1c74728885b02a505468ab8c5116ee316c7958bb518ae08140878e37189e44a46228b7718b63c1c79290c302a21c7c61e8ea11e460c247865157887e3c728aacfa508253c3678681e1045608fc795c61718913c367958c428567164c1598c47055a312415d8c5b00ca0a54786478598b603bc20687849e1b3c3483051538376019418890dd1daa3b7c363801304614376006800f21b91e162078784a2a3125c62c514f81022e2a8a6c1af0362452e61e91498652313252fc12914bd451e0f1829f048608b28a2d14118a9450e62a914102222e2c62a81131882450c62280db228e31448a28236a28f044c620811117163154079885b0f25451607981111716044c6208035035e037420984190836139c7a88c590cde1d6c2aa5143811e0a7c1218eab2283122462c513f82b630f289ec4e709e6058a7dfc1bd037206cc61e8c3f1f7e310289dc2b9006204b489d863114b6192411e513b80620ae42d882369c431a5c71083090652054c61e4e218b4e388289cc5d104d531960288c43047e) (ReplayFast.packedGroup 6 0xe946228067011a030c8a280d28cc316ec33046d98ba24314623466198b6049c61f81b7074a3114033808d018619848a880d30eba1b642738127187e06dc62c8ba118a91b660938c3f011a030c0db83a5188a019c8a8868d0e563bb43af8ea10066316436c859518a238b420a8c53086e315429f8bb9189d1b661d28c45018600c40398dfb0ba243146238ce106120582330c0730cc2192432581608cc3164c62d8127187e06dc1c183a5188a019c09581290186007c01886310ae215a48628c4706e607941ab86d904ba09b48a89107042e310c0ff866115891b6604680c3022e1b6476b8eb70d0a05c424a84910a7a314472e8c52874b01cc7908329063e313462583a3074a31245d88c408b770c0c62a45b38b6616ec31846ab88aa1a9e1a99138854301cc0b086491d7d030e06186ab18b5030e3538295006208d41518c47053a31241548c4d0542314435380d1019a030c14a811700620c241948c3d046e164c52d8b8b16ee315252dcfc5029a313c7288bd10cea315462184251ea10a865e686a70542314c6dd8c5b0552296c6264dbb806600c46dd85b90bbe0b8c83c4a5b852a1a9c018823518aa0a846298499179a0a8c62385e50d4e034406680c3022e00cc18482e306520cac52d8631187a1044263814d083638cc350846b21cd0a865e686a7052a00c4225907505c60a84626832921963f1c11b50cb806616e48ae84c3227604c2150c2e3179a1a9c01982a90542316c62385b90bc241e652d915ca0eb1a9c14a8f21806208d25e6c6a70d56316c1518c471f020aa48654b47884a43645c546ab8d4e0a540188f208b6316c45a3454586ee15141b946a7852a0094015803100e6311414c829f1892311c83c86a70592099a353cc59188a0a7c62382a718b6178c62985d1054a31345e68371187e0d4c14c8c4900e600ac14a907900d62e2c0128def188203440668117006614fc70486a70d5619cc395876108aa154400483b909ce31440ba841b080d2f366228299189201cc015829520f201ac5c582a5189a00946f78c4118aa0a7c62382a718b603440618033006209ac2f083971fca0b8c52d90750c1a3164095915d187a2f346285079988a0a94626829500e641e41ce829f188e0a94865c363189941e61538c5b0936314c62c829f188e0a9462680d1019a0a5408b80310c1e09ac1a98371187e14fc70486ab0ec2154a83ac6570bc218c2810c6590c4a179a80fc361069d3ed624d85df20b13cae0df8bd9063a313277fd001171610dc6278e97808234062448eae954701cc0ae46f380c612241818d0088171bcc62c81f103e6429c62b8c5b03de311c151808f09160c0c01a80210816104c6b6841b087e313c5c580631546408425f8e810a0a30f40de8d019d2e2dc2551c48b18a6340455185d3076e41e2205cc5b188e037424c840b18a617bc2e9914f161710bc7828b0a8de700d420c8e2d22ba10542418c5318b61bcc62281ef188e174c21f84371716313c81e83b720f23a72379c4830de524a60d98efe8de7106c21f84371716313c81e83b700823a747ae873504861ca4621845103d2174c62342e185c21bcc4944f23837619cc03283032262311c337800d0ec60a9471ccc450b4e41aa5e0c1bb00ca0c0c77c8efb0cde19cc38b869702a60534273800d002a3aac62d8bc118a2121c3c591310b2638e277dc30316e2313c1df8077083610942178c5118ae2eb42d690a708293be60dd80650606000c0048005007e053462186a11d8a419c39085930f1631442dc8c5b1d57122c1548ed48617023c181824906163a643638efb18b1375662681bb187a06dc61f81b11882066c7244ce3892a16542024cb7848e32da5bdc24f18852db6628841b088e315c7918dc895470c0c6298d011ba91e7e273853d0aa119a61818067088e3a6c627841d18b21fdc77f440781fa01da1c5c38b037e06cc6268c41055e01cc5d8438b884a0c0c24a80690546023c06987630d1a394433787210716101c2ca8c4520ce33f46218309007e01e48948c3d09e631cc6784407811e0a8c24a838b00d20c0c7768ea10d1a1c8421280730cd245c42038c3d09ce44a4622907502c10e2e03483030d1a1c8421280730b2619a48b88407187a139c0ae81610062007c171812b225e24dc621828b042d03961518aa280fb2dec201407380e62e2c03e841b1df101ce03e841b18aa0c0c0728c5100e63114076842f0856315c6278f951f9e164c2d284e709fe316462d8c3d1d560a9c8a98b6d189a072461f407d98aa450403e40c996e2313a03ecc5503561e7c620807d189a072c0e48c3d203e31640648c5709d6053c350873b1b910326671838a80fb3154181807d19c62e2c0648073188a019c0d582a51dfe3162064cc55060603946288073188a03b4048808d0192314c61f83c3038e072461e8c4d18b2454c27384eb082210f462b4ce398aa0c0c0398c451e560234001800d187e071c0e48c3d189a338c7da4f2b80e631148658c5b221e0a64795510fa196316c62a830300fa01cc62281ab0d06091c79550cb98aa0c0c03e80e518a201cc6228067035603b41538ed50d0619cc1218b7100ee310c6278039000a0eec21b858f08223ca42738ff10e36398627f8c3c8f3f31541818073188a06ac0e181c1038a1e7c61e4cc798922e2630b8c5a86070404082830280fb))) (q (q (ReplayFast.packedGroup 6 0x31040d7814d1706394404680030cea30fc03b812d025e0e92069d15118b616e411b4067855a00c48b140499d8a1b1c0aa8f4719c1009e06181170066049c094812b187e02340248d77004e316c15882bd056e0aec6248c4d188e311407f835700ce040c0698c5118b22b146298e09091e3ac2069c049004e316c15d8c45056e311c06182b11892019c0938c3f057a31341ab80ff1aee023408b825d02e23adc10280d284bb01240138c5b057631141588c490186019c07f8d77024e30fc046825d040a1a1212ec53d0092009c62d82b1057a04a409382b706e630fc6268c4706ae007c06d8c4905763114150898103ca030c71f8b8b01de00cc0188ed70e220974130826d0ba2085c234857d0b1e314c62783b9089a108402083d88543091c8af4103804e316c09581290b45009e024802718920ab462280671aee049c61f808d0186040c8a885bb0d09040e0938c3f0092009c62482af189a0aac6238357055a31140f28d7701de030c08b80331dae1a9413081710ba2174c29e846918a5009e0248027188a0ae462681030746312a081c129025600c418f82a10471009e02480db003e009c12390f517161e5c628402781fe35dc02480ef024e30fc046803318b2125c0138b8b0206314422a8593087e104a22ac10318a203fc06d87ad1dfa310a081c0ff0b2a1eb487840279aee019c0938c3f011a030c76a8ed31dda3a84039810318a21654013822f002e0c2420484e702c1040e6bb8127187e0234061804901de04ac094803302060e9620d8e4e82071a0c6c4859300823dca024c127187e32bc015802500e601240788103188240d422a8c5b21c63124245854f01e6141462683a5188a049c61f808d0cca41c2081c45518b645440938c3f035a19943538c5308aa316c2a7802b004a01cc02480f101e60e946228067011a030c08b80330062034c7768eb70ebe441c2fd8c470ba2040a332c66518a201240938c3f011a030c019859308263e5421f8c59189e31543798b8a8d53106c62c8dc918a919963538c5308aa316c2a7802b004a01cc02480f101e60e946228067024e30fc046812b018600cc2ca84950cca31040d68eed0ebe1b545d046a788aa316c2a7802b004a01cc02480f101e60e946228067024e30fc04680c3022e00c424886a918a216543328c41035a034c77691071d6e1d7c62c8c471c121a9c2fd466581e6054481a91150cca2e2a354c6a9009204ac09480330d5610643218e588d57115462d849100560094039804901e203cc1d28c4500ce049c61f808d0186139c62c81b90a7e2762354c45518b61244015802500e6012407880f30a0a31341d28c4500ce049c61f808d0186045c3548159074231641a981b91d623822354c6ab18a2115462d84910a9e00ac0128073009203c40798505189a0e946228127187e030c08b80330832164c35446ab88aa316c1d28c450b2a153c015802500e6012407880f30a0a31341d28c45024e30fc0618117091a1aa662c8067011a06e411780d306123adc1d083531c11153e01580250092141462683a5188a049c61f808d025604a406180330a9e31447278437087e313c62a8b8b048e31246f78c41035a1bcc62c454f80560094039804901e203cc2828c4d074a31140338127187e023406181170066115462d859521ea1254624806b1bde2e2c6208c55049206b462580d31dda19ac7bd8eb70ebe314c1a981710a7a17ec2e8846888ab00cc093812902560124015802500e603c41d28c450b462ddc0798505189a019c61f808d0186153c3188c590372034c3ae845518a617862ef8ba08a9f195c196839e88ab06e429f85528093141462683a5188a019c0938c3f0186037424185bb0bc211542a78c510092316c24d8c5518b2314c0dc8b4720ae3c6a024cc4721ea31243ce8b8b0492312c0248f7a8a9f11541d28c450b76178462381e5090603742828c4d00ce049c61f808d0186045c24c849d18b2314c62d81b90a7e174c34686a90e560d4c3d0910b171609241238c4b1ef6312222ac3a5188a16ec2f08c47024e30fc09586ab18a2126424e8c590a9e314c62d81b90a7e174c22a89ba8d570e9462285bb0bc2311c2418067024e30fc04680c30d56316c24d8c5918a606e429f80d30eba154a355c483024e30fc0618c590b2a06e488345e1824e30fc65785e08cc30c745ec45e18906141462683a5188a019c0938c3f011a030c0698eed0d1a3adc3af872b0bc2316c330849918a2165435586d58ba217d2355c03106c609aa330c127187e02340618483074a311403380d31d6e1a3439585e1022e00c4629845504d60d4c7048c5888ab314c241808d0186019c346872b0ba23fa422a853f18b111562418033003e115422983b9076e11ac6288c4f086e0fd22f0c483022e00c424e849b18a23164629853f1c120ee43554505874a31140338127187e02340618117006206dc33085bb14b63adc2828483093a126c3468c5118b2314c395853f1c120ee41ab86d908a91416330812b0252168c33085bb024e30fc04680c3036e0e946228067006604a40958b770d1a1cac52d8eb7022e00c462c86d518a614fc7048357188e43142f085d10c6211541dc8c510a0a457236acc3f0daa2e862a484688dab019c2e885e30daa311a5bbcc590926123c6288c53158b45747da8f8294b716ec0938c3f036e) (ReplayFast.packedGroup 6 0xd8c1e38c450816023c048808d188e314c61f8e4b2002139c2c990dd22a6313418480488817316462a830309160a8461e8065063231247838151188206bc3468761087e3cdc235840b18a6392c3cf8e328817315458c903c878f10fc62a85ad226a405467a840b078e105c4b7823886c70c64624815106c6310218cc111010a3ee46278c5502a2310421f8b6d18b10a8662a81511882386c18c82a118b10c660a88c4118a638d418c8c5085430a846248fb9189e05442028419087e13fc6ad83c318ae157489a8429134a31946224419854231247dc8c4f022205446208b6d010910160128aa286330a846248111226d0a860a88c41004a01cc1508c5106320d8e1d68c4a863310fc042813902b6020c06e85030632008c72742a18542449c62742a1890e01a47838303004a01cc20e83b506c6111c72f815d1886139c20182a11da6312c76a824b0fed0d8e150836318950a860a88c41004a3a7c1504363883a3c941b1407d835e13b403e436382a20d8c1258c4300a3014404143638abe26921aac487083a3cc2163c44702a2310471a8c53090e1eac0428e9b010609bc62480db01ba313c01080230e3e3b4c14e841d046e1d7c39b8d8f0b263ce212ecc51053a054462084870606097462290e90b2a310c86086cd0d8e1c2437485f5058e0e9c88985d104da31346238363043909be24380851d36020c06d8c4f004210741da82370b26101212ec15118820e9c1d68c4d18960c6c7b1406b98a20374622806b188609bc62d90c717163c94042406b853201a4181848301ba009403990e918b6126c6298c5901220ee45a3806b1dda1d8c76a8ea10cde3b4c201913d09d20c2462b825d1f562e2a035c02500e606cc0de8c41187a05440358b8b04d21c7c3908ea10cf2040c12e426f85320afc24d8c5318b22d1c0488303090644945c5803f0fb636240d98c40843f316c24d8c5318b22d1c1dc809103be01a41818483004a01cc10f81e703de310c623829704de10647768ed50d461b6c7699017080610142ea913d09e213bc2798791187a0d548a444199f7e06f40df914a873f0e7c24e8409881624421cfc2b300e62c8a1b9c24f1886169c83342b399fa419c621803f0226310462a806301e645341028c4b049e01d4339906b2282311c898914322950816184831f06360c8418b8c3d1782313203cc03f01e6101c03c8c41049a044c624412f848e03fc339807a82070c240ad40d381fe129a064c56b0b2103161dd8c3881870aec2d38b2280d700940398f6c80cf0ab40338c51046e164c2d38c5b22a216ec7e24067855a2442013c1b320ad00960128c51040a3164018806b188a019c15c9163004d012684b8ee4804f01ac62280670572009c61e81bd004a31442798049187e04bc09680c3022e00c467886a10e4216ec76f808f012200446238c5308120dc42c98f81047a1794195863080cf31340128c51022e009c61e806719e21a843908ec500d631140de84f300ca030c2dd8edf226245aa033c06b188a019c62480ff0612009c61e81bd006208e4159823480d7009c61e80c5062201ac62640c5804a31440628c5b0b2a009c61e81bd09e6030c08b85bb21ba3b7a035c06b1892009462880c518b616540648027187a01cc184830f1896407c1cf40c9804a31440138c3d022e0aac1578c47189a0c440818cf0818b01ac62482b1018a012461f80330062023c0488c470192314a062c5bb018901ae0138c3d037a009462884f30186045c07f80d317160544620806b18b61c6c018808f0122311c6298373074b178c63d406b81fe009c61e81bd004a314427980c30b2a43d40354373809230fc1b882a1874e3132069c0ff004e30f40de802518a213cc0248c3f018600cc018824700d6165462d80c5011e02446238c53056e032624d85e304d605e423440c5804e30f406181bd004a314427981170e3501ae7ea8e2b081101260138c3d011a009462880c30b7631542438a8d18b100960138c3d02aa009c61e8049019231141888c4d018a2e2c8a2806b0b260c2403280c30066007c012802b00e6034c62a839f072e0c0c32182e50b3e16943188c5b025e30fc046868a81a70abc15a8c49188e03fc1239106819316b403540c5887e007c041406b98aa3164181803300d6104c0138c3d037a1224062843f17150316019806b0826106c20c84e7004e30f40618117029e1c6c7288003194101ae0138c3d0186045c241849918b2314c62a81bd01220c0c38d8c550606009c61e8065090631640de80c30932314c04887630cde00cc27384eb082a315c21a843d189e2dc45c54049809231640138c3d090606f462a8303022e030c24c8c5301222e0a024cc5518b20c0c01980490826164c20884c309ce009c61e80c3022e06f42448edf011a437461f8c45025a16ca024c06b1ca219d41508b8b018a31140248c4918aa03fc5b88d6d189d01260188049055a034a062c2a1171601ac72886750d3e3a8420d80c304c2032462480c500910a8603586a10e7605443548c40819310dc0648c5484bb097403c4261848e32dc12ec007045501ae0138c3d00d605560de8c5880d7009c61e8117029901260138c3d00ca030c08b803300d60ab415782ab188a313462381bb011e01242dd8ed482071a74670406b804e30f4061811700660094015807301e201ac07981131716)) (q (ReplayFast.packedGroup 6 0x2e2c0318c55084a3d4c001825c80e33124039802502b60c7c625832907463132035c02500e601c462c81bd187a01ac0ae407d87761042035c071019e31548a2806b18a2030c622807d00222e2c27f8c57085e04bc39b80d280e331548a2806b18a201c403e80c3188a0a640088b8b048e03fc0128073043e311c0a88c4f008210ac0b18d890cde02440078eb318a608ac24c830920460a820a8c21f188e025c62a914500d63144038807d0186311414c80111716091c07f806300e60eec0a88ed50122314c24c902301e2313415b81e10b261e14753841b1c9507860358c510122314c24c8f9482a3087c623809718aa01ac628807100e607840a88413204603c42088c4d056e1e120a8c1e1228a01ac6288011171601f40618c45048e03fc24c8c53012209bc20a859302a241c4626426f89ce01f40618c45053203fc0088b8b00c645140358c510932314c048868d0ec208be2aa8c58843f31548a2806b18a201f40618c45053200445c5824701fe018c047910720c23b542c9875f0ce6058c62783bb03c2400485d8c5318b6174c2fb41e180222e2c03e80c3188a106c0974163808210ac88b4151a28a01f40618c45053200445c5824701fe0094039822f061209ba072c5a52095033e0aa8c3c80d731541fe807d0186311414c80111716091c07f8073218e01ac212848718b6033c6238097056e03c40368c3d02a21ea407241518376058c62640cf818631140088b8b00fa091c8638c5b07fa01ac0678c4d057a05440b18c3d1f2202546b34163857a01cc0da81af187e310404a8b9b01e105460618c45011e121c0088b8b084a01f414c824701fe039603187630cde01ea067c0c3188a0794047848700222e2c212807d0532091c07f8063004a01cc0678ed51ea61b1c27381630455033e24380111716109403e80c3188a0a64123802500e606ec61e80cf04561b34759866f196e00240ae84e71f45033e0dd8c3d06122f62061c07d01860aec31040c398aa01f40088b8b0186314424380cf0b26169c62d829d0e4e17e2067c0c318a201f415f8011171601cc82f8c43007e093412e86770dd6390411b821f1645030e2d684090b5a01cc24e8b2280fb00445c58c490186315403e8c45055a16b41cf407d98aa3124061807100e6039403e848b090a316c62982b1013203c203ecc491712312403e8151188e0a7c62a830300222e2c03180cf011e3b543638ce1061203940618071004a01cc0f08c53013203c415782a1989a09be188913e83c3312403e8151188e0a7c62a830300222e2c03181e1019f03940a88c4703ca3124061807100fa01cc0678dd5055e03c430b82cd0132316c1368c530ba61b72072c151188e0a7c0088b8b01ca09246258c5506063124061807d00c6120c24c849d18b2314c62d81e11e5606f461e41e18ba6023c6e9415180222e2c072824318860aac62440e598aa0c0c62480c300e201f403980e51896054478c826f0906126424e8c4318b2314c62d81e1012243041538ea1058e12d20a8c0e5189631541818c49018601c403e80111716018c0398c47011e0a7c76786c71d42054415080f109063bb462c82c79e5642ac61e42a1988e02643fe82a118a50546623808f060600445c5806305620abc62d8c4d1baa3aaa072cc551892030c038807d00222e2c0398151188609bc6238ecf0d8a3b5c07282c718a6026407882b1055e316c626848b06150b1e0a88c4304de311c624807d1d9e1b1476b80e518aa030c0388011171601cc22584850616313415780f10ffa0a862cf85a50bde316c2e987fe81cb079462480c301de126424e8c5318b63c04072426f98aa3124061807100222e2c0398f1917a212646278c53008210ac7a2415198aa3124061807100fa00445c5807302a219bc75991472182311c62d849d1e3105460088b8b06063b02061c26f18a201f40088b8b00e631541818425090e05446298f091da61cdc0618c47012e3c5c62286170946316c81e82a705422f441218c428187095c0a88c5318a200445c58c55084a09bc03982c7188a2eb41568b2301863c5c2f785c51062316a163c07d00222e2c78487191dae079414f866b0c2e316c6ea80e5055e3c020b1c3090622058a0a8c26f00e6026478b8c4518a200445c5861718b6315415382a10486310c0a882ab8556436a150c01117160c0c85b426f98a224c40088b8b0c2e316c62a828102a30544623425d884a445a03ecc5500fa0aac14082cc80fb0c0c30b8c5b00fa31142ca8c510b2609748008c530922024415380111716311c0f285d304de313c1dd8f95082a24c462c826d0bd6039458586db18ae42ac730426f892210ac849425d98aa316421b8c4f0876315c0088e97171501f662a859320d6311c30b8c5b00fa31440088b8b02a30e2c62c407d855a00445c5839f18a9012674082368023012462d801118a210fc5db8023010500460248c5b063231247838c550606054462082a1187a06bc03284870022315c2238b191cbe313c621841d00fa3b54769826f188a08fc334407d811e1fdc623823f1c71004624381af084613b403e80111971012618c8c491e0e3154181815118820a8461e81af00ca122c0248c5104ba315c84f84ed154d09766288c55058e311487a825c80fb108c03e404998aa122c2f8831918923c1c181815118820a8461e81af087e) (ReplayFast.packedGroup 6 0x445c581131892019c628842501e601ea033c0050536313414b8c47053a316c14c8c45019a01ac07980dd01aa00445c580250b7238a4191832b12ee139c8968e210cdd003e08a806a800b4514002400780d6036c0f382370c96035c06a80111716009418d8323189640741288c4f00ce3122002c06b01ae03540088b8b004a003c0038c45000a01cc18d83230656312c128824f1892310c0f3807981a6019c627407380e230f403580f301b600445c5823b1d26310c1268c49022616b462a8c4118a245843c9400580e6003c0038c4500f201c461e806b01e600445c580631d72001401f8b8318860c240614079804a023c0468c47187e07bc009d05106fe4042003c013001e01c461e807902aa001a039c071019d001e0398c49002601c461e806b01e603740088b8b00c61d8c76a8eb9149e19bc363800709ce01ec116841b0802164c20b8c5080f301c461e806b01e600445c5808f011a031c6238c3f040e1b2a039c013001e01c461e806b01e600445c58113188206bc365830900e6023c04690fc80e701c461e806b022631040d78c5501e603740088b8b00c61d8c75c866f000a010403d8f570e36313c2128c5709ce3f3c6284013801e01c461e806b01e603740088b8b00c6091c12182491892310c625811318aa31040d780730ec63b543378ed316e2004c6278009000a2e0c38d822709ce1e2c62883bb1ec101ce0388c3d00d6044c62081af011e02348828072802701ac07980dd01ae03540088b8b004a2dc403b8c4f085e10942c7805f18ae314479486531f2a3f3c1dd834f144e27aa007c071187a01ac07980dd00222e2c0318c4d0376003c6248c5500f231141888f970026310a03cc00f189201e462680ff80222e2c7488c43007e01ac1598071187a31540dd80f300c63bbc72381f1188e16ac89886731df5003e03c80111716003c12682470206310c0f38c44801f01ac0798011171601c461e8c4d0376003c87f8c44801f01e40088b8b001e00fc62180c383ce01ac06d8234801f01c461e8c4d037600445c5806300d603cc75c8079189a01c461e806b01b6023c001800f188e030c62181e9020603fc3378eb3025e344c622412f862208aa081c06b01b600445c58247046a311207fc06b01e6004403a8b8a818701e40388c3d189a00445c5824d0186311418887f28187459403ccc4d00f2311406180ff189e3154012808f188e07bc0488c5300d6035c6e78c43001a0c240388c3d037603cc0088b8b020631240a68ea91d75040e0088b8b040a312c12787b481ff030c0068003061201c461e81bb00d603cc0088b8b18aa10ac8348076818701c461e81bb00d603cc06d80111716018c3b18ed50cde3b4c62a80c301fe31246278163049a310c85c905f18a2164c1aa40ff80e230f40dd80111716018c03580f30ec619bc18480dd01ae035401280c31892045434d8c4b062e0c840698c430d7e35b462840d383ce4072061c06b00222e2c0898c41040a055a03cc30900e230f462681bb00d603cc06e80111716018c87f8f97048e310c6248c55002701cc3b18ed5170619bc363800500262dc403b8231189e10942c98f9518a101ce0358c5500e230f407980111716023c0068c47029a2f447288c4f0cea2dc2038c0d3188a01e48a2807300d601c40898c4101e600445c5806301fe0924625831d189a06c41528763011e311c0698c4500222e2c07f8243188601ac0388c5501e62f446278b710c2e19e462d873b22a2030c60f8c5681ff034c6228079061201cc383806b00e2044c62080ff06a6040c62681b1054a0e22081c405063a312c1ba8a43199621ca07fc0d3188a01cc759807906123a64623875b00d601c420284e701e600445c5904918863e5c8a280cd045d034e03c806b00e2044c0698c4080f301c4202806b00222e2c07f8c450566192403c40ff80d601c40898c41080a03fc6288c590366315424484ff18ae00445c5842f18fa01cc07980630206054420689a514fa20b4097415193822a743ee812f84461d8a081c06b00e2044c6208c55080a03fc62884ff18ae31f462c807301e600445c580630b263bfc6298027044a08a44cd40ff80e61c5c0388c55080a139c0088b8b084a38045c4407980e61c5c035807118aa101427380db00222e2c1598593215e140c6289145205d01ce0358071080a00445c58073188a0acc324807918ae13ec7408eef00d601c40898c4100e63114069c329150901e6202806b00222e2c0388073188a0acc324866f18aa03cc06b80d5004a10bc03c8b711886313c74881e7064e4072039c74b0e6619bc03580710226310462a840509ce03cc0088b8b00e6090c1248c431896030c62b842f080e2dc428b8039189e132c5e8858f188e3ca414f8c51090e1a1c3308dd4818701ac0388113188231542028011171613fc6288c59084a3722039c06b18aa1014079801117163d5c62b84ff18a2109403d4071880a01cc62884ff18ae00445c58071085e3152038cc5900222e2c6248071188a01ac079812f0e6e1e9462a4073880a139c061866f0e2e034c6248071188a0a640088b8b048e3acc012807318aa121c2018017020608aa069c0111d8e2e2a061c02500e6056c6248071188a1014273830918b20a640088b8b048e01ac24980c30366310481a911504ba09840048fa30d99030e03580f30022))))) (q (q (q (ReplayFast.packedGroup 6 0x20343fa83430f911e4629787d280371ef400d478d8b9a1efc3d983410f911e2e1228bda8f0b09345fc472b8936196215bc5e70bda0adc7a04727856a1032391cd730ca635ea2c1c5630b050bce17990ac8e330e547c7471588de1e22357c6af13211c26384818b0312334a384c005030e31fa383c5d31bb51c0604a8fb68dd7035404046e58dca09e21d0c6590741125637584a482a712540a946ff8116024463746f381be0dd41ce46dd8c9a1434881862f0db91bc6242846f09421bae77880a48dd314a427246e79c4a138a36ec96f169d1b6652890b08dab18c4366c4c7098a00da363c48b094d125624a91728d8b14942ab46bf996a41542c845838ed61c8c3bb85830866090c2cd46b181da1182355c40117211aa624d8c988d4f023478746a389d60472013c485020a009c793436f83920dbc636469f80523b0a186c30f06191a76729811c8d37023c14b8ed482ab0b140ff815485e30f5422d82f08d2711f45d484788c07080445980f68a8312c40b5831089bf037407681d6853f126c85a41cf9776157a0c7c2670b7903de1a18b8e808f0a7c47e8603053e0dfc1bb837b0d2609b447784df117a215c46f816b09ce12bc09a8a2d031e2d5c0e786ef0dee39dc35887451fae15040c984d3091e11c402380f70aaa1d6c33d4693853e0dec44f435d86ba0c4e37f831289bf18fc25b852109bd1a2e056909c8d0f40a473e835c8d0707147c74677838a08a2335c0930525142e5a9839c826318b431581590261137e26f850a853f0a7c334c5130aad063e0b58b571ce2063a332c0d70572101a330c05f0b1e3ca214fc29f0aad188e2cf8f94853f1474292860306f60ddc31188a711c604d448686450cba0e0c47988c31cf605ac14f46238a4a18861bf885c8c070ddc1bf85e50c062432309c8e310ba04d445340f781ee02921aec38506b9179680486450bc9180e1bf83770c7e17bc47f90090bcb19742d785e48bdf18fc25f90090a4a17ba300c62d064117ee6368e7302f503fe16980fe8a1312fc28445f99a8234bc69e8d090f1a2f1a2fbcf6b163212022d7c64d097e3c14804865d0b760e542fb854709363ef41e585df02f63fd40188f4b0b5e17242bd45098a12151a2fbc4bf201219142f7cfbd0a1517960e482288baf3dfc1494509897e40247de85088bab428c2a345bb897e4024322865d21be072463645b98b56422a2dbd0091b46156a2d9c875068622822d5cfbd2011165e2ff8f04881b18a43178d36835b06b4206421f8082087a189c34106251606246905a8a9f11b48614505890e4292111c329044513c607a8eac89df13a469141f1832e07c2261c6451f3913060458e94896b12dc6984183838e060a251c2e314c112762418b8087cb02ac1f243c587760f121ffc3ff15491166725847c88ab042c7e6441982162e7a206c0f7207104760da811c881701641de847707e9102615b85e31fb9101e3138ce8837f06fc34540d181a230c42138423083e30ba068c0d1080e10b42148c32880f385c2178c2c81a3034470c4405a1de37f21e3c2b904750e8e21d8bb6873f392c23c438b8ac6165a068c0d11c39063e09a818e87130fc41fb805908f90dce32383311f860cd21b1d13305250d564b288de8657017469a4327a04a3e92191c20111660bd2190c333066a0ae40244319857208f218bc62709b20c0432a4311889a1d5c2eb430b8ac60bc2181c2d709810b1e24384a28567011c1eb871501450ab610187670de23ff42c042ab80e218ac6fa42a58aee17b2150cd631afa0c44686429f8e023ba20d7c1af03a109fe2b186350c4509f61698a1c80d715ac03880c9211207a402b828700d509de2d38dea84df190c309865884cf3e942084261804200c40a0423581b63dda118c05d1ed108be02c8f68845b124c274840304573a8c28b42299e761972111c1cb05720e5a10fc42d19f63b84203420792d23a947a64205891e40b20f8c121038205f20f0c0550169040e100810305e906ee2ff845d204106c62bc807082af00c400f821682ab09f42c0415194a6263c4ea8d3314a905362ff865a825f180c3004103a0ee160a07fc20120dd035e313862f0665034e075823681a330c42158c34819f022c14b82710dcd03367f48ed10bcd030e03780d280f309dc79e82ec80e71a4c09b407188ba17b2035c0b301b639a413340678c5a18941984025891206fc3b14013857a4132008c04f1c09003e0828f92800f11647e34005800e0c240398c4500e230f4002806b001e3a44621915b1d95003e0088067001d001e008806700d604540398c45000a01c461e806b01ae03540088b8b004a0acc0618c4d000e311c8ad82a31886316c74881e70b6e0c8c03c4007818631340398c45000e01c461e8011171601ac079802503de004c61f8f0b007200fc621827f1aad030e0358c5500e631140038071187a00445c5800501a2033407982a91df2316c03a866f1e4643e2039c0730009001e0028007188a01ce14c82a7198d001e00280d100222e2c0038c4d05360aa46248c5518b603fc10283731895001e00280d100222e2c039831b000e2dec6254067800a034403580111716044c624829905363114626806700e609340038c4280cf0014035811318920a6c6268297188e0a7462d8299188a03340388c3d00ce3144061866f10b63882061c06b206a) (q (ReplayFast.packedGroup 6 0x1cf20dfc497037d016e02d80368ffb0b543fe45d58c4a175225ac20b0cd10bce2b48649096e147425a8f9f07c20bca1b7c36f0cb9254e02e81408b1b16344a945d58c56175432c49618c1e11824abca39028104ae095833287270e4c30590b091970f84465456d8ada15bc16f48cb8ad20fbc465495389ae18c24a8c7470ada0c0a4a7c15d066524fe7378a38927b191c1ca865c927300d4011821683ef07dc2f549118f02263a469c4b90c61233e02784e2919719a43e94545898a131c2318da30a950cbe6e1832e85bf04f446540ab88fa151c05586cc83770b7c68f81bb0a8908be23c822f08f9232e09d8036918f047c19a48b389462a4242dc7ad0c61215e07b8b0c90a714747cf47a98f523f1a418c2d506bf096c1af482f9f4a393a416c343112d209e30b836081ef03dc46a81ed119920367be81c917851ffe12d8d448ffb096c822475782d612c43ab435f889a12c40b5835f0a851a7e3c7869e832306442a147578eae353a3bcc7650ef227323fbcab9070a2a023fac631131a135c23c46e78b4e16747e04323838605820cac19506230c44237846d19450c466fb8473194d06566548e0308e237e20c7c62b0c5e063a07bc32301ee0dd418889a314662b6c07b86bf15be15941b0909921ee0ddc2f88add14f206544f840b9821a02e225fc563080f027c0aa432395c20c4618880f70dce12fc2898e3b0b860cec1bc840715e62bd44d28951146e04d419147f383fe34cc16289da897f1b9c18880f7080e0de45798a370b863f6c57a87f5097e158c51b8fdb0c762bb43f984af0e8624fc3b58a7d071a05344d28d1d15ed1fd657289a5095a080485f44bf8b2e12fc66e47f3946e2bb47ed8e7a8dcf0c4457c401b80361b9a380c01b0e011b7600d86dc8d9b006c36642f380360bca152c01b054915ce00d8572825f006c09747e3803640723edc01b1b9d004e00d80128fa7006c53441d5803607523e4c01b15951efe00d8b2e8607006c18147bd8036280a3d9c01b14991eb600d8a2685cb006c17247a580363c623d1c01b20451e7e00d8dee8593006c164479780363f4a0e9c01b03a51dd600d8fe28e8f006c71840f1803603c201bc01b006d19a600d8e24871f17fc32c431191aa03dc2038775080e235407b8311003618ec7ce838f06c219a47be4311880e1e5c07b88d506f2050c46783f1118e0f5487b83110c76141c28984d50e8e1be41b0909920961e7c51a902914f51e7e7be8de919e633dc2798cb28f2f03dc1bc88528eeb18ec29290f70a0d19a62ad83910bfe3f4c014847c8bdf0e347c7440786ea03da188c135112d06ee58b833281ef1e943cf831101ee06ec2f78ad8837703dc3d2879f06221e3c2038ad881ef1e9418887a3119e06ec3d283110f3e1e5c2038af715ca12b42e18af5134a03dc30d8668880f006c31d8f9d0aae19745ae90990f5a15243d584c5098e156c3ba8dc3038a3f4c3298481080e3c341fb47ad839205ec26385fa8f571524512854a8f4b0c443cf87ab0f4a2b623d5c79f062206ec3d28af306fe27cc3d58af7134a186c2e18af48f57165c1be85c315ca28dc25680f68f4b006c31d8cc914051e7e188879f0f4a2be23cfc31115f21e7c81947a3a1321e8a3d4ce4b0b791e9684c90330f4719142dc47a18036191c501479f803633243228a028f2f0c443c7c5ff0cb21e5477a86270c8e335c80985488efb3eb42a5466993e60dec51b41bb956a2ae41888669155a2abc559801b0c763e742ab8b5d1efa06ec2ad86c50a262adc0e28ab11fa612b449c84808cd32abc55983610aae17fc2898525156e28145584311919a006c334863b06223e741b08b5d1efa156c3ba85ff072a3f4c84e47758c763df433b855a86bb05ac1ae40f785a62bd44d28ae501ee09fe37c827e8dcb07a466b42db8c5218b416d814d1cda335a334cae10cd22be2359c26b18f60ad432d4669957219a43598b0113ea2c2484c8b070c36269a359c5ff0c3217fc2ad8ef50cb2191c821466995720dec1bf866915e228ec4aa81351cf61d1c35987a31cfd0d661ac8ccc86230c44463461b9a6607fc16283598dca1dba188c3590f1e2b5c56d86bf15be1e5c557831109622b5430d84ab089a15941b085f1142e1df456c8775127a43423cbc5c315b90c4600d8565104e0d842f8831102d6253c7f18ad88f1f0d643c786bf11961e5c469478f8b862ad457784af15fa1afc57f856706c2006c41785f1062205ac4a98fe315e51afe2ff836086b32b445788ab916021afc57084af07aa2c242268565211a1e743b2876b0be2196473b87790c66255c2ee83590f1d1e7622690868d7f2b842ff879d0c8615c47c68e871c661afc7e8479d96020f542ff8b071e0a43b43b68745143e1f323cbc3d5089a258484346d58062262a35fc6271f0a2a52035c6bf0c4e01aa35fc45d0ad617b41b58df486cf04d435f800484c702ac23e406b80360de47b3856b04c601aa038c45d00e23c7c2a5426380e20fb413183670da91e5631586250a8e177c32c4577803615da306c60d212d1e4e1b8817e8f23047c0ae478d94be0572186c4211b7d0a86150830d1a16343a1ebc3b507ad0bbe2108d5e8037006c19d87c90b9a1f8a073c4870805030688d82ee80df030403b401b80361f8a036c1b303a1006e037806d0f1a43542038c690f2a039c71d801b0f22) (ReplayFast.packedGroup 6 0x2e44a6444d992a11346e8495f9bb63274226c44d12bd09762b5878f0bce097466b494b86020eb225fcac7129a12fc55d42bb83fe252c15d495f92ce027c58e43fb87f6353a4a5cd3316fd0d7e1af89888af328544e28ac10af22de2499c2391c8e07cc66b45e78bfe3de42f386250f8d20c60688af88f63411c55582648e7b0d64560457996ea186c5b7425d84ba3bd21e7c56503fe0b141ac840715750d764e2896b15822d8454f835d16e90d7e4de89cf124226d44cf89a1106226b216acaab08ce08e416a431392ce25644b1894d12f2252c4bd8a01089a18d42bc42d592660b143d880b9079e0b544af8e2306260d7a1e7ca8115122a5c54c8aa9079e145439e495f96d20d745c340b9958e29d455f8abb1592089c226809f1b4a02e46494933931220de4f68a2113de24cc1ae8a0e8f632cd45498b4b13660d7455e44b584ba257a1d6c7b1075a0d3c18388fd096a055c2ad86771067368c55b44b58aae151425a88218b9214da3fecaaf109d1ec604a802d003a024c06a80df0472075c71f834f0f6e25943d845418a822d322bcc5670ff90eb647e834f060e0eb449c8b3f10250eb62bc83ad1026173c3ab855708820a3a409c5c920650eb61d686e59a42173a2bcc6e50af22a82372c34f060e1b9455043ad869e27fc18342ef90260bbc1d68404902729bc54e8a34845f263411747ed851e12042ff88130c311346294900707c614a426847c7871e08723e1cf051f1e182c1cb81c50ab50d7e563897916b62d9c595835f144115065a585670a8117b64c087311d85161642387ed104a202c4198821106d15de2bb89610bd90c663e187b118ba1f1a002cc6b1986001215dc5852082158c5c3423d847a0c6415d45458f1e156c26f85450f56151c4bb8da2956f189c2a4421d9c5e087432d492396de2de459e8923127518460e2865c8c1f07141cb446180460084308860f04ca11842f646b182fe072432e425d9cda0ad41cb80350d6100fe01f825c856f18bc31482b7077a0dbc23080ed0451257e4af8460956b01540a04795927a075222dc13316f22cf422d8b6e88bf1e545fd42a5806e117c1524aa18bfe2a8466b86250cb12a867368ef487bb0f7439884788f2b18ac5a84449889211e2038c7951fce01c479942ef974a357421582ee949b2c24568844d15e11ea602e8768831f189c19b818e87b715c43d4413d827a0f6a210caa1149a1082550ce0b1846109c70749cd87de2732526c42d083e3092503cb4d140e2af2187cac3070a2a82186c405061e0c321edc66907b528ce70a8c29084a384a210cc290842384a3abc90910ba23b447988c3120223743ab889092bf183c32f454192be2cd455e8b110a822cca2e9c5d3149a41f41288a3292cb319c5c6824912c909161228404956710846c84ab189ba2d7a50eca1d139d29f62cf90a693fb017c4fe4a1b94fa286c210842b1c2129f67068c23084a382a53bca7d14ed2abe1138858952b2e445c6842118d6001454a818919812ab680090bb1fd12a7621584251bcd2a56667842119a1294e01983f693ff082c2c789fe945b15bc2c84a1b984a10746134a17945a2a723dcca9517d90c3e1878a1b142e1ee45df4245861a09145298c0914de10746034aa79b8e370420e8dca95471e145988860953b37fc7038c1c952b36bc2128db28aef17a42f580990aed1e163c28c0f17ce091c6bd47859b4e1e146b54a8d97ce365c2128d9293e736042128d848e0f163c4fe45d38ba6091412389f28ba7174c6e687071bbd174e12485d2950b2a145fb842317e52a16213842f1b8929f61138ace94b72fe46e384251b950c361868a5a93fb27f41fb4a7b8066008c0a04a7988220342534c251049e09246b04a6197c22f9420e8bde94b7296c5fb4a5fa10a333252dcbf1083a2fca2e9cf351822174c5fe4a5384920c36186842b084a36f2186c30d1b89293e01e803b000929366cc8d651b4928de20b80d0946b301c20e8c0894672fa45fa4a17885610846934405880a285c78a8c1a945b28b460d8423182d28b62139110944f412c1b04a259bd2197250ec9ad089a26f222dc3d308b6423a503c25b140d285e875841d182925d61e989751ccd198e547833488ff1b3c12a428f88f20cdc23440b3851e11fc1f48b3f0902015c00d9019016603742348662940b24f432390f70cb21df424d84630f5600cc0bd4573a03615cc3e942bb8576196a30eca05178914c62988db489a718742694a05841e006a268c4d10abd280e3148c7b06da196a25ac3e9096927fe108801a93e7306461085d317fd27c61b78630889338b422449eb87d23fda4edc3d50f39242e100890a939b0f843d949c18042020a4ddccfd1bd618624d2cf330a9124fe49f81408adb3fb423f856d051d268e3228f4a8d8f041c3634555891215522f0c62b0bc11926082864886df18a41b7479383921e4a322c645206d1c9e07b8b028dff023437f436d86da1c9a4c8c4bb13fd059e04681669317018c75c40cf81f2033a007c1b3001d15560d985548bc30f2c2f04649890e387a207c6490c5a103c3d949819d86118c076814917850dbe317836f0a910f6e1ed907a8de70384379440f881e16f233bc55b07cf19dc32e43db87ce0f6c16f8669172912d6271821109690a36146900c92ef00cc231496f8ace1e0a4b2cc7718c62e4c696473d82d6))) (q (q (ReplayFast.packedGroup 6 0xd6619f890a8673126c2f043218c961b9a055c0d5015506fe15481be8607041449442f98626356459d42dba04a1cc216ac0fb0de10aee32685b8856f191c0a6428f81de3a22139c6b706ba2f8212bc62b0c0108be07d849483e737c46f984251825063e73a855a82ff02e4486414192621862098c1bd07fd032666c8fe904ca03bc85a40b986fa02e205dc6d51d0102e61ba9099017202ec06481e71d1e1b62064c0b9026202ec0648393046e09847f7831b1f1d04c605d80c90172191c16b9095096e07cc26884b4817704c4182837b026205fc1308a7b07be02e4064864705ae02ec49f857b003a013c02e8055164a063c1478140831f076c38c864706b219620a0c0c90172130c098864702fe0f7c05d893f05ae098453d857b164a42a402a805d05f224041178576817704c40bf83df01720324261864705ae02ec2f290a905ae0c0419a81590282017423c40bb82fe04c41ef80bb017229ec06484c30c8e0b5c180833502b22f4c0a0805d0b9214ec20988308177032405c87190292402478284c314f6118c05d839304c209ac32382d70602155c52c833509fe2ac48488617112209cc0c78a6905a9063e5228405134d05fe06490a111f904c61bd817f0262155c0c78256845f23cc44889090576230a0bfc0b902fe07ec064864702620c0c0c786590be224044848ac105fa096c448418f8b2e0322098c0c9017216bc0bf80c91e0a17fc05c81311b3a16120bfc17f031e155c117825792020b6c448422f81723fbc064817f031e155c117871909860e4c3238c79029a32fc078831d057e04342e7848107ca0f3421b86dd0a1a07e412b89011122241487689c50ede07fc4e1422f8192165c480890911220adc43d418f82fe032405c85e509860e4c38c818f0c8e0b5c190822f0a760ce48548a0a867331e465f80f1021a1104240422f9e0a148c2ff822e8643144c0c7817f019217942cb83031202248c2bb43038a46173a0bfc579019202e42f284c307261c640c7817f0b9214ec78285ff0ab61e5c84e417f831e05fc2e4853a82ff02e406485e50b2e119c0c783930f62144c38c817f1fde0cec3238f051f1e17c41c1831d0ab607341818a870b2212ac1e6890906421c2c1d88891058a0b564d082d512410c8639f877b099e2c4459a8a070bb50c0e291862b13461442098c2d712a204c418142239d3616c2098c647026205640bf83950671063e06480b9096e0b5c84a851f09c616242e740c986ea032418280b9072603240c78261044608dc1bd82651676171429b8a1f0aae16fc2e2845b01ed088e06480b90c8e0b5c49e879106020cd20c7c0b901920b5c09d818f0ada0c041b990f3044642641bd80b905ae191c1ee83010642136426d84811f3a19b422484be831f426406480b905ae191c1c785ed0726063c11b8e8109b60dec516875686b3185c1ac418f81720b5c32380c902760c0454840c986ea23f42ab909906f603240c78535097214e42e4835f08c21d5a1afc3ed019218ac66b418f86f6063c064862b07da02e41af853708820eb449c81570992335c1fd8a04875b03240c7882106bf02e432382d7097a14a42e7820b072608dc1af418f831e14e42e283ac831f0eb405c80c91fde0f3c05c85291d0e181418d818e875b03242a2853508c20eb22d8c6c90901118625c862b0172191c16b83df0fea19621d6c0c90a8a14d425e84b909760eb41bd862b07da11843ab457793f62cac59689ad0c362aea2a2c0c9075a15142bb853708820fea2a2c3ed01920dec31583ad0a8a335c3ab45778a52173a230c5e908c215da2bcc55711f915063c28872897f29e407b435f85fe2a42064c8fd0aae03241af84bf0a6a0fee05c893d0c8e12041c98f9d0f2e156a1e7c5c50a6d032625f85370b8a02e43238659097e02e432382d707f6144c31885d506f60e3c2f8890112b603244848541127622141e7895886bf0d7c25fc4bf180614e225fc529097d13462d88a50897f0fec05c82d70b9e168c84b43fb91fa0fec2ab44b5951e196a226cf1d0abd0fee05c82d70c8e18c42c4858b178a20821f6c37b06ea0f7c05c864704390f7e05c83db8c8e0e3a1d6c62b0b22135c1afc4410a6d02e61ba80b886bb1adc5f9823f18110d6608a81d4862717fc32185c507b50bf63bc8ccc85f326cc4c48921135a28744e5809f07aa32b216ec1eb1f510aee1fd82ba851b015c14640b986fa02e42f2909901721f0c1ae42db938a2de40ff82c50e790b5650e89bd139e26240b587fe827b418c35940b9a1320dec05c40c9935a26f44e589cf13b626ca05cc0c9027a15e405c86290ced0ade16281ff06b212fa12ec05f1cb5032605c80c905f60972059c9eb0165097631686290b220fb41ef87b301be08a2064c0b905ba0dbc0c080c905f20bf449a813d0b0a0d7c3a38837167e29042e48313143e14dc655413d85b602e2064c0b906de18b4064858506be172441b8591139a0b5418940c98c5a0adc06440b991fa09741d680b90dca3e6c2a287a9028102e612e83ad027a29ec2e780b90fda11042ab40b9929604f41d6826101762a8405c413d84ba04f426885ce827b252c12e83ad017602e41c78c790bfe179c31285cf027a17a401a84b484bb0eb412e83050ada204a12ec94b075a02ec12e85450173290446e835f11222d0448482c512be33f4593844d04b6) (ReplayFast.packedGroup 6 0x2ba424985c715cd124e2be80f715d511960fe8a6287972a341e4cfb3085e108c5f043b3912a0d04431434d9aea109c6bd4299803a1baa107c351080908261078209006d09461a3864106a109265278076844b035c4e9422182ba1efc0ad42138c6207ac09687da82cf3bd426883bd079616442e380b90a1a172426883c9006643cc32f80290936185c232837f02ce1a2406c909a82cf171c3828349005217242498167080a1fda0b3c5910b7e33b4014826d0b8e17241d984931436084c4d38b0700c607ec1288225048e088411382491bc237946f18a29128229cc02084870202059c76e42519b4209441a68daa8427124c50d85910b7e33b42e48c25184e2fbc6028213090e0a6453b86ec89a31344231450d8d82134624d865e842711ac2498c2500d2308c01180350b8e16442df8c2b099202e4879865f0c1600a41098baf18f6185c5f78c2714363004602829908e60dfc047830317322f3c085911c8993171c48644938b7e1724800442181ae290209dc13b0a4e021404180d9003e056a120c24114890e661a28fee869f101442b431996ce2a6411389bc85ef224412d88c2858f036c06c839684cb03e434d4239890a11b474e4181883a0b1a0b0c6970e2e13cc2498c73093d057e36a81ea8277057c0b0801f209d04e60e28f7c81c3368c2a4402b869e170c1be813901be0dd407083970056057c016823901aa075c180831882730bfc1be8139069e04ec8488b190ca6139209dc34f0ca604ea0bdc63b045104ee09d81390a1a0d3c268830106ea1394328817b07d60dec2708669137607e43e388fe82f7139450c8ffb06ea076c7428f59030208e40bd839906f642042108785099105ee11c84e503b62a1448d842506f6420209dc34f03da04e61be850d06020dd41bd813b0d92021409c80831632036c06c8111021e008400f823b04ca05ec002851f06aa14cc5988aa7124a243c113892e82770dec1ba850d09a2147c1aa853305ee082c09d834f0ca23da4010805904720e643e38aa308432c1430b90270eb10e661cc8a47146504ee299835506ea0d3c09d8421078e150228fc34f0a23194c2ab450d89a213ee07b88d689ef007c52944f581b603641cb8f7c89a3171c1a744218732291c21044cf88463032264c86910de21dc355884a878f0f1c6f58758884b2e3426484251721118648f89151232243c48b8d17122510ce5e48d4d084a3522218cca5172e10946544417a09619621ffc2e31ce50d5e5898b3706ae32f21eeca6511210c5e31383fe84c336bc2498db68257020471b88ce81af04ac06f82610866105c21880b905ae0cec32583dd126e0dd406b831711f910c620b85c104c1105e16b812b04c2038c07080df01aa00ac19d8b2314fe1bcc1b9c5c70171098609582610fb104ae219812b0423171c0bf412b867604ac1308901199623da095c12b0b7e0984219812b0b861182095c43306fa04aa105c41720960502095c12b02fe10ca09dc931146d04ae1b9843302560cec320813b05ae092a095c64106e610cc16b833b060e162c07588b31d1e04aa09dc4310b9604ec32082d7060e082c108801b0b1a1952230c0b917090dce219826106762404069c2d70c82118406982d7060e0dec1b944958b12163c7e685571fda14da219c433092900160028b91083a13263848d390e1231c466244bf951e29443ac44b58ade08242c8449584c216ca06bc66501ad0f86323858907c104ae09586308867171c52144318c8234521f7c2370daa01221f0c3ef09ae0f8442d43cf8f9211f218bc62b05ae14042ab426184c205fc18b41e783ce0f3a1c5c6fd0be2340c1ad431794860986320857d0676098466586550a560c5c2e18460862f0c5c130833b0c821954295852f0a26332c2e184b5105a0f4c1a1889b092a228a18bc33b0c82098466586550a56170c2978513061221b4434887707a6158c87687650eda1d243b8872510de12b42008635086213d421984f70b360e2c08081bd062d11861bd8460896f14ac43644b586862262255c8710686227224ace67080218d424a4317854e1b2a130c26106f60c5a24ac5830e85119e488878103fe2752130c5cd04c1118616b837d04960c1c1b9c15701d72a44747905f066603ac0ae426184c2190419d831705ae19542e1851306e614cc46688df11f20f4c805876d0e8a1f344778b2504ae0df41ba85aa86e715f419d8e8311fe170c16b839306e604ec7f7437382ae417c1b9431790e60d0c44f42618c8215f419d81fb0caa170c2e6846105ae3fbc1be813b0a4229ec1308317072608dc1988335064a3d7c1b04317938e07fc445413b85ae190432a853301a7034c09d83171d022a42230c57d0d5d092e13080d381a62a3c4638a9081a70ccc19880d30f210906120824a849f21ac1ea886c849729a43c58bd68483092c120824f17d50e361c68460864b13ec192446190c2080443f445b8bde06ea224c94313210ffe315862f11650fee3b3900a87bf0f4c20086351cca1d0c3bb83df0cb10fb66c58d8d084a29821f2cfa11fdd0e3610189b08377191c1c681ba87bf17c41c543dd85ae00ac06f86f3129d0f3e52890670c310f36747833480cf1bcc2d0806681af0e7406b43b1812e19aa1d6c03521ad0e0e0238380856f0e3415b435f897217544f843139676391c189435d85a215fa0fac1f51405)) (q (ReplayFast.packedGroup 6 0x5c36b8ed70db619cc34290ab007e06e4688805f1a7e049c110401784e20a5c1de806904be405c0ef80171ac61f6c263804504ca06e40de8d3f024e3442022ced30806139c2798f3f17763442007c05b011601a46d98489014203cc06e81b3008a003c76a86850e66019476b84a117da11ac2378473022236c46d68d9f00a611142bf404580b636cc24480a1039a2fb40888d9f05360a5c6d58d9b01fa1cdc39a8ed30e5219f40228db1077211bc1348205089e13cc69f853d1a220dc40c140459b6603cc06d85e3014a01146b181e91fba0e9413683710426029a052c46b08e61aa41de8dac80b736e402d8d9f02222fb40898d55014236cc6e4873700cb028433984f080b7022c0348db30912028407980dd01b20afc14e86c706061cdc39a87331aaa19cc33e8763004a1a9c087803f037a36ac69f8bed0016344401d8db1024e0294235847302b62c5c6d6832d1ee207ac3ed4027800236bc0348db7014236cc086810b1b3e355402d8db10122009c6dc829d0605009e6d883b9021635540868d9f02122fb40348db31b6e02842f8802700ca36b2013c489008208e42368f5d0e6e1cd4013824d0e261ca414b83d905fa153a032cdb10122042c6aa810d1b3e01a46d980a100ca15b46cd406580b204340848db300ca00fc1438bca807f2fb4120803f1ac5016e02d80658cf21cec032405b9b66122405080f300b6129a032c0a11b661224032405b821635540848bed1b6602840798003021a367c14e82971b72366c2f1805b0512302a02dc10d1b3e0a5c6cd829d1b7204245f681631b6500066d98db7091200040678db10786016c6478109021a2fb46cf829d052e03f46dc8d9b0e6e1aa43398163815a11dc2048dad0482058a02dcdb71b66122402d86810e7603f202dcdb70002033c6d883c301aa07345f68111021e367c6aa829d052e36e46cd86a90bc611ac72e80451746358c66f8f9b03d2016a0e6cdb3091202840798f870399084e0c48d3e839b028427840cf9b66122405081cd0e6e1cd433987130e5219f40678d9f021a04442bb8c8e819f36cc14d829d052e36ac6dc8d9b0426323c0678bb915c614f429f81850f2634fa109c10917da36e40508db3018a36b4020846d02c60edc2a783d9049a0bf20e6c0a11b6603cc250846f08da323c6d6810d1b3e0a7410940019b6636dc2448001191e042408580fd17da35546d980a101e6000e03187370e6619cc007800300ed03f60508db300cb03cc25340019b6636dc24480a101e6037404580011a2201940de87630d1a1ccc3b084a108d611cc2378dad1b6238cc29e855109ce13ac7e78db48003022c6d98db7091203cc06e80db01aa00046aa810f21c62fb46cf8063039a1a9c0128d3f01fa36aa109c0c51b7103f60938bed0076367c0508db301e613c433886790cfa1cec07e80a4839b02846d980f30e66128407ec6c708e636e4067c0c51b59002e5f6803b00c6367c0458db30912028407980db08de0b542508f5d04da09c439982411b361a9c01290471a7e0dc46d54001811636cc6db84890142036c06784e701fa1c3400780630002002c5f681111b3e07346d8846f05aa1144136827504e217446b18fdd1b3507360318bed087e392a07ec0a11b6603cc3378733094211cc2378dad1b62392c21c8ead17d9033e6db81b3011636cc24480a101e603f43b189d90e6614f4250846b08de033a07ec1cd0142018c5f6843f105220ac27f855c814336cc06e841b014236d4217842908462fb46d68daf0222042408783bb018a367c6478d55082236e4273829d1b6e084c0d98e4f01fa140c0328d10842736cc0508db5085236b42178bed00a6108c6d783bb01aa1eb4172810f083603742088f950b5203142ae82131b563eec18740fd9b66122404580f31e6e2764235846f0a7a033e7198db08143160c20d8db301ba028406280e50b4a139c2b790011b6e0444084810f0622367c6478d55065619ec3ad85548143160c20d8db301e6037406a8db9091636dc2c28dad1f2a0eec7e786230b2629f42d484e709fe13e46888065037a02845f680cf1b3e04340898c8f1aaa022c1b68cdf09ba017451c840f042641546d58185055203f21b6c18d0d6a2dca109c0d901b6035417287ad0741033e06c80db01aa033c647805902160b943d68d5507420e9c6d540cf9b6636e414e82bf1b6e06f4032848b01e6037404590ab037e1d7c6d585f50ba20db46cd907d019e41641098240814336cc24580f3022204240878d9f191e355414e808b0d8602822c2cdb3091603cc2158bed022204246cf8c8f08e6284c1954583883636cc3dc8daf083a2c646d6457f877a1aa423183f51b3617442c790171ac50286029832b08d611bc6d883bd01420fcc26e8cde8657011472f8d6281430cac050858f1ac515e62048d9a8aef13c45f640a5814a028c138818520a2366a195c3f5065611ac5d18cde8adf2fb46d987b908563e546d6416982d23b9a22bc9271a650e0e22b8382866f0cdc84e44af83f21b32206c2e508190e16554838515910a9625781350e8105e60bc82a489a71d14269456d852e0c0a2a2c0d711560d0443740fd81fa3d3a2a0c5c701ed14d61db8471040a277c0514527811e3dd2291ca8514b5147e8648eea8a1b089c19e8947058a1662015c3450055134612d8b431dd5119616284648927) (ReplayFast.packedGroup 6 0x246d6841f07fa13b40948983092504a60008145019e323c023809c819f36cc0918db5001236b420f81450002121c11080fb029612845f687370f0e3b4c6838d10801336cc0048daf024636d40a28001084604a439b8673019e36c40a78c8f09e208120a7c47703c104a60048daf024636d4211804f17da068c64784f10cea1d440948518819f048c6da84231da604a413440b7888a124a004c05d0002033c6d98009191e02dc1dd805d02460514008807b08d611bc6d8809909321f2471984371f2a254c7ac841105e6142203dc1231b6a10bc27886790e7603d40e684a08013048c6da8145000202740f0847708d636cc6d88485029e2fb4080842f03461cdc39a86730e523d4403b807b1ac6002476c828708a203142e9414f8246004421c8ec90abd02de0918db50002045c08f81211a2234fc0da81a1191e10dc05b814f0d421cec0d1808717d9068e0a28db3000207840918db5020210bc00741a1886e047c68881211a7e06d408b81231b6a02dc0a78ec51ca21ae433a81ad1aaa3b245f684f1085e36ca091c1450342068c0d781d91b5a017426e83bb12a63c445aa812308b240ac2b48b3883b307646d94189831214d20ecc0011e062fb40a581cd891236da0d7c43b0341068e0088001028a07840d081a30a52147426e839e834700040a2809d06f6050a0d0c001028a3c0c5f68daf034236cc3dc84870202052c6d684dd034611ac25087370ce613c47a88c8f1ac60a4404e41a3829636b4080814500023f345aa8c8f077a13c46d8867908de439a0d0cdaf1b6600047818bed090e07340a5c14504423f647668e9c801f11ac23b800f094101b607a84f10cea36dc35d806c828b068c095c55b002102866d98bed085e1ee427f8db4808313c407a8f8a802336dc02080111a22047c0ec80a1028a36b2008cdb3034236d40508dad0022052c0958bec829706846da84eb029602846d681af002107666d981a11b6a02846d6805d002201040ee8d1109d604ac5f681af8872143c474412b883604ac0d3c4371b5d04ae08081bd1caa05846734003820a1cdc001867309e201ec7a88c8f0586358c76c8d9e814306846da8db30022106c0008db7091202846aa812b1a221e1c5f68fd9043e19e40c2873b04423a72095c48909d61554082875d0ec21ce435e84a1034e06ba050c001025636dc0d08db51b66028468884eb00221a8c0f48e511b5e19d47ec843f17d9028600081c30f0e02820b1cfc9023902865f6816303b1013e02780a0834f061411041a19b6600040d081a7040907a634e8504834f084c6aa81a703d10886000846b08e6078464741e99b5a3f6433c873b020a004420d800103d2323c0f0846b095107a67ec86790e76041420d8c3703d1069e1098dad030a069a109c441002106866d98011034207362208dac834306847798bec83430104000806302023f64337869702c6050c0ec8db7038607040e284891a2234fc1ba8dab1d6a1a9c1c388bc82c706140d08162825734fc0cb8f64824b19bc38b82611edd004609581251b5a23340088db2834f069c0b1cded191d04ae47e906d1b6a01041aa4125824a010402e812a824b04946d78041023e04847318d111a7e11ac0b184e7023a1a84728873b039a36d41098bed1d9235543248db284272ef46d941cd82c6010427b853b0c7e05c62c48a3882c7010408f8d11024a36bc02e81630a6636d20b1c00109da124c2138162824b01740208f1107760fcc23581cd1a7e04944a98031022e048c08f8d1102e215a459c8a390c7a21142984171836a0eec800841508263d0c5568db109ce03bc2418db7023a14fc34c86a50e5205c4229835304d641f2092c213008201747888589024a048c1dd8a390b52105486f863f1219084e020814580ba05120e6c04100ba0484095c14512a502de2758db680ab3f6433c873b0cea1d4428b823909ce0732020c055008236d46d98001016e10a42178dad17da136c09540b7919a01560208db51b6601541098dad200a08846d78129016d088621f8bed1fb219e439d82391b6238b471985a508d636e42458e9c816f01041098dad083636d46d984cb044236bc21f8bed016e3f62110c2131b5a106c0208db51b66132c1158504842701540208db5086e36bc09488e8816f02dc33a4055883601046da8db30996000427380551b5e341471b8bed177a02de3a8851680ab10dc68240419b66132c00084dd1b5a02dc02a846b008208167818bec808300440208fd90ce21c441eb81e9887636ba0e6ce4b1b6102de6d984dd1b5a2334008c001083a10ac6d7801117d901566d988db09ba36b40008473191e01540f0837f016d060e32788e682c702045f6415b845a36da094c4e91b6d044602680a081fb38dc5f640cf9e262fb2053c3171c9900fe07d803e814b370c68840a1800238fa032c4730565016e6da8045888e0004042403f93c6028a01dc12909fe370a013c7610d7a074200bce9b1b69003e2428db0801710ec27e84f9105d00066d98db7091202840008daf004e323c0078d55021e044c5f68d9f0076005c6d8846f00160b541608f5c802f043c5f6803b0226367c02d8db309120284079801709423d7439a82410cfa1e2413682710af1005e0898d9f021e022c0348db30912028407980dd01b203542358473014a428c6d68d9b077a42d414b84630ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d400a818b1a7e014c24c83c309fe1c046db8d11052a04640de871b092e0e8c6dc405397da139c00b8dad001236bc83f8125049100fe0048cdf007e34fc0c58014807f00940208d111b6e002466f8119002e36b46d9803f009b01ec6d7403f883a121c24f84f30d421c847b74017804a002466f803f191e005c0648daf1b66005407d818d0316355469f8e3d17da1ee4124866f008204a46884041824e370a01fc059000211dc05a837f20c900960048077191e02840268025007e36b423b8439008100fe01f81850142014c69f8db70372002466f811b00ee323c6da8f4d0d1e1a5c6928d111b66081c05f403f80ee323c050804d1b6e014c69f8db50012337c00080b508ee36cc6d68429099a146c0048cdf02361d343a586910d2e3d34692818701d1009603b8c8f014201346db8db50012337c0008daf09d2009405a846b08ee36cc6d685050e1e2652012cdb71b6a36bc27480a10012337c0298d3f023601dc647818501da36b40128db3007e02da074cd11017f3a2c6aa4073a0ca0dfc7e640539b6e36cc03b8c8f1b6a01cc02981991aaa06cc08281d10d7a1cec05f8dad007e372205fc1050366074435e873b08523722029c07300ee323c0298db50012337c5ea84771b5a1394266855712b901ce03b8c8f1b66014c6da84890012337c0c28bd508d611dc6d684cd085201cc25087370e9e146a039cdb31b6a01dc64781850896014c5ea84771b5a10a40048cdf009611ac336848902ca02fc05e8105020e35546cf807305063b646888d9b1ac613ac0f181310966064203bc07700ca355203bc0770143014c6db407780ee021c6d684991b6a002466f8db3002a11cc0c2818b1a7e01cc6888db701f612242758144810f000488440779b5e002466f8db3002a06140398d111b6e121c0de811c80e7155c72140658012337c0c6801480a736d40048cdf17da00f46808db280830ef43cc8e32807f108c0508dae802b36cc07d800919be010c0208db5007e36b421484cd15c6019433f801500e500fe6d980fb0012337c02180e900ee0eec0208db51b66002466f8043014236dc244803f1d5e11ac5f68e3300a610e43cc40778082002466f80431b6636bc2438db500023abc07e40419b66002466f8043008201dc0958daf010e3a6c6d64087890e021a095c0fb0012337c021843d09fe36dc688806d02321a6433e869115c6028c09b8dad08d6132c0298f5a80ef01046d980fb0012337c02180771b5e10f472580e99b6211bc2428a13014501de6d9800919be010c24380771b5a021e239841d007d01de02080010886021a020cdb30012337c0218bed1bda36b403b84f1008219e4237873b1b62005c0648daf01f6121c25340c9886a392a03bcdb317da37b46d680fb0f7202841dd8db1093a40c42378a1280db002466f84e709fe275c6884025800211dc0239064802f1104273800919be005c05084ff1b6e34440de8aa51ca219d42788e9b17d9005e6d9801702562fb200bc0fb002e36bc243800919be010c2738bbd00ee1a5475b866f0ce21c5c33e8403002a36dc0368d55004a34fc0dc818b173a42cc051879b02da132c29e846b04da0d4c074894907e20a7c064406d8012337c0c6806c804b139c6d7801701f6002466f804300ee121c3378717080600540ad8d11038e36dc034808b013200040b0849b01e2004c14a80251b5505866d7800919be010c07d80770cde01a40458db902c236ac154802482c3002466f804301f601dc33c873b22561b1c6cf415b977a052e7288147893e36da095c001010d005e6d78423002e1ee2050c41b000236dc05080870255028620d83bd1c96051c719853d1b66139c0048cdf091202840988d108143106c00484ff01423fc402983f2828f106c72584e70932000423584771b66323c07d8489028a344404380a0828b022c0048cdf000204640de871b154a0a5434c87010cfa2e8c6aa412b97da106c72584e70012337c01e8d3f025611ac23b8db30142323c07d8d110316058c051412ba00238cc5e185bf07e1048e0dc8db6823b04642799119093d03b6277896d1e9901d627384f3162e3442027c001009e44246d9804f077610dc7258db1019e10446db809102ea36e42418a190b262fb4080800919be00f40318661037e39146d587370e6a19cc33e8075048203b464780590fa103b60048cdf045e2e8c1368f991aa9033e235846f07e601646474011877610dc2088db701da28646d98bed1b6a10bc24984eb0022344204ec43d0109013e0278dad1b6601145f680551b6201ee21d8e4a80ab3f647668238809f002466f8dad1b6636d421484cd009e2fb47ec80550cf21cec11c8db10b8a38b2027cdad1b6636d4214800919be133421f88c8802316a42cf878c801300440a28123001236b40278d11023e36cc110809d17a62fb403d8ab5191d027642981ce809f36cc0278bed013a048469f80cf1b5e00246d6814b1fb2122c3378db90d2e16d4273811c813b00246d681231b6a000404e841b085a2d645f6409d9b6e04ac69f81231b6a000427586a30d4239443a986750a2e132c1028145000213c46478147013904ae0048123028a04ac0f88faf200a053e1ba8142825305846db40cf819e002409184cb1b5a0ed46da841f02b5033e0a28001019e323c04e81291a22047c0a3c37b028d04a600081231b6a) (ReplayFast.packedGroup 6 0x3d0c029810f0216035430585f10b7e24142b3858901720d4421085c90aae2ac400385371d860002003c0470a3a184c6758042800302e429b84d707c2001c0008241063226d44cb899f0f0626b2029c5bf120a2434304860b017217c421085c9008a1c040eb893d038a1a0c1a5865d0c4e18942a485911c6e09dc24a8fcb0002090423e8319139e26d44cb899f12de26b2027cee3090101162e38045009d010e56889f512aa027c570804306ce28ea027ccbf12190136210858f080a0bfc1a840458ad62c8430b8cd90502063a021c01f00662b4c88f404187d20f8c2e7403f86ee0dd401f821500d600a42c78478807f0dd401f804300520102008c38d002101061bb837908fa1a4c08686190082181402290f7137501161bb803f06f20114349404188fa0ddc01f804306f21a4c08686190082169c022c54703f202aa021c45d08be0aac0d885eb02f205dc131812e808311f430a8692807f00fc22e8d70807f0dac2a5401781ae005a01ec63b14460f7a01dc05f07ea14b41fc402592622c143d2401999c6165464f871e802f274c1d94015885e35e2008c88d114207f443a400f83a6002632c82bd0cb9001e11d8643215d000e0008015000610dc6d64001800236b4001c01717da000c6d880551b65000600b80150002139c008801507760004273841102ea28640078d55000e00ec0538322800f36dc00b8bed1b6604046dc84830b26002466f803d00c6000c6d880911a2206f400c80071b3e0a740df898b1b560a141204019802e2fb40808db9000636c40488d9b20fa0a8c855875f0be9001e6dc8db7002e2fb4080859300c6003c6aa80031b62024400381bf1b55001e1408f988003002466f801717da018c00a80031b6200040628db9092236cc0808019000e13fc6db8d1100da04640de86991d8a1cbc293867d052a0a746cd8d9f059a09b41418715191d001e0038db3002e2fb46da842f119900660038db3002a031400b8bed092610bc6da853906c223fa003c015018a0eec00b80030032009450c804f0822004400385a90b3e0fac26b80e301de18c4475840d20f9009600c800308fa003c6aa8059034a003c6aa80471255006600b8bed1b6604040018db1002a03146dc84910012337c01e8db71d5e36d400c88d91c8a45640364019802e2fb46d980031b6200540628db90922002466f803d1d5e36d41dd846f019e323c28e8ec300b203340c14017802a021c00a843f0012337c6d680031b6236cc23680451b6a13342148017159a3dac23d4017808a00242724015802e003c6aa81850029005e00b800f1aaa070c00081d6802b005402640179b5e34446458025002e002466f8d110232000c6d88daf07721234034800f1aaa024401f826900821a64394867d0b02114429e85d11b6e14fc69f8053030a06646478043014603e405480191b3e09b40ef82590be6366a029c00f1aaa070420d912102f901360d28c8e808336bc688800919be04640a3403f8012337c08c814b0e3900966888daf000636c40048cdf17da00f401f87b9004a09a201fcc911a21005e68880171b65009638e87211ca219e40378aa4802f11ac0018db1001e3554237846d191e36b402c84550832061469f81b50012337c08c80031b62005c34c86a502de14fc6db40178012337c08c81471b5d003e0328c8f007e36b4000800f08d601ca007c065191e003c0128063002d00966db8db3020a000c6d8848f0366024479b8065191e00fc6d68db71b6604140018db1091e06cc0208025018a36e414e82a31b3e366c5d58185094a27a40e84025801e01946478daf004a3dac3dc4025800636c41dc86731da636cc082800919be039c0128a6717d901066d98105000636c439b8e44807f003c0328c8f1b66000c6d88055002d003e6db8db3020a000c6d8848f0012337c20d800f1b5e00fc6d6804b076e11b402a84a117da1cdc21e871319b636d201fc1a7001f106c0328c8f1b6e36cc08281b3000636c400083b9007e36b42208db509d2039c38e8ed30d761cdc0078968807f000c6d883b91b6e36cc082848f08da01542508bed0e6e009476980e6804b36dc274805a801f06140078fcc802f3dac5f64003807e35540018065191d000e01f8d551b6e06cc6d980171b5a01340c2800300ee19bc7ec8bed008e19b2001c0531b6600fc6aa8db7091201d46d7810508d600940208e4b094210f40018bec809b00fc6aa8105009a074203dc5e31c5d01d60298db3002e36b420e8487007e3554082846b0012337c6db804d0366074425081870e6e34fc76980750a09014e01f8d551b66041400b8dad1b6e06cc02681d1030a2f545f6842b00063722026c0171b5a1ae43398fd917da01140124041802e36b420d841d1c9636ba01fc0251b6601ec02680171b5a014c5f68fd90cf21cec339810100c601ec01f8c8f013634446e180410386007c69f808d0246121c00b8dad0132000476a829501e2126c6dc8527053a366c0c08d9f08d6414a04dc07b0136005c6d6805317da3f643378697028d026e0048cdf022e0464052407b802e36b403b866f1fb2014c5f6407789ce005c6d680250e2e1a5c2828daf00da36da029c03f0222323a01fc0171b5a00fc27380531b5e36cc07d84730a0a121c20e8ed30e6e1282029c053000202740124053807e139c04d808b004a002466f800117da)) (q (ReplayFast.packedGroup 6 0x171c02485c31c76148405b404986ea02e403a863b0092101406b882707ce0bba024c00b0172170c71d85cd0c76105c292852111bd002e05c8e3b0b86173431d80b3082e191427c800b16ba012441380a505f60902059c4cb0172171c2e185cd0c7602cc05bc0b7104e02fc1e3809c817f02e42e685c706f627f205bc2d7046240fc1cc40b38172170c03a840501ae0f1c26585c71c76144c31d80b319962894186854511620f7c45740b38172170c03a840501ae0f1c71d85cd0a6621cc12286171e09002e05c863b0016105a055c05f1ea902a612080a4814f0b9c231402b918602ac45f88bd118a18ec2e6809f01521b1401585c3117623040538d1b117102a605588bf117a173404f806f007a02a410088b912ea1b1445d40ab8b8e230a054c8c303da22f2051c8ad0682089c47e88f711fe028c44582270b260f1c001837b068d028e16281ff08ad028604f80a105d6170c447806f071a02a405186c5110d028e175857d042a170c273820b0802028c3298d808153035c19f8880814711341e540a185d6005c0f6837f013e01bc1bb820101420b4c83780a311c21afc47240a384020f4c13e40a1917221441e9813504020bd408184d30ded027e27d85c711a90276120806e810f01744a1813f02e20eba037c87b0166013c289809d0caa0cec03780a310ea021c127886d10d6029401e87b706161db43b787450df203047c4887d0f7a21ca04ec06f014621d4043824f10da029401e86330c7a18fc320887710de21942b184ad06b9021e04f887a809f21ec02780a5010e027c7c4408790f6021c43786c510e5021e43d80a310ea170c43b88730ac618d404e404f810e01bc0518875009e093c43684d50e861dac052803d1ff220fa027c04f014a027c1a8404f815602a402780a3010e173c0508cee809f013c67785cd084102ae0558087814a021a055c87b014a02ac04f81428167170c43b40ab90f601bc052803d01460dfc00882f50dea1dfc430886b014621d4439887d000e0de431d887110ce0e3c6a7887880df21ec43e806f10960dfc055406f90e6001c438863b014a021c01e80ab06ee219c03781ed10d902ae05280a3042a004443986c510de18ec43a85c30b9a21dc105806d0bee0f241ef84b70795029605280a98b8621ea052c87b10ee173403680a510da028c43a887d0c7621cc362886f014f14541ef40a590f6029443e8d1b10e50296052802b214221ca052c5cd10f5028e2e3887a814314ac439409f83da21ca04ec37f00020de41be8867007a00440438ee70dde199c43e84b1000e21c204dc5c3068a034a043c0d7147d01de312825680eb17342a0407380be1c1a038c4b50c3901be09a816b19aa32ea036c9a90a82269a035c9f317b9012e101856505a6096c7738fdf13ba1bd4377804b0dc61dfc37e827b04f217642ee835b01f2062c23882a9092206dc75e406984b6035c77584d107161bba032c201058a0ab423f405987a20804886835880ab01448488398801f0d1432082d7046240fc183400984020fea003d0990ab633240038009032e15242a586270e56003a004c0071f36002402a883307cd0156003800900aa02e434f814280ab18ec0f68139029e08a2004c36f000e3e6c49e864721ee05242db8bc302860c0412540079992001c2ab864721ee015402c800f06de002415d853709720d7c46980e100e202cc7374009800e43dc49e8cc90c8e0164007836f21e600243cb879f00aa02e40348fbd1b4600c4032406994b243dc49e877d06de02e48798fa70c8e152419c84c70f1a0d440328a9101d607bc149838080cb0d443314059800e18247d34055800e3e9c2ff80070aae14bc66486c503da3e9c32380010f421e541b78a05021612043298f6909ee2a4401084be800f1e3c003863b20ba3df409c8229007e0d943d540078f1e02e400381c500aa196431385470a9200a41638cfe80ab001c0e280b91992182415e877503aa1e7c1cb810f08420d2c34f823b0006184c02c400781721e3c0008cc90cba197c02a86270be2182430585470a921c040e9844b005205940858f7f08420e0414981fb000e297c480406381720d2202ac1130cba197c31382b10a8e126c02a405b87563fda02ccce5174e091c43d405599921c0400989a480a7216454a88d0809f14b429488fc807b013445088a9007a227a026c001113d00f645385cd0b86225c45186c503da226c01e8898808b00841b14007914a0e1476e8ac88003156c000858f009e171c48685c7000201341068377000e1864305829106fe011c02283510b9203942e38a4300023ffc019c58f006501160228a6b02ce2814307404d8002001c30c85c91ffe163c2e38045099202e43048a431d1a1b047718bb706a201340ca8ad0800f001c000858f0b923ffc30b828d051624c47cc85c7099202e432d8a431d1a094472b8033832a1014568400780020114146828b1262118c3608fcb006613141be837501c100062e380070001010e2188433031633aa000c0012256197c48640078c2e000630c890d0c12182c05c8421008a00041bc81d306fe209440b880b108e119440140018b7e243430580b90842014c085810f06a200042c88a2d0902428c11b8195048226b2000c90d00a6042c30485c9008a1624000909d1fda00fc2dd90328003011448480450b7e243430483690b92) (ReplayFast.packedGroup 6 0x4480890d02fe00f448e87e111220f7401389090aca213445a804100d200aa020c35108b5009e47e817f00020f74480890d000e23cc01e8597004e23b415b84b1116a0b4431c8edb06262412012c37f004a0de4013c90d11fa001c479859711da12c40bf800107ba240401e891d00560be41698ee704fe2412012c00d02fe23f4000837f07ba2244480803d123a1f84484837900560bdc025816907520102009c37900550036006804d0f7500363da800d0026013c3e04013807a00143f4400d8fca171c0068013004a080c0fe87fa801b004c0fd87e50c820034002834505ae0e6480785c70b86009c3fc852b1996092a013c1ff1085004e3f2808b011e004c00285c70b861f7442185630dc1004e00980250afa009a012c7f1011600943ee8a091021004e3f280790b860bac02682150fca0234048808b011e1f740098c83191231848358c8100f632342ca8c870b9a400203dc36b00f5004e175804d042a0034048808f0cda028c0448d6f20d635a43da801317c50226026800d0cda0222051c5cd0fc90226205900100fa1f2a03cc0010fa9013e19e82d10116023c16281fd00f101363ea87e503da0234048804f0d5a39dc37e804d1fae150c2588047106901363f48005009a203c6948377103d013e3f48005001a1ebc05287ce809b1fa4026800706ee22f2026c00d009a1fbc00387ea809b1f940278089107a400c099804d011a028c34380d71035022600387d4809f023404587e9000a001c44f8fe111bd01361bd8818804f013440840258b861f92006c00d004a1b7c37e802706f2208a012c00d06fe2024012808b000221048418800804f34a440a80051091009641c800d81520032009c10d004900361bc883d06fe061405e80cb018e0224046808f000a18ec05582e7001a3df41b08b5d0162351c02782c705b6004c69785ff08d214f40138552809f0e5402740b18bc60872027c08901e2035c184808d011e13046a187970212043418e831b0bf10036055863b06fe003410e85e306c10036055819f06fe18ec0028185017a0034045808f1efa0d845ae8c9b039217c41cb839b01ae3254496831518be18c42b085df033631d477b87bb00561f7c01e8b45009d02ae1bf80ab033e02c41bf863b011a02440478d45043a0ad40fb8091011a023c6a2837f0c7617fc10e40b186fe18ec0468091011e02c46a2814d043902c61bf819f01573df431d808b0122023c64b821d0dfe0ad40e485ff176502a61bf837d0152201404580011022170c3ee856302aa1fc2054c3790116023c3dd87c51a521c0c371827b00021f5a052c08d0116064c01e40a39fd634a202bc37b02ad014e28581e706610126069900f0a2619042e6837501ae332c7418049001e0df4052862b0ac201dc02b84ff1f7a014c7f78133080a028a052c2d7150e292c0218325014a199419a8f0d07c9015e1be86410b9a3a0c0078ccb201e01241ba862b00ee056427f8fbd00a60f943b48fee80a70df40ed837b060a3d5402b8052814b0b5c02183250799028e2e6912315ba0bc45674069809601a204dd07316f901fe1e58523047e090c3c284cf04e501f61f68a6108562aca038c89f00b73b9c45e40438a023fca020c03d0a3e00aa01ac58f207d00ce113833f000500c63cf865c80370dfc26f837706f6006c01984b9043603845e18ec30062048402d8218806700d41bf81db014614ac00d85291ffe3b8c26f8047066e3f2c02084110f4e010c21080328087137c3d380470822173c2108fff05160ddc1bd80470c32169c67c832f0149010600d837f06f6250c59f83ac806b0dfc0ed80a30a56006c2948fff1dc608d426f837706f6011c0e28a311766195c0eb8397000e1ac406a83371f96010401a894309760f1427183bf062a01c201ac4110069010625e800105c6168c1ff4035884208241a880f704ba101200dc37f046a137c1bb809b17860dfc1bb84df046a026c0ed837b008e010403e80a30a5214ac2108621013e02ac089801b00461044042820e8037044c0eb80df03b614ac210852909be01fc01a801b128602a201ac421006200d409f841106a2010a055c1db0a56108429484df046a0a4c1358021006a01fc054c411041d028e1bf855703b501f61bf81db1a420dfc051804106ee137c11a809b03b63f2c023807d00e207b43d3407186fe0cdc1bb81ed084218840388a170a56137402186208147076c71e855680e3293455c8af102d6352a020c37f046a137c0ed837706f6011c049810b0f2e3cb40e280a308421e9c0388d21089202c478e841108d211e41f4855709ae02945a487d30081029642b81f315163a1c2e740718216024c0f08fcd016a2f543748071004610441a740a386fe07b40ed409b8e02365408985d680eb18442ad405583aa03c432d82af0c31006615380188093397c8488fee801719148aa400581720014288806f017200141a285c306e6028c47c4005817238ec0058e5f0172173471d800b0b86012402a8375104e32fc09d8f6b176a01d474d9091010602141be83070046036406e82c706f6088c31781f505b2104c8808005109e151c15084610682000c11f8da8809302e44e084be801702e42e385c3009202cc04d83c7104e002c68d80bf0151002e05c863b0b8e012471d88270016135c1bd80a501560902005c00b11bd02ce05c863b0b9a))) (q (q (ReplayFast.packedGroup 6 0x155c00b83610a5e027c292802e8063155c29785250c760d845ae852b003a001c01886531d3601cc30b809d0b4e0fba018c5570a5e035c04f852506c200be072803b176a156a00ec557003a14bc02885250a5e00bc51385c1003a14bc292802f144e09bc00283ad082100be00e8291003a001c292863b0a56057c297809f000a00bc01a83f100be13dc1e7402f800a0074297809f002e163c01d401d803a144471d401d806600742ad837f09bd0076297809f0a4a14ac0028031003a00bc14c84111b3a0fcc01ac017007500c631d80310ab500ce31d8f9d076200d431d82930d8a01142ab852b16ba1974003804307220e3c01940458aae14ac06d80350d8a0a4c003863b06ee1afc019404381e21e8c4d740358c760dfc01a80ad00ea439201ac0050aae005c297809f1ed614ac362863b0b8e0fc42e184170075007e010801f004600d41748060806f354c695853f1aa100d601080230af5002e00080350002002c47a40358b8e23c2016c63b0001009605d823c80331abc038400f8b9a003a004c5630c6e002437d8773003225c43684019802a39e2007c00f068a0092007c02506f6190416b8005001e2c142e1865500320dd47f78afb06660cc43c88bad0085006658282d7000a0dd4029400f86ea003c0368037058a035c00785c70e4e01b401b81ff000a00d432082d7061235cc00c83351a323a3c15c8f2f0b2616b41ce8ddf1bb206ac6ee84f302a500662e380d7001e1c9c036803703fe35cc49c8157000a00d452e828f005a190416b832903963e440018fe5057a37346ef81e5008a00647a482668033035c6ef83091bb20b8400c87e3076a375a022c0d7082601242ca8dd8806f003c00289f6806b190416b8331006a3cbc30c403581ae003c2e3872700da220c0ff82c51ae500b60028095005a025c00e809306ea1bcc40e88071652085c1ab4025801e0014586400f8096003c06b8025080a01447f79091001e009406b8404801f00d42df800e806b003c325804d004a0b5c0028035006e3fbc02e811f0462136c31880670ae500de00780370b3a0114012804d001e0d1416b864b077e00dc2ce85711632001402780990816118c234805b007e0df41bd86191f7a11d4212897e809f003c16b864b077e0e24026800f006e16743158345000a0c0404d837d0c32392418084e10ab614e201bc2d7001e192c012804d063e0efc01a8b190c6216f430b80370712135c2ab807f10e500de1a28025009a0c7c007864b0b7a185c2fe860705ae18c41df80351632102c880846906f612e4592803f1c5e14dc50f8aa2806b0bfc02f864b05ae0efc01a832100ae0b840278036801f08442e78345001e3a0c069404d8096013202dc57507820b7c118404f80be00b4867404d85ae0014026864b10be0ccc11986f3009e0efc183837d00ba0b7c4ab80370ad213da027c2330c960b5c06180351196015a026c2d7009e0134199404f82fe01dc16b8641066a2a3c747837d00420c1c80784dd12ad009601282d71f4a0136320817e804b0094025c34502fd009661d82d7004a2edc209804586f60502012ce4d0b3e16b42518a4910be072c281815c802b0d0400a401b8b8e000200ac225007a035c00288b68017209c00d8025000a15f42e1800b13aa011451780d7042a119c0a8898f0ede0b14369801504a90116002801b08ce006c002800b13aa0114805876f0da629c44c7400b8016001400d8467008a012c805876f0df215f410a84ab068e25f46b982c51331002e0268513004a106c2e180050036119c022804b20161dbc37c80d705da0b3c005857d042a21c4162834d00c90136002801b08ce012c06b857d042a1c8c16288708097006c444400b8c76002c51340458b86001452a801b004a00142be8a0d040608544dc834300ca0b1400ac0150e45009e101872c8037006c01388ee808307247be403b8ca61012013c63b1f3a156c35f868b1b3a04e45ae80f08037006c012826d08360014050803c8037009431d8005213226dc00d84ab068e0e3c44f90f70402009c3b786f900b500ce69b86d504d5006e71d863b004a15f401980d9071e006c41d80451efa0e441b088270076010429288ee807738ec2e1863b08360014290837f010a289c2028f591f9a39ac01d8362808b0e547be40338d7e15f400d883b0066011c020c025083615f41f885c3144e10147b58195162a2c3c8698b1a806700942e1841b0c76006c71d80050a4214ac1bf8a2703b600cc1658619008210147b58051008a020a020c41b1d0a021c893817d19d629b4219818710a900ce20d8085080a3a140438fcd02fa319c42a4027a016009c1e88b1a804f41048058b64804b23d401280f7006617142e683db1266009a019c8f5004a03dc00285cd0b8a295c5b18905137a43ec3b786f916c200144f28a57137a08047738abf14b20ddc507897d15320d440dd4027800a295c48289bd00c600cc54c40258b92171c578401b800a005a006c005068d00060bf803d121a23f4003800111e62404006859707b623b445a860d09622414870887a801b0034012885d11fa0004480890d000e23cc0bf803d1212159401388b50ab642644828637054a006c47140279212003447e80011202243400388f30fce191c1c9893d1f3a03c416486190be21a2c46e879d07aa0f4447188d500361562006c00d11fa) (ReplayFast.packedGroup 5 0x23dc80588f880070de40014009800200240068011003e00bc01285c700162a6c00e850d1421002e002889e801300d4006801f0006002c01f8011005e00142be85cf002e008401189f900122782011c00d000a00bc008801f0006002c01f80170042080400a8025055a0b1436782531506089c58f4021947a28ac3f989d0802f00d404f800d003e00440028025113e0f4400a820100b2161c3b786f905da187c4f38407128900360028025113e21ec006801f002200942e3899b137e158c0138984801b007c001800b007e00440178005120a171c2e689ab130e26744e489930eaa027a005c0010b9a00442e38005042a00bc00f83c70c7600cc30b800b2176008c283865301060272005c02f000218ec2e3801f000600841c880330bfe003400280290b9a004400580250056194c016809f042a005c58c86af00d500b6329809f042a1abc03e866d176a02140418037002e03cc01c8d7f1b0634ec6c38189190900ae000863b003e00ea010c02d0cb9007e008800521ee0e02008c011071e191c00f40118022007e1bb8002802300441bb8025000a035c00d802b007a01bc07f88f68023009447d400d82fa389c0968e728007000431d800d004205ec09c8005005e171c0018031003e13d42e68043013e289c040801101a2194c1774011800a0102006c0010c7600bc00285cd0986141c0068f8f058e011c04f85c70ca6005c86680110809003619384128007000431d8003027208a2001c00109ea00c40068e3b219a000431d8043005e0f1c0028017000638ec01085c700de090410a804506fe136435887fd0522319a022c3ad19f20b740f582e88023085400b809f224e0042020ce6b07ed008600085cd000218ec010803b800a141a010c00100421d6481d80410c763e741638054804301040008031004200ec31d8f9d0b8e00bc3058045097232c42a680f10bf6185c0ce819b033e449c08a4045800200c4010803b1f6200942994041800200c4010803b0082152a01dc63b000a0b6c0534021807600042e38005042a00bc1e38d9d00420e040228139008205cc25781a9015e1202022c17b0001010e4138000807700042e68001000a0dfc31d8383004a08a4406800512e500d62e6800080670d84000402180023df401880010c7604f425c821d0d66008426285c700660a242e683f7090100ce01880010c7604f480984c5014e152a018c6bf000100be2e18000804b001c000401d8b8e2daa003c5570a4a00c41b0852f013e14ac00e8005002e00bc74d800713fa0d1c0728011802201aa003c0070aae14ac31d80310a4a1704012802f1d3600141b083470c2e163c04e402f800a)) (q (ReplayFast.packedGroup 2 0xbc00189070002000c00d890280030004001803d000e01bc85e86030025001e01e806f21f600f403782010ede1be400440018002001a004c00905e9000600188ff03da0002003c8df0002001c472400b801e0002004c01500dd000e00480030002171c004802f004a001406b837906fe1abc00c86f50ed6) (ReplayFast.packedGroup 1 0x5e000c0008005120d000e037801b00060004002800b116e1fcc1bd88928007000400289028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27179 : (runProg 6 (evenMask 217) (s27179,get4 s27179 0) p27179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h84 h94 h96 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s27179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4183 u60 60) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z879,Z5271,Z879,Z879⟩,⟨Z1773,Z6820,Z1773,Z1773⟩,⟨(R u120 Z2854 120),(R Z7751 u111 111),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4769 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u94 Z1104 94),(R Z5452 u60 60),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6946,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3380⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4892 u12 12) u60 60) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1326 94),(R Z5696 u60 60),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2225,(R Z7158 u104 104),Z2225,Z2225⟩,Z3593⟩,⟨⟨Z650,(R Z5059 u84 84),Z650,Z650⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5858 u60 60),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7524,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R Z5305 u60 60),Z921,Z921⟩,⟨Z1822,Z6847,Z1822,Z1822⟩,(R u57 Z2947 57)⟩,⟨⟨Z268,(R (R Z4793 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R Z5493 u48 48) u63 63),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u48 48),Z6992,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3430⟩,⟨⟨(R u65 Z418 65),(R (R Z4919 u60 60) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5737 u48 48) u63 63),Z1376,Z1376⟩,⟨Z2271,(R Z7252 u104 104),Z2271,Z2271⟩,Z3651⟩,⟨⟨Z689,(R (R Z5113 u60 60) u84 84),Z689,Z689⟩,⟨Z1605,Z6733,Z1605,Z1605⟩,⟨(R u116 Z2643 116),Z7579,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4687 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R Z5371 u60 60),Z972,Z972⟩,⟨(R u116 Z1858 116),Z6886,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4821 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,(R (R Z5570 u48 48) u60 60),Z1183,Z1183⟩,⟨(R u121 Z2123 121),Z7060,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3491⟩,⟨⟨(R Z488 u76 76),Z4954,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u32 Z1399 32),Z5774,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7332,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R u71 Z733 71),(R (R Z5173 u48 48) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z6759 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2694 116),Z7608,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4751 u12 12) u76 76) u84 84),Z88,Z88⟩,⟨Z1049,(R (R Z5402 u48 48) u63 63),Z1049,Z1049⟩,⟨Z1919,Z6918,Z1919,Z1919⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u71 Z325 71),(R (R Z4864 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5670 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7100,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3530⟩,⟨⟨(R Z544 u76 76),(R Z5020 u63 63),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u94 Z1474 94),(R (R Z5821 u48 48) u60 60),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2507,Z7490,Z2507,Z2507⟩,Z3757⟩,⟨⟨(R u1 Z814 1),Z5211,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z6799,Z1746,Z1746⟩,⟨Z2758,Z7697,Z2758,Z2758⟩,(R (R (R Z4041 u12 12) u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4247 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5276 u63 63),Z897,Z897⟩,⟨Z1791,Z6832,Z1791,Z1791⟩,⟨(R u120 Z2859 120),(R (R Z7760 u104 104) u111 111),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z194,(R (R Z4776 u12 12) u76 76),Z194,Z194⟩,⟨(R u94 Z1110 94),(R Z5462 u60 60),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1986 7),Z6953,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4899 u12 12) u60 60) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5703 u60 60),Z1341,Z1341⟩,⟨(R Z2237 u111 111),Z7176,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3613⟩,⟨⟨Z654,(R (R Z5071 u60 60) u84 84),Z654,Z654⟩,⟨(R Z1579 u63 63),(R (R Z5871 u60 60) u63 63),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2589 116),Z7532,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4477,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z5315,Z935,Z935⟩,⟨Z1829,Z6852,Z1829,Z1829⟩,(R u121 Z2957 121)⟩,⟨⟨Z272,(R (R (R Z4798 u12 12) u63 63) u76 76),Z272,Z272⟩,⟨(R u7 Z1149 7),(R Z5504 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6996 u104 104),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3446⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5743,Z1384,Z1384⟩,⟨Z2279,(R Z7283 u104 104),Z2279,Z2279⟩,Z3663⟩,⟨⟨(R Z700 u110 110),(R (R Z5137 u63 63) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6740,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u116 Z2647 116),Z7587,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4731 u60 60) u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z978,Z5377,Z978,Z978⟩,⟨(R Z1866 u104 104),Z6890,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4839 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R Z5582 u60 60),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2131,Z7070,Z2131,Z2131⟩,Z3503⟩,⟨⟨(R Z492 u76 76),Z4962,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5779,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7355,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R Z5178 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z6769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7615 u111 111),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R Z5407 u63 63),Z1073,Z1073⟩,⟨Z1923,Z6923,Z1923,Z1923⟩,Z3322⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4869 u12 12) u48 48) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1282,(R Z5678 u60 60),Z1282,Z1282⟩,⟨Z2194,(R Z7123 u104 104),Z2194,Z2194⟩,Z3547⟩,⟨⟨Z605,(R Z5037 u48 48),Z605,Z605⟩,⟨(R u94 Z1479 94),(R Z5833 u60 60),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u121 Z2535 121),Z7495,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z6806,Z1755,Z1755⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7707 u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R (R Z4047 u12 12) u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4291,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R Z5292 u48 48),Z910,Z910⟩,⟨Z1813,Z6838,Z1813,Z1813⟩,⟨Z2866,(R Z7777 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4782 u12 12) u60 60) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1119 94),Z5469,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1993 7),Z6964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3413⟩,⟨⟨(R u71 Z366 71),(R Z4905 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5715 u60 60),Z1358,Z1358⟩,⟨(R Z2241 u111 111),Z7217,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3633⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5081 u48 48) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1595,Z6717,Z1595,Z1595⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7547 u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5323,Z943,Z943⟩,⟨(R Z1839 u52 52),Z6859,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z292,(R (R Z4808 u12 12) u76 76),Z292,Z292⟩,⟨(R u71 Z1165 71),Z5523,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z7037,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3456⟩,⟨⟨Z436,Z4933,Z436,Z436⟩,⟨Z1389,(R (R Z5752 u60 60) u63 63),Z1389,Z1389⟩,⟨Z2289,Z7297,Z2289,Z2289⟩,Z3679⟩,⟨⟨(R u7 Z713 7),(R (R Z5150 u48 48) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z6745 u111 111),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2652,Z7591,Z2652,Z2652⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4737 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z987,Z5386,Z987,Z987⟩,⟨Z1894,Z6894,Z1894,Z1894⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z316 7),(R (R Z4844 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R Z5661 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7075,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3512⟩,⟨⟨(R Z517 u12 12),(R Z4995 u48 48),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5788 u60 60) u63 63),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2423 u48 48),Z7405,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3729⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5197,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1724,Z6785,Z1724,Z1724⟩,⟨Z2719,Z7646,Z2719,Z2719⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5414 u63 63),Z1079,Z1079⟩,⟨Z1931,(R Z6927 u104 104),Z1931,Z1931⟩,Z3352⟩,⟨⟨(R u71 Z333 71),(R (R Z4877 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1312 u58 58),(R Z5685 u60 60),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2206,Z7137,Z2206,Z2206⟩,Z3564⟩,⟨⟨Z625,Z5043,Z625,Z625⟩,⟨Z1487,(R (R Z5842 u48 48) u63 63),Z1487,Z1487⟩,⟨(R u121 Z2544 121),Z7508,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩,⟨⟨(R u65 Z851 65),Z5248,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,Z6810,Z1759,Z1759⟩,⟨Z2825,Z7734,Z2825,Z2825⟩,(R Z4127 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4311 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),Z5298,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1817,Z6842,Z1817,Z1817⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7799,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4789 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5486 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6978,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3424⟩,⟨⟨(R u1 Z389 1),(R Z4913 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5724 u63 63),Z1370,Z1370⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z7238,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3644⟩,⟨⟨Z680,(R Z5094 u84 84),Z680,Z680⟩,⟨(R Z1601 u96 96),Z6722,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2635 u52 52),Z7567,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3841⟩⟩,⟨⟨⟨Z35,(R (R Z4667 u48 48) u60 60),Z35,Z35⟩,⟨(R Z967 u84 84),Z5359,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,(R Z6874 u104 104),Z1848,Z1848⟩,(R u57 Z3034 57)⟩,⟨⟨Z297,(R (R Z4816 u12 12) u76 76),Z297,Z297⟩,⟨(R u71 Z1172 71),(R Z5530 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z7055,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471⟩,⟨⟨(R Z464 u12 12),Z4947,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1393,(R Z5769 u48 48),Z1393,Z1393⟩,⟨(R Z2293 u76 76),(R Z7302 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3692⟩,⟨⟨(R u7 Z720 7),(R Z5167 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6753,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z7596,Z2658,Z2658⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4746 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R Z5397 u48 48),Z1030,Z1030⟩,⟨Z1900,(R Z6898 u111 111),Z1900,Z1900⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R Z4850 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1268 121),(R Z5665 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2166,(R Z7090 u104 104),Z2166,Z2166⟩,Z3522⟩,⟨⟨Z535,(R Z5010 u60 60),Z535,Z535⟩,⟨Z1464,(R (R Z5801 u48 48) u63 63),Z1464,Z1464⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z7448 u104 104),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3739⟩,⟨⟨(R Z806 u76 76),Z5204,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,Z6794,Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),Z7690,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4764 u12 12) u76 76) u84 84),Z164,Z164⟩,⟨(R (R Z1098 u30 30) u54 54),Z5444,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6937,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3359⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4884 u12 12) u48 48) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1316,(R (R Z5691 u48 48) u60 60),Z1316,Z1316⟩,⟨Z2217,Z7152,Z2217,Z2217⟩,Z3570⟩,⟨⟨Z644,(R Z5049 u60 60),Z644,Z644⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5848 u48 48) u60 60),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2551 121),(R Z7517 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨Z859,Z5263,Z859,Z859⟩,⟨Z1763,Z6814,Z1763,Z1763⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7743 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4163 u48 48) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4184 u60 60) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,Z5272,Z882,Z882⟩,⟨Z1787,Z6829,Z1787,Z1787⟩,⟨(R u120 Z2855 120),(R Z7754 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4772 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,(R Z5457 u48 48),Z1105,Z1105⟩,⟨Z1977,Z6947,Z1977,Z1977⟩,Z3382⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4893 u12 12) u63 63) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1328,(R Z5697 u63 63),Z1328,Z1328⟩,⟨Z2230,(R (R Z7164 u104 104) u111 111),Z2230,Z2230⟩,Z3594⟩,⟨⟨Z651,(R Z5065 u84 84),Z651,Z651⟩,⟨Z1553,(R Z5859 u63 63),Z1553,Z1553⟩,⟨(R (R Z2584 u52 52) u58 58),Z7525,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4415 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z5308 u60 60),Z922,Z922⟩,⟨Z1823,Z6848,Z1823,Z1823⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z269,(R (R Z4794 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z6993,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3441⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,Z5738,Z1378,Z1378⟩,⟨Z2273,Z7265,Z2273,Z2273⟩,Z3656⟩,⟨⟨(R u94 Z690 94),(R Z5128 u84 84),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u32 Z1611 32),Z6735,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u116 Z2644 116),Z7581,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4691 u63 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R Z5372 u63 63),Z973,Z973⟩,⟨Z1859,Z6887,Z1859,Z1859⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4824 u12 12) u60 60) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u32 Z1187 32),(R (R Z5571 u48 48) u63 63),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2125 121),Z7061,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3498⟩,⟨⟨(R Z489 u76 76),Z4955,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 Z1405 32),Z5775,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7333,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u71 Z736 71),(R (R Z5174 u48 48) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z6760,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7612,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,Z5403,Z1067,Z1067⟩,⟨Z1920,Z6919,Z1920,Z1920⟩,Z3317⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4866 u12 12) u60 60) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5671 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7102 u104 104),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3531⟩,⟨⟨Z545,(R Z5027 u60 60),Z545,Z545⟩,⟨(R u94 Z1475 94),(R Z5826 u60 60),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u57 Z2509 57),Z7491,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z6800,Z1749,Z1749⟩,⟨Z2761,Z7698,Z2761,Z2761⟩,(R (R (R Z4042 u12 12) u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4248 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z899,(R Z5284 u63 63),Z899,Z899⟩,⟨Z1796,Z6833,Z1796,Z1796⟩,⟨(R u120 Z2860 120),Z7769,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4777 u12 12) u48 48) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1113 94),Z5464,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1987 7),Z6955,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4900 u12 12) u63 63) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1346,(R Z5704 u63 63),Z1346,Z1346⟩,⟨(R Z2238 u111 111),Z7202,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3615⟩,⟨⟨Z657,(R (R Z5072 u63 63) u84 84),Z657,Z657⟩,⟨Z1591,Z6713,Z1591,Z1591⟩,⟨(R u116 Z2590 116),Z7539,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4485 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,Z5316,Z938,Z938⟩,⟨Z1831,(R Z6853 u111 111),Z1831,Z1831⟩,(R u121 Z2961 121)⟩,⟨⟨Z286,(R (R Z4804 u12 12) u76 76),Z286,Z286⟩,⟨(R u71 Z1158 71),(R (R Z5508 u60 60) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6997,Z2083,Z2083⟩,Z3449⟩,⟨⟨(R u65 Z428 65),(R Z4930 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R Z5745 u60 60),Z1385,Z1385⟩,⟨Z2280,Z7293,Z2280,Z2280⟩,Z3670⟩,⟨⟨Z705,(R Z5143 u84 84),Z705,Z705⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6741,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u116 Z2648 116),Z7588,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z981,Z5378,Z981,Z981⟩,⟨Z1871,Z6891,Z1871,Z1871⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z310 7),(R (R Z4841 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1224 120),(R (R Z5586 u60 60) u63 63),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2136,Z7072,Z2136,Z2136⟩,Z3505⟩,⟨⟨Z493,(R Z4964 u60 60),Z493,Z493⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5781 u60 60),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7356,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3725⟩,⟨⟨(R u71 Z748 71),(R (R Z5181 u60 60) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2706 116),(R Z7623 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4003 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,Z5408,Z1075,Z1075⟩,⟨Z1924,Z6924,Z1924,Z1924⟩,Z3326⟩,⟨⟨(R u71 Z330 71),(R (R Z4872 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,(R Z5679 u63 63),Z1288,Z1288⟩,⟨Z2196,Z7130,Z2196,Z2196⟩,Z3550⟩,⟨⟨Z609,(R (R Z5040 u48 48) u60 60),Z609,Z609⟩,⟨(R u94 Z1481 94),(R Z5838 u48 48),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2538 121),Z7497,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780⟩,⟨⟨(R u65 Z845 65),Z5218,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z6807,Z1756,Z1756⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7713 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4095 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4306 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z911 u84 84),(R Z5294 u48 48),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1814,Z6839,Z1814,Z1814⟩,⟨Z2868,Z7778,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4783 u12 12) u63 63) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5471 u60 60),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),Z6965,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3415⟩,⟨⟨(R u71 Z368 71),(R Z4906 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,(R Z5716 u63 63),Z1363,Z1363⟩,⟨Z2242,Z7220,Z2242,Z2242⟩,Z3635⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5083 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1597,Z6719,Z1597,Z1597⟩,⟨Z2613,Z7548,Z2613,Z2613⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4548 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5353,Z958,Z958⟩,⟨(R Z1842 u52 52),(R Z6864 u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3018⟩,⟨⟨Z294,(R (R Z4809 u12 12) u76 76),Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5525 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z7045,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3458⟩,⟨⟨Z440,(R Z4935 u60 60),Z440,Z440⟩,⟨Z1390,(R Z5759 u60 60),Z1390,Z1390⟩,⟨(R Z2290 u76 76),Z7298,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3689⟩,⟨⟨(R u7 Z714 7),(R (R Z5155 u60 60) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6747,Z1659,Z1659⟩,⟨Z2655,(R Z7592 u104 104),Z2655,Z2655⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4739 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z992 u52 52),Z5391,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1895,Z6895,Z1895,Z1895⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z317 7),(R (R Z4845 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5662 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7077 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3515⟩,⟨⟨(R Z518 u12 12),Z4996,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1447,(R Z5794 u60 60),Z1447,Z1447⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7408 u111 111),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3732⟩,⟨⟨Z788,Z5198,Z788,Z788⟩,⟨Z1726,Z6786,Z1726,Z1726⟩,⟨Z2735,Z7654,Z2735,Z2735⟩,(R (R (R Z4022 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z4761 u12 12) u48 48) u76 76) u84 84),Z160,Z160⟩,⟨Z1082,Z5419,Z1082,Z1082⟩,⟨Z1937,Z6933,Z1937,Z1937⟩,Z3353⟩,⟨⟨Z334,(R (R (R Z4881 u12 12) u60 60) u76 76),Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5687 u48 48),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z7145,Z2207,Z2207⟩,Z3566⟩,⟨⟨Z629,(R Z5045 u60 60),Z629,Z629⟩,⟨(R Z1499 u125 125),(R Z5843 u48 48),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2547 121),Z7512,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨(R u65 Z853 65),(R Z5251 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,Z6811,Z1760,Z1760⟩,⟨Z2837,(R Z7736 u104 104),Z2837,Z2837⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4367 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z5301 u60 60),Z915,Z915⟩,⟨Z1818,(R Z6843 u104 104),Z1818,Z1818⟩,⟨(R u57 Z2940 57),(R Z7808 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,(R (R Z4790 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5488 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6979 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3425⟩,⟨⟨(R u1 Z392 1),(R (R Z4914 u48 48) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z5727,Z1372,Z1372⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z7241,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3645⟩,⟨⟨(R u94 Z681 94),(R (R Z5095 u48 48) u84 84),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1602 u96 96),Z6724,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2637 u52 52),Z7568,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4669 u48 48) u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5361 u60 60),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1852 116),(R Z6878 u111 111),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z3045 121)⟩,⟨⟨Z298,(R (R Z4817 u12 12) u76 76),Z298,Z298⟩,⟨(R u71 Z1174 71),(R Z5540 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z7056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨Z476,Z4948,Z476,Z476⟩,⟨Z1394,(R Z5770 u48 48),Z1394,Z1394⟩,⟨(R Z2294 u76 76),Z7310,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3696⟩,⟨⟨(R u7 Z722 7),(R Z5168 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z6754,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z7598,Z2659,Z2659⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4747 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5398 u48 48),Z1032,Z1032⟩,⟨Z1902,Z6900,Z1902,Z1902⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4852 u12 12) u48 48) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),Z5666,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z7091,Z2171,Z2171⟩,Z3524⟩,⟨⟨(R Z540 u76 76),(R Z5011 u63 63),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5809 u60 60),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128),Z7461,(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2504 u104 104) u110 110) u111 111) u128 128)⟩,Z3750⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5206 u60 60),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1740,Z6795,Z1740,Z1740⟩,⟨(R (R Z2743 u54 54) u61 61),Z7691,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R (R Z4766 u12 12) u60 60) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5445,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6938,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3372⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4885 u12 12) u48 48) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1319 94),(R (R Z5692 u48 48) u63 63),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2219,(R Z7153 u104 104),Z2219,Z2219⟩,Z3574⟩,⟨⟨Z646,(R Z5052 u60 60),Z646,Z646⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5849 u48 48) u63 63),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2556,Z7518,Z2556,Z2556⟩,Z3803⟩,⟨⟨Z864,(R Z5266 u60 60),Z864,Z864⟩,⟨Z1764,Z6817,Z1764,Z1764⟩,⟨(R Z2851 u63 63),Z7748,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4191,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5273,Z885,Z885⟩,⟨Z1788,Z6830,Z1788,Z1788⟩,⟨(R u120 Z2856 120),Z7758,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4773 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1107 94),Z5458,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1981 7),Z6949,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4896 u12 12) u60 60) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1331 94),Z5698,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2235,(R Z7166 u104 104),Z2235,Z2235⟩,Z3595⟩,⟨⟨Z652,(R (R Z5066 u48 48) u84 84),Z652,Z652⟩,⟨(R u32 Z1554 32),(R (R Z5862 u60 60) u63 63),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7526 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4416 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5309 u63 63),Z924,Z924⟩,⟨Z1825,Z6849,Z1825,Z1825⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,(R (R Z4795 u12 12) u76 76),Z270,Z270⟩,⟨(R u7 Z1146 7),Z5495,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6994,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3443⟩,⟨⟨(R u65 Z422 65),Z4922,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5741 u60 60),Z1379,Z1379⟩,⟨Z2274,(R Z7267 u104 104),Z2274,Z2274⟩,Z3658⟩,⟨⟨(R u94 Z692 94),(R (R Z5131 u48 48) u84 84),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 Z1612 32),Z6737,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u116 Z2645 116),Z7582,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4714 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z975,Z5373,Z975,Z975⟩,⟨(R u116 Z1860 116),Z6888,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4825 u12 12) u63 63) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u32 Z1193 32),(R Z5576 u63 63),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2126 121),(R Z7063 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3500⟩,⟨⟨(R Z490 u76 76),(R Z4959 u48 48),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1424,(R Z5777 u60 60),Z1424,Z1424⟩,⟨Z2339,Z7337,Z2339,Z2339⟩,Z3713⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z6764,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7613 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z5404,Z1070,Z1070⟩,⟨Z1921,Z6920,Z1921,Z1921⟩,Z3318⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4867 u12 12) u63 63) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R Z5673 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7118,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3534⟩,⟨⟨Z599,(R Z5028 u63 63),Z599,Z599⟩,⟨(R u94 Z1476 94),Z5828,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2512 57),Z7492,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R u1 Z823 1),Z5213,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1751,(R Z6801 u104 104),Z1751,Z1751⟩,⟨Z2764,(R Z7700 u104 104),Z2764,Z2764⟩,(R (R (R Z4043 u12 12) u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z5287,Z908,Z908⟩,⟨Z1799,(R Z6834 u104 104),Z1799,Z1799⟩,⟨Z2862,(R Z7771 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4778 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5467,Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6958,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4903 u12 12) u60 60) u63 63) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1347,(R (R Z5707 u60 60) u63 63),Z1347,Z1347⟩,⟨Z2239,Z7205,Z2239,Z2239⟩,Z3620⟩,⟨⟨Z663,(R Z5078 u84 84),Z663,Z663⟩,⟨Z1592,Z6715,Z1592,Z1592⟩,⟨Z2596,(R Z7541 u104 104),Z2596,Z2596⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4487 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5317,Z940,Z940⟩,⟨Z1833,Z6856,Z1833,Z1833⟩,(R u121 Z2962 121)⟩,⟨⟨Z289,(R (R (R Z4806 u12 12) u48 48) u76 76),Z289,Z289⟩,⟨(R u71 Z1161 71),Z5521,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z7010,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3451⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R Z5748 u60 60),Z1386,Z1386⟩,⟨Z2282,Z7294,Z2282,Z2282⟩,Z3674⟩,⟨⟨(R u7 Z707 7),(R (R Z5146 u60 60) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1623 32),Z6742,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u116 Z2649 116),Z7589,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4734 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z5380 u60 60),Z982,Z982⟩,⟨Z1879,Z6892,Z1879,Z1879⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4842 u12 12) u48 48) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5653,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2151,Z7073,Z2151,Z2151⟩,Z3506⟩,⟨⟨(R Z514 u12 12),(R Z4977 u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5784 u60 60),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7357 u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3726⟩,⟨⟨Z758,(R (R Z5182 u63 63) u84 84),Z758,Z758⟩,⟨Z1712,Z6783,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7633,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5410 u60 60),Z1076,Z1076⟩,⟨Z1925,Z6925,Z1925,Z1925⟩,Z3328⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4874 u12 12) u60 60) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5680 u48 48),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2198,(R Z7132 u104 104),Z2198,Z2198⟩,Z3551⟩,⟨⟨Z620,(R (R Z5041 u48 48) u63 63),Z620,Z620⟩,⟨Z1484,(R Z5839 u48 48),Z1484,Z1484⟩,⟨(R u121 Z2541 121),Z7502,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨(R u65 Z847 65),(R Z5220 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z6808,Z1757,Z1757⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7715 u111 111),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4307 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z912 u84 84),(R (R Z5296 u48 48) u60 60),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1815,Z6840,Z1815,Z1815⟩,⟨Z2877,(R Z7787 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4784 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5475,Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6972,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3417⟩,⟨⟨(R Z386 u104 104),(R Z4907 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1368,Z5717,Z1368,Z1368⟩,⟨Z2244,(R Z7222 u104 104),Z2244,Z2244⟩,Z3641⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5084 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1598,Z6720,Z1598,Z1598⟩,⟨Z2632,(R Z7549 u111 111),Z2632,Z2632⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4555,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z5354,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,Z6865,Z1846,Z1846⟩,(R u57 Z3032 57)⟩,⟨⟨Z295,(R (R (R Z4811 u12 12) u60 60) u76 76),Z295,Z295⟩,⟨(R u71 Z1169 71),Z5526,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z7046,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3469⟩,⟨⟨Z459,(R Z4936 u63 63),Z459,Z459⟩,⟨Z1391,(R Z5766 u60 60),Z1391,Z1391⟩,⟨(R Z2291 u76 76),Z7299,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3690⟩,⟨⟨(R u7 Z716 7),(R (R Z5163 u60 60) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z7593,Z2656,Z2656⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4743 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z996 u52 52),Z5392,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1897,(R Z6896 u104 104),Z1897,Z1897⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4847 u12 12) u60 60) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5663,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7087,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3519⟩,⟨⟨Z519,(R Z5000 u60 60),Z519,Z519⟩,⟨Z1458,(R Z5796 u48 48),Z1458,Z1458⟩,⟨(R (R Z2426 u48 48) u63 63),Z7413,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3733⟩,⟨⟨Z799,Z5200,Z799,Z799⟩,⟨Z1729,(R Z6788 u104 104),Z1729,Z1729⟩,⟨Z2738,Z7688,Z2738,Z2738⟩,(R (R (R Z4023 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1088,(R Z5429 u60 60),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z6934,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3355⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4882 u12 12) u63 63) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5688 u48 48),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2210,(R Z7147 u104 104),Z2210,Z2210⟩,Z3568⟩,⟨⟨Z635,(R Z5046 u63 63),Z635,Z635⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5845 u48 48) u60 60),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 Z2548 121),Z7515,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R Z5256 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z6812,Z1761,Z1761⟩,⟨(R Z2848 u56 56),Z7741,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z916 u84 84),(R Z5302 u63 63),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1819,Z6844,Z1819,Z1819⟩,⟨(R u57 Z2945 57),(R Z7823 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z261,(R (R Z4791 u12 12) u76 76),Z261,Z261⟩,⟨(R u7 Z1139 7),(R Z5489 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6982,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R Z4915 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R Z5730 u60 60),Z1373,Z1373⟩,⟨Z2269,(R Z7243 u104 104),Z2269,Z2269⟩,Z3647⟩,⟨⟨(R u94 Z684 94),(R Z5097 u84 84),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1603 u96 96),Z6731,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u116 Z2640 116),Z7572,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4671 u48 48) u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z5368,Z969,Z969⟩,⟨Z1853,Z6884,Z1853,Z1853⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4819 u12 12) u48 48) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z5549 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z7058,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3475⟩,⟨⟨Z486,(R Z4950 u60 60),Z486,Z486⟩,⟨(R u32 Z1395 32),(R (R Z5772 u48 48) u60 60),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,Z7320,Z2295,Z2295⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R (R Z5170 u60 60) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7605,Z2665,Z2665⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4749 u12 12) u60 60) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5399 u48 48),Z1044,Z1044⟩,⟨Z1905,Z6901,Z1905,Z1905⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4857 u12 12) u60 60) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),Z5667,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,(R Z7092 u111 111),Z2177,Z2177⟩,Z3525⟩,⟨⟨(R Z541 u76 76),(R Z5014 u48 48),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5812 u60 60),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7463 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3754⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5207 u63 63),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1743,Z6796,Z1743,Z1743⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7694 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5447 u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6939,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3373⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4887 u12 12) u48 48) u60 60) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,Z5693,Z1322,Z1322⟩,⟨Z2223,(R Z7155 u111 111),Z2223,Z2223⟩,Z3589⟩,⟨⟨Z647,(R Z5053 u63 63),Z647,Z647⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R (R Z5852 u48 48) u60 60) u63 63),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2560,Z7522,Z2560,Z2560⟩,Z3805⟩,⟨⟨Z875,(R Z5267 u63 63),Z875,Z875⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,⟨(R u120 Z2852 120),(R Z7749 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4208,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z888,(R Z5275 u60 60),Z888,Z888⟩,⟨Z1790,Z6831,Z1790,Z1790⟩,⟨(R u120 Z2857 120),(R Z7759 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4775 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,Z5460,Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6952,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4897 u12 12) u63 63) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1338 u122 122),(R Z5700 u60 60),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2236 u111 111),Z7173,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3606⟩,⟨⟨Z653,(R Z5068 u84 84),Z653,Z653⟩,⟨Z1564,(R Z5864 u60 60),Z1564,Z1564⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7528 u111 111),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4476,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z5312 u60 60) u63 63),Z926,Z926⟩,⟨Z1827,(R Z6851 u104 104),Z1827,Z1827⟩,(R u121 Z2956 121)⟩,⟨⟨Z271,(R (R (R Z4797 u12 12) u60 60) u76 76),Z271,Z271⟩,⟨(R u7 Z1148 7),(R Z5497 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6995,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3445⟩,⟨⟨(R u65 Z424 65),Z4925,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5742 u63 63),Z1381,Z1381⟩,⟨Z2276,(R Z7273 u104 104),Z2276,Z2276⟩,Z3661⟩,⟨⟨(R u94 Z695 94),(R (R Z5136 u60 60) u84 84),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u32 Z1614 32),Z6738,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u116 Z2646 116),Z7584,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4716 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,Z5376,Z976,Z976⟩,⟨(R u116 Z1864 116),Z6889,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z308 7),(R (R Z4838 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1205 u56 56),(R Z5579 u60 60),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2128 121),Z7069,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501⟩,⟨⟨Z491,Z4960,Z491,Z491⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5778 u63 63),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z7340 u111 111),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3715⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5177 u48 48) u63 63) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6767,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7614,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z5406 u60 60),Z1072,Z1072⟩,⟨Z1922,Z6922,Z1922,Z1922⟩,Z3319⟩,⟨⟨(R u71 Z328 71),(R (R Z4868 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5674,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z7121,Z2189,Z2189⟩,Z3545⟩,⟨⟨Z602,(R Z5034 u60 60),Z602,Z602⟩,⟨(R u94 Z1478 94),(R Z5830 u60 60),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u57 Z2518 57),Z7494,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u65 Z840 65),(R Z5215 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z6802,Z1753,Z1753⟩,⟨(R (R Z2766 u118 118) u125 125),Z7705,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R (R Z4044 u12 12) u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4283,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5290 u60 60),Z909,Z909⟩,⟨Z1805,Z6835,Z1805,Z1805⟩,⟨Z2865,Z7772,Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4779 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1116 94),Z5468,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1992 7),Z6961,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3412⟩,⟨⟨(R u71 Z365 71),(R Z4904 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1349,Z5709,Z1349,Z1349⟩,⟨(R Z2240 u111 111),Z7206,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3632⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5080 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1594,Z6716,Z1594,Z1594⟩,⟨(R u116 Z2602 116),(R Z7543 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4492,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,Z5319,Z942,Z942⟩,⟨Z1836,(R Z6858 u104 104),Z1836,Z1836⟩,(R u121 Z2963 121)⟩,⟨⟨Z291,(R (R Z4807 u12 12) u76 76),Z291,Z291⟩,⟨(R u71 Z1163 71),Z5522,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z7017 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5749 u63 63),Z1388,Z1388⟩,⟨Z2285,Z7295,Z2285,Z2285⟩,Z3677⟩,⟨⟨(R u7 Z710 7),(R Z5148 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z6743 u104 104),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2651,Z7590,Z2651,Z2651⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4736 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z984,(R Z5381 u63 63),Z984,Z984⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z315 7),(R (R Z4843 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5658,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z7074,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3509⟩,⟨⟨(R Z515 u12 12),Z4992,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5785 u63 63),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7358,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3727⟩,⟨⟨(R u32 Z761 32),(R (R Z5188 u60 60) u84 84),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1723,Z6784,Z1723,Z1723⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7639,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5413 u60 60),Z1077,Z1077⟩,⟨Z1928,Z6926,Z1928,Z1928⟩,Z3351⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4876 u12 12) u48 48) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5681,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2200,Z7133,Z2200,Z2200⟩,Z3563⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨Z1485,(R (R Z5841 u48 48) u60 60),Z1485,Z1485⟩,⟨(R u121 Z2542 121),Z7506,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩,⟨⟨(R u65 Z849 65),(R Z5233 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z6809,Z1758,Z1758⟩,⟨(R Z2771 u125 125),(R Z7723 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4119 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5297 u48 48) u63 63),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1816,Z6841,Z1816,Z1816⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7798 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4787 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5479 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z6976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422⟩,⟨⟨Z387,(R Z4910 u84 84),Z387,Z387⟩,⟨Z1369,(R Z5723 u60 60),Z1369,Z1369⟩,⟨(R (R Z2264 u12 12) u48 48),Z7232,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3642⟩,⟨⟨Z679,(R (R Z5086 u60 60) u84 84),Z679,Z679⟩,⟨(R Z1600 u96 96),Z6721,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2634 u52 52),(R Z7557 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4644 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5356 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1847 116),(R Z6866 u111 111),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z3033 57)⟩,⟨⟨Z296,(R (R (R Z4812 u12 12) u63 63) u76 76),Z296,Z296⟩,⟨(R u71 Z1171 71),Z5528,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z7048 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3470⟩,⟨⟨(R Z462 u12 12),Z4946,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1392,(R Z5768 u48 48),Z1392,Z1392⟩,⟨(R Z2292 u76 76),Z7300,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3691⟩,⟨⟨(R u7 Z719 7),(R (R Z5165 u48 48) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6751,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R Z7594 u111 111),Z2657,Z2657⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4744 u12 12) u48 48) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5395 u60 60),Z1023,Z1023⟩,⟨Z1899,Z6897,Z1899,Z1899⟩,Z3255⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4848 u12 12) u63 63) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),Z5664,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z7088,Z2164,Z2164⟩,Z3521⟩,⟨⟨Z531,Z5008,Z531,Z531⟩,⟨Z1461,(R (R Z5800 u48 48) u60 60),Z1461,Z1461⟩,⟨(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128),Z7446,(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2501 u104 104) u110 110) u111 111) u128 128)⟩,Z3738⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5201 u48 48),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1734,Z6793,Z1734,Z1734⟩,⟨(R (R Z2740 u54 54) u61 61),Z7689,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1097 u30 30),Z5443,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1957,Z6936,Z1957,Z1957⟩,Z3357⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4883 u12 12) u48 48) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1315 94),(R Z5689 u48 48),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2213,(R Z7149 u111 111),Z2213,Z2213⟩,Z3569⟩,⟨⟨Z641,Z5047,Z641,Z641⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5846 u48 48) u63 63),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2550 121),Z7516,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨(R u65 Z856 65),(R Z5257 u63 63),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,(R Z6813 u104 104),Z1762,Z1762⟩,⟨(R (R Z2849 u56 56) u63 63),Z7742,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4391,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5303,Z917,Z917⟩,⟨Z1820,(R Z6845 u111 111),Z1820,Z1820⟩,(R u57 Z2946 57)⟩,⟨⟨Z267,(R (R (R Z4792 u12 12) u48 48) u76 76),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5492 u48 48) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,Z6988,Z2031,Z2031⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R Z4917 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5733 u48 48),Z1375,Z1375⟩,⟨Z2270,Z7250,Z2270,Z2270⟩,Z3649⟩,⟨⟨(R u94 Z686 94),(R (R Z5100 u60 60) u84 84),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1604 u96 96),Z6732,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u116 Z2642 116),Z7578,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4678,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5369,Z971,Z971⟩,⟨(R u116 Z1854 116),Z6885,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z303 7),(R (R Z4820 u12 12) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,(R Z5564 u60 60),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z7059,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3489⟩,⟨⟨(R Z487 u76 76),(R Z4951 u63 63),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1396,(R (R Z5773 u48 48) u63 63),Z1396,Z1396⟩,⟨Z2310,Z7322,Z2310,Z2310⟩,Z3708⟩,⟨⟨(R u7 Z725 7),(R (R Z5172 u48 48) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z6757,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7607 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4750 u12 12) u63 63) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R (R Z5401 u48 48) u60 60),Z1046,Z1046⟩,⟨Z1914,Z6905,Z1914,Z1914⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4861 u12 12) u48 48) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z5668,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7097,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3527⟩,⟨⟨(R Z543 u76 76),(R Z5019 u60 60),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5817 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7469 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3756⟩,⟨⟨Z811,Z5210,Z811,Z811⟩,⟨Z1744,Z6798,Z1744,Z1744⟩,⟨Z2757,Z7696,Z2757,Z2757⟩,(R (R Z4035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4768 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1103,Z5448,Z1103,Z1103⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6941 u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3375⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4888 u12 12) u48 48) u63 63) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1325 94),Z5694,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2224,Z7157,Z2224,Z2224⟩,Z3591⟩,⟨⟨Z649,(R (R Z5056 u60 60) u63 63),Z649,Z649⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5855 u60 60),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7523,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z877,(R Z5270 u48 48),Z877,Z877⟩,⟨Z1771,Z6819,Z1771,Z1771⟩,⟨(R u120 Z2853 120),Z7750,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4176 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27179 ok27179)
