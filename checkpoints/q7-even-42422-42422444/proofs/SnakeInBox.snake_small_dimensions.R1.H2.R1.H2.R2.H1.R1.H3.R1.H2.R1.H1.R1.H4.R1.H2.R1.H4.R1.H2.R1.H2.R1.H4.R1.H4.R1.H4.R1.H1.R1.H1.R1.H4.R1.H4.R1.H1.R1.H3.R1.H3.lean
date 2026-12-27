import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s30540 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 1008908577555300380) (lf 10671579287) (lf 10671579287)) (node (lf 140750240546976) (lf 1144034160576086106) (lf 140750240546976) (lf 140750240546976)) (node (lf 1585320401054597152) (lf 7674737329858134196246) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 352267) (lf 6711115783) (lf 352267) (lf 352267)) (node (lf 1368229) (lf 7822257251347178405932) (lf 1368229) (lf 1368229)) (node (lf 1777801) (lf 1103496268653133856) (lf 1777801) (lf 1777801)) (node (lf 1657386792661942320) (lf 936857580453101638) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 981902375571374166) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 954862085102796852) (lf 16040452267) (lf 16040452267)) (node (lf 15101206733) (lf 7969624018563054534664) (lf 15101206733) (lf 15101206733)) (lf 3195139)) (node (node (lf 10330573015638421454868) (lf 8265096191712208519192) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925158) (lf 954875278705459276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 882806691430170636) (lf 53332287348761) (lf 53332287348761)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 1008922871206674460) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161633475) (lf 8053981286) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 936849888300892192) (lf 6913024035) (lf 6913024035))) (node (node (lf 647185) (lf 94567060602924) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 963864886311043116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 1103489671985922086) (lf 1679437) (lf 1679437)) (lf 1859795)) (node (node (lf 83418980840616371454885892) (lf 1144037459715145824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 1008905279423381556) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 7969669054559328321544) (lf 14430134467) (lf 14430134467)) (lf 3244301)) (node (node (lf 119307817394325) (lf 1008889886126374936) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576050203) (lf 963886875335639124) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 7969714097152671875092) (lf 15101272277) (lf 15101272277)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 9060679691) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 119854284357660) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 1103496267042521096) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960203) (lf 1071957877524906022) (lf 16040960203) (lf 16040960203))) (node (node (lf 927837191354318982) (lf 98965107032116) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 1144008871808729132) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132676) (lf 134701986332720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986667575)) (node (node (lf 30238650343447) (lf 83569594826776) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 8043735279319965663286) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 936849886690279432) (lf 121510330671253) (lf 121510330671253)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 954857684640038940) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 116556286443604) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410617757850) (lf 909828289731313684) (lf 120410617757850) (lf 120410617757850)) (lf 3473749))) (node (node (node (lf 1237127) (lf 94560953008139) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 139646433361948) (lf 12148056197) (lf 12148056197)) (node (lf 13356277897) (lf 134702523645972) (lf 13356277897) (lf 13356277897)) (node (lf 15906480301) (lf 107764488323140) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715081) (lf 981886982408585274) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 837768494790950964) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (lf 2089087)) (node (node (lf 7895918115861830975622) (lf 8043591147639215128600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503480342) (lf 100063612108854) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511405016791359471638) (lf 828743704692031500) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162407)) (node (node (lf 2214830093) (lf 98962757812252) (lf 2214830093) (lf 2214830093)) (node (lf 17114325151) (lf 1144031961552814166) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451415) (lf 828752501456273430) (lf 69825364451415) (lf 69825364451415)) (lf 3277151)))) (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 102262634922012) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 123153356193888) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441441) (lf 972859989193064470) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 80999653353768227677749252) (lf 9060614172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 837764096744439852) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 1103475378200330276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974899)) (node (node (lf 14161240211) (lf 117656804786262) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 963869283015376948) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 7674512142180183867400) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3482023)) (node (node (lf 88520954929301) (lf 954846691940007960) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 9371909871923351961676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 101164465766412) (lf 66526426865689) (lf 66526426865689)) (lf 3277119))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 116556286296092) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1103463281693196296) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848542276) (lf 828753601907441700) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 647215) (lf 819754097288069172) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 9371927868729675431980) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 134701315244070) (lf 44535388872717) (lf 44535388872717)) (lf 2007253)) (node (node (lf 99516071190661) (lf 9060679782) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405331) (lf 98962892423220) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 828750301493461000) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 119309428072601) (lf 83570400722968) (lf 119309428072601) (lf 119309428072601)) (node (lf 102816351084699) (lf 8265123246295321624660) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627905638552) (lf 828752501322055700) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 837753102634795032) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 123152148201500) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 1103463281961631756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906463915) (lf 1071947978162028582) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288473613) (lf 98964099989515) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 7896026217641687826484) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 134703463465030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139654554370230)) (node (node (lf 84023517438318590189256710) (lf 1143997876691763224) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 9371900852629469298742) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 891787499318853640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 102265185853586) (lf 94564711235612) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216672799) (lf 1144030862041350228) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 1071957876316946452) (lf 15101305045) (lf 15101305045)) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 100064618266652) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 7527082324569524437036) (lf 56628540137507) (lf 56628540137507)) (node (lf 1777863) (lf 134700107284500) (lf 1777863) (lf 1777863)) (node (lf 62129856897071) (lf 108863999950918) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027071633) (lf 102263642062906) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8265060178308352278580) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103500669249847366) (lf 13893198023) (lf 13893198023)) (lf 1720444884563509310)) (node (node (lf 1253401) (lf 810731503863889944) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 954865382295502906) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 7453151215494289850380) (lf 135804116066455) (lf 135804116066455)) (lf 3309863)) (node (node (lf 2214846487) (lf 1144013269854748700) (lf 2214846487) (lf 2214846487)) (node (lf 9371806279240076607646) (lf 1144031961552912470) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 105785658228184424664121374) (lf 7969741119849947774998) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 53328528744465) (lf 1008918473160097820) (lf 53328528744465) (lf 53328528744465)) (node (lf 6644359235) (lf 1144037459110969440) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214430691488) (lf 101165405290522) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 112711552835717) (lf 810742499986800684) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450149) (lf 7896161321232462676012) (lf 1450149) (lf 1450149)) (node (lf 120410416455883) (lf 1103490771363348516) (lf 120410416455883) (lf 120410416455883)) (lf 1666396739890462770)) (node (node (lf 46731190509587) (lf 1008926172358901850) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369155862660497424) (lf 9371909858729212428340) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5704933443) (lf 5903633718300100444168) (lf 5704933443) (lf 5704933443)) (lf 3178761)) (node (node (lf 88520954929289) (lf 963853889852588056) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515703) (lf 112157031956556) (lf 1515703) (lf 1515703)) (node (lf 12691900407449987498008) (lf 6051207677487115059220) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 3422871587) (lf 117654455762972) (lf 3422871587) (lf 3422871587)) (node (lf 11953940561512599404548) (lf 1103473177297993736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808365639) (lf 828759099599880230) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433745) (lf 954862086109429812) (lf 1433745) (lf 1433745)) (node (lf 12550791339) (lf 1008900882584829996) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 1103490771766001706) (lf 121510062301387) (lf 121510062301387)) (lf 8121147495)) (node (node (lf 810731505810817156) (lf 810731499300290584) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 98963563528244) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 6493992579054663139336) (lf 48933972254741) (lf 48933972254741)) (lf 3326223)) (node (node (lf 7969822186296669536392) (lf 1143997876692369432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816283967642) (lf 1008922871475208276) (lf 102816283967642) (lf 102816283967642)) (node (lf 1558297154224275482) (lf 7305658332095684329492) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 1008889888475185176) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 6845923356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 134702523580428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15235375275) (lf 101166881685552) (lf 15235375275) (lf 15235375275))) (node (node (lf 5435957257) (lf 981884783385329718) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 7527109350565335220276) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 16443179102) (lf 5436465223) (lf 5436465223)) (lf 25233924184)) (node (node (lf 118207768879251) (lf 8264916047727113371672) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098979476296204436) (lf 963870383869182006) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232775720983) (lf 1071931485487611912) (lf 52232775720983) (lf 52232775720983)) (lf 3178785)) (node (node (lf 981886983952621714) (lf 1144008871808172060) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325111) (lf 981902374564741206) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034775) (lf 7674755343157132083220) (lf 53332690034775) (lf 53332690034775)) (lf 3227993))) (node (node (node (lf 1188963496839159814) (lf 112159246352412) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109417990) (lf 8264952087519248678956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712325) (lf 134700241502230) (lf 1712325) (lf 1712325)) (node (lf 69826438291503) (lf 111063023206474) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 112159246712908) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 918833288083767348) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 134704670687320) (lf 1712209) (lf 1712209)) (lf 1153061708850118846)) (node (node (lf 18143619768329) (lf 837753101628162072) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 8265105217603160948794) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 8781316788803793485836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244331)) (node (node (lf 4228112411) (lf 1008906378532012060) (lf 4228112411) (lf 4228112411)) (node (lf 12819243169) (lf 1008926170815397978) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018385) (lf 882806692101259286) (lf 53332690018385) (lf 53332690018385)) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884619280) (lf 112158239719452) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235326147) (lf 139646433280100) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 7305658338692754096160) (lf 1859683) (lf 1859683))) (node (node (lf 112161729937549) (lf 963864887317676076) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416589961) (lf 954857686519414828) (lf 12416589961) (lf 12416589961)) (node (lf 13893198019) (lf 1103512761596231716) (lf 13893198019) (lf 13893198019)) (lf 2007219)) (node (node (lf 46732801187861) (lf 123154362826848) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450157) (lf 981883682330198068) (lf 1450157) (lf 1450157)) (node (lf 14698586323) (lf 7010438362724686807048) (lf 14698586323) (lf 14698586323)) (lf 3293449)) (node (node (lf 119307280507017) (lf 9371909843336049639448) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 1144026463994839116) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 675621314274443284) (lf 119311441764505) (lf 119311441764505)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 83571943604235) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 1144031961552699420) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1103486371437723656) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 909828290939273254) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 1008905281637974068) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 1144008871808630828) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1103489672657010736) (lf 114912724033677) (lf 114912724033677)) (lf 8523800663)) (node (node (lf 954862087049461892) (lf 954846689523630104) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824099) (lf 1144013269855240244) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 6494019600652427411464) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543)) (node (node (lf 50031738724379) (lf 810742494416699420) (lf 50031738724379) (lf 50031738724379)) (node (lf 434221) (lf 9371954912317672259668) (lf 434221) (lf 434221)) (node (lf 120960977617098) (lf 828759098391920660) (lf 120960977617098) (lf 120960977617098)) (lf 3342673))) (node (node (node (lf 188423) (lf 83571944390680) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 7517028380) (lf 12148056227) (lf 12148056227)) (node (lf 963883583311200390) (lf 1103469879568367636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 129757540335786) (lf 972881985465417790) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 9731940489) (lf 100064618807350) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 8264979113515059462196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 1103500668712976446) (lf 6375989323) (lf 6375989323)) (lf 2007277)) (node (node (lf 118208171532435) (lf 6862999526919656341528) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 100063075139638) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 6051198665889813790732) (lf 47834326425623) (lf 47834326425623)) (lf 3326241)) (node (node (lf 15944730714125) (lf 954862082686615580) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 1008923971792142422) (lf 12819292335) (lf 12819292335)) (node (lf 53332690001951) (lf 693636812295585814) (lf 53332690001951) (lf 53332690001951)) (lf 3391835))) (node (node (node (lf 1187977) (lf 117656804573212) (lf 1187977) (lf 1187977)) (node (lf 819750800901554310) (lf 810742498980167724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613961) (lf 1103473178908606496) (lf 1613961) (lf 1613961)) (node (lf 139654017433774) (lf 118759604600920) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10134659219) (lf 116557293076564) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 8265096207105371308084) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540220432) (lf 5534653800828964536328) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105599)) (node (node (lf 48930482233365) (lf 918817894920978456) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802505322663) (lf 102262635282490) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 6272586616372495335436) (lf 53332287348821) (lf 53332287348821)) (lf 3244337)) (node (node (lf 6375858207) (lf 918836583665713180) (lf 6375858207) (lf 6375858207)) (node (lf 17248493745) (lf 119854821310554) (lf 17248493745) (lf 17248493745)) (node (lf 1585320401457315920) (lf 101165136855062) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3260783) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 102261292744732) (lf 12819095707) (lf 12819095707)) (node (lf 140750240481440) (lf 1144034160576168026) (lf 140750240481440) (lf 140750240481440)) (node (lf 123709890961569) (lf 7969885235038023893014) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 614411) (lf 9060515868) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 837764095402262572) (lf 12416589991) (lf 12416589991)) (node (lf 972891882010476680) (lf 1103500666699710496) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 202317723467824) (lf 972886377472131142) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 9371900851529957670964) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 6051198663690790535176) (lf 14027432081) (lf 14027432081)) (lf 3227907)) (node (node (lf 10330573011789929414664) (lf 954846690597830680) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 954875279242330188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 909828289194442764) (lf 66526426882073) (lf 66526426882073)) (lf 3522871))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 15100813465) (lf 116554944118812) (lf 15100813465) (lf 15100813465)) (node (lf 15235375299) (lf 139646433362022) (lf 15235375299) (lf 15235375299)) (node (lf 1859779) (lf 972878685319921696) (lf 1859779) (lf 1859779))) (node (node (lf 385035) (lf 94566053412871) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 9371909854331165917228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1103490771497566246) (lf 44535388921925) (lf 44535388921925)) (lf 1859763)) (node (node (lf 99516071190675) (lf 9060532324) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 1008905280094470196) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 675614717204676616) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 119307280490633) (lf 1008889886260592664) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911276715) (lf 963886876006727764) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622493337) (lf 720657310548230164) (lf 123709622493337) (lf 123709622493337)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 83571943637016) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 119854821228572) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 1103500665089097736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960171) (lf 7969885243834116915238) (lf 16040960171) (lf 16040960171))) (node (node (lf 1187857) (lf 98965107114036) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 1144008871808794668) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1103512762401538096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783959)) (node (node (lf 47832447000599) (lf 83569729044504) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 8265096208204882935862) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406084) (lf 972878683709308936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490073)) (node (node (lf 102815008776339) (lf 963864884028997660) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 1144030862041202772) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305051) (lf 936849887495585812) (lf 15101305051) (lf 15101305051)) (lf 3490133))) (node (node (node (lf 1368199) (lf 98959536390151) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 139646433427484) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335815) (lf 1103486372243030036) (lf 14564335815) (lf 14564335815)) (node (lf 1957999) (lf 1071964475802632260) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1008908580172857402) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 9371783757939645825076) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 134703328510020) (lf 14027448523) (lf 14027448523)) (lf 69826438225983)) (node (node (lf 7896026202252887867526) (lf 810731502521712664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 1144014369366933558) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 7010429357724455305228) (lf 119311441748119) (lf 119311441748119)) (lf 3211559)) (node (node (lf 1946329101) (lf 98962892029980) (lf 1946329101) (lf 1946329101)) (node (lf 105015911309487) (lf 117655798071382) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418639) (lf 7969732112650693017622) (lf 69825364418639) (lf 69825364418639)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 53328528793625) (lf 1144016568389681180) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 1144037459110953056) (lf 5033730115) (lf 5033730115)) (node (lf 141302345375905) (lf 1071939182069006358) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 81000833945388945089052676) (lf 9060679708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515687) (lf 918828889500385324) (lf 1515687) (lf 1515687)) (node (lf 12175202411205714526218) (lf 1103478676735262756) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 117656804851798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369121227842879504) (lf 963869283149594676) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 7969660047360073564168) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 84122774184073) (lf 9371900836136794882072) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 981896875664425036) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769369) (lf 909804096851623948) (lf 66526963769369) (lf 66526963769369)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 1144030862041055260) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1103464381204840456) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542244) (lf 101166076379172) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81605370723245044590002182) (lf 837768495797583924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1008900881242652716) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 1103512761730449446) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2007221)) (node (node (lf 117108257235077) (lf 9060679792) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 98963563511860) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369477) (lf 7969714090555602108424) (lf 48933972369477) (lf 48933972369477)) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 83570937593880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104466155454634) (lf 981901273845153876) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 7305649324896429572116) (lf 1794139) (lf 1794139)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 918817895927611416) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404707) (lf 123152819290140) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736546106338197510) (lf 1103472078054785036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040878283) (lf 972878685991010346) (lf 16040878283) (lf 16040878283))) (node (node (lf 5435957261) (lf 1144013270459334708) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 819754094939258932) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 134703731900490) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 206716307161176)) (node (node (lf 84023517546408279848181766) (lf 6641602569237720039448) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296319140) (lf 8265105215404137693238) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834291348) (lf 7969903241739952013320) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277083)) (node (node (lf 119857371898002) (lf 94564845453340) (lf 119857371898002) (lf 119857371898002)) (node (lf 11732412989545260630046) (lf 981902373222563926) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 882786897133862932) (lf 15101305037) (lf 15101305037)) (lf 3424599))) (node (node (node (lf 9739988966106397196292) (lf 102258473926663) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 7822230229749414133804) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564253833) (lf 1103478675795738646) (lf 14564253833) (lf 14564253833)) (node (lf 69826572574799) (lf 1071965575314260038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027202705) (lf 1144016568994218042) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 918833286741590068) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 134703462727750) (lf 16040714443) (lf 16040714443)) (lf 141304358887615)) (node (node (lf 18143619768341) (lf 9371756720948718764056) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 954865383100809274) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 7674512144379207122956) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326247)) (node (node (lf 4228128799) (lf 837769590141796380) (lf 4228128799) (lf 4228128799)) (node (lf 12819308721) (lf 1144031961552978006) (lf 12819308721) (lf 12819308721)) (node (lf 105785658228184424395685918) (lf 747680007824130070) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 10625473221738958618640) (lf 112156897542172) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13356277955) (lf 123153356292192) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430625952) (lf 855768597904474138) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 94567664820356) (lf 810742494416699403) (lf 94567664820356) (lf 94567664820356)) (node (lf 12416491657) (lf 8265096202707324796972) (lf 12416491657) (lf 12416491657)) (node (lf 13893214411) (lf 1103496268921569316) (lf 13893214411) (lf 13893214411)) (lf 2023669)) (node (node (lf 29139004497941) (lf 119855827959898) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660481040) (lf 8265123228703135580212) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6107619411) (lf 6051207670890045292552) (lf 6107619411) (lf 6107619411)) (lf 3211529)) (node (node (lf 101715631349911) (lf 963853889986805784) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 1144026463994675276) (lf 12416639129) (lf 12416639129)) (node (lf 12691900407449987481624) (lf 6124994653782087483412) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 6644097059) (lf 117654589980700) (lf 6644097059) (lf 6644097059)) (node (lf 11953940565911115702276) (lf 1103475376321282056) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029808365607) (lf 855785095410728998) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695889) (lf 963869285364187188) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 9371954890327439704108) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 134701583679530) (lf 114912724082829) (lf 114912724082829)) (lf 8121147479)) (node (node (lf 954846693886673028) (lf 819738698689249304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550856883) (lf 98964100399156) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 828753600028393480) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195157)) (node (node (lf 7969822190145161576584) (lf 83570937692184) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 483381) (lf 1008922871609426004) (lf 483381) (lf 483381)) (node (lf 1558295504352788506) (lf 7969741118750436147220) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 83571944226840) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 7517011996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893165251) (lf 134699570413580) (lf 13893165251) (lf 13893165251)) (node (lf 130857723248842) (lf 972874282844225584) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 7822257255745224917044) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 134706147819630) (lf 6376005711) (lf 6376005711)) (lf 2105589)) (node (node (lf 100615985504407) (lf 774702705502683160) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (lf 3211553)) (node (node (lf 18143888236565) (lf 819754091852234780) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 9371927891819419615318) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 972858889681436692) (lf 69825498701915) (lf 69825498701915)) (lf 3277145))) (node (node (node (lf 1122437) (lf 116553869918215) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 810742497637990444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027366537) (lf 134702523695130) (lf 14027366537) (lf 14027366537)) (node (lf 13503584177088541343790) (lf 972891881070067792) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1812111379) (lf 963886877550231636) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 9371864822732938641460) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 1103512765085892696) (lf 62128917192781) (lf 62128917192781)) (lf 140754603131070)) (node (node (lf 48930482233367) (lf 7822338305145354944536) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 963872581684478010) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270018969750) (lf 5682272791614206427148) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3309867)) (node (node (lf 6375596059) (lf 100062269456412) (lf 6375596059) (lf 6375596059)) (node (lf 17248542897) (lf 1008926171352268890) (lf 17248542897) (lf 17248542897)) (node (lf 53332690018337) (lf 891813891356016662) (lf 53332690018337) (lf 53332690018337)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 1144026463994478620) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 8053981284) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 747685505382268960) (lf 6913040483) (lf 6913040483))) (node (node (lf 112161729912964) (lf 1008900883591462956) (lf 112161729912964) (lf 112161729912964)) (node (lf 1515697) (lf 954857687056285740) (lf 1515697) (lf 1515697)) (node (lf 14698537163) (lf 1103478676869480486) (lf 14698537163) (lf 14698537163)) (lf 2023651)) (node (node (lf 46732801122309) (lf 123154362843232) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 981883682867068980) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 7231799291609604079624) (lf 14295916739) (lf 14295916739)) (lf 3326217)) (node (node (lf 119309428007063) (lf 8265123213309972791320) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622745) (lf 8043744303011894837332) (lf 12416622745) (lf 12416622745)) (node (lf 15101272279) (lf 828747003763834900) (lf 15101272279) (lf 15101272279)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 9059926027) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 1008926169741606940) (lf 15235063971) (lf 15235063971)) (node (lf 14295867589) (lf 1103489669972656136) (lf 14295867589) (lf 14295867589)) (node (lf 13208400242012121219142) (lf 936849888703545382) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433759) (lf 1008905279020367883) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 94566053888044) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 1103490772168654896) (lf 121510062301325) (lf 121510062301325)) (lf 8523800631)) (node (node (lf 954862087250813060) (lf 963853888912588824) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12550824083) (lf 1144013269855305780) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 828755799051681800) (lf 119311307530389) (lf 119311307530389)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 819749693805658140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434205) (lf 116555749556308) (lf 434205) (lf 434205)) (node (lf 120960977617050) (lf 7969786154746709934100) (lf 120960977617050) (lf 120960977617050)) (lf 3375445))) (node (node (node (lf 319495) (lf 1143997877296545816) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 8053899292) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382981) (lf 1103472078591655956) (lf 14027382981) (lf 14027382981)) (node (lf 130857051963562) (lf 909834889216999492) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10805715085) (lf 1144014369970962486) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 837768493448773684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 134702925856830) (lf 7449731147) (lf 7449731147)) (lf 2007261)) (node (node (lf 118209782145171) (lf 7527082313574408159256) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579116744491030) (lf 1144014369366769718) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 1946378261) (lf 963869282075574300) (lf 1946378261) (lf 1946378261)) (node (lf 12819292319) (lf 1008923972329013334) (lf 12819292319) (lf 12819292319)) (node (lf 69825498701903) (lf 828750302432985110) (lf 69825498701903) (lf 69825498701903)) (lf 3440987))) (node (node (node (lf 1253513) (lf 123151744991239) (lf 1253513) (lf 1253513)) (node (lf 11879637157) (lf 9371756731943835041836) (lf 11879637157) (lf 11879637157)) (node (lf 1777873) (lf 1103478676466827296) (lf 1777873) (lf 1777873)) (node (lf 62129856716849) (lf 1071975470918910040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 116557293158484) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 954862083760619572) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771728) (lf 6051162634893771505672) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105569)) (node (node (lf 48929945329673) (lf 9371864807339775852568) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322647) (lf 1144016568390123578) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 828750301761896460) (lf 66526426882133) (lf 66526426882133)) (lf 3309873)) (node (node (lf 10805829787) (lf 954865381221548060) (lf 10805829787) (lf 10805829787)) (node (lf 17248428193) (lf 1144034160576069722) (lf 17248428193) (lf 17248428193)) (node (lf 1585320401457315872) (lf 1071957876451164182) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 102261426962460) (lf 12819095703) (lf 12819095703)) (node (lf 140749837828256) (lf 1144034160576233562) (lf 140749837828256) (lf 140749837828256)) (node (lf 123709890896033) (lf 891795195900248086) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155085) (lf 6711115787) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 837764095536480300) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 134700912590880) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 1071975465952723032) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 117656804687958) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8043744285419708792884) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 6124985639985762959368) (lf 123709085556881) (lf 123709085556881)) (lf 3260675)) (node (node (lf 10330573015638421454856) (lf 954846690732048408) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076626847213796245654) (lf 963882477960216652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 936849886958714892) (lf 66526963769429) (lf 66526963769429)) (lf 3162431))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 116555078336540) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 139646433427558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 101165807943712) (lf 1859747) (lf 1859747))) (node (node (lf 385055) (lf 94567060668460) (lf 385055) (lf 385055)) (node (lf 10994466657705893576714) (lf 981879284283686956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 1103496269055787046) (lf 44535388921869) (lf 44535388921869)) (lf 1728691)) (node (node (lf 117108257235091) (lf 9060614244) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 1008905280631341108) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 8781325793804024987656) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 119309428007061) (lf 1008889887468552216) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911276699) (lf 963886876543598676) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 6125057704176870785044) (lf 14564368537) (lf 14564368537)) (lf 3162443))) (node (node (node (lf 11074084997) (lf 774702707851493400) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 1144034160575987740) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 134699301978120) (lf 1630279) (lf 1630279)) (node (lf 15906660555) (lf 891803991993270310) (lf 15906660555) (lf 15906660555))) (node (node (lf 1140957193) (lf 98963563118603) (lf 1140957193) (lf 1140957193)) (node (lf 3288702989) (lf 6863008549512073887796) (lf 3288702989) (lf 3288702989)) (node (lf 8707800064226900869260) (lf 134702926594110) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783927)) (node (node (lf 47832447049751) (lf 83570400133144) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 954863183406465078) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406036) (lf 101164197330952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522841)) (node (node (lf 120407194820755) (lf 981879282806915100) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705567) (lf 116556286525524) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853205) (lf 972878684514615316) (lf 14832853205) (lf 14832853205)) (lf 3539285))) (node (node (node (lf 1630343) (lf 98965106622492) (lf 1630343) (lf 1630343)) (node (lf 810742502000967812) (lf 6715425585324827770924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712327) (lf 1103496267847827476) (lf 1712327) (lf 1712327)) (node (lf 69826572574823) (lf 936857586492899398) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940553) (lf 102263641899066) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 7822338320538517733428) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 1103512763743715396) (lf 14027448519) (lf 14027448519)) (lf 1720444884563640414)) (node (node (lf 7896026205551489900678) (lf 810731502655930392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 7896161328929044070458) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 7231790286609372577804) (lf 119311441649815) (lf 119311441649815)) (lf 3227943)) (node (node (lf 1302559) (lf 98963563118620) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 1144031961552830550) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424664186958) (lf 828753600967917590) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 963882476215304220) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 123152819339360) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430691536) (lf 828753601236353050) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 81000834017446539126980612) (lf 8053293067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368201) (lf 918828890037256236) (lf 1368201) (lf 1368201)) (node (lf 12175256455500821782538) (lf 134702523777060) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 811059)) (node (node (lf 1220629) (lf 1144031962157006934) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 963869283820683316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 666607517949919240) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 101715094462613) (lf 8043744270026546003992) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 981896877006602316) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438565912) (lf 972854491634925580) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2885984291) (lf 981902372551442460) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565911115702338) (lf 1103469878763061256) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1603336999258325028) (lf 972867685774458916) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187975) (lf 837768490630152203) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 1008900881376870444) (lf 11611234467) (lf 11611234467)) (node (lf 1495239061920055308) (lf 134702523826218) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023543)) (node (node (lf 117110136316053) (lf 139647037456504) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 98964100382772) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 720650713478463496) (lf 48933972369429) (lf 48933972369429)) (lf 3260687)) (node (node (lf 7969714099905612644488) (lf 1143997876692353048) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466155454618) (lf 981901275053113428) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909840411) (lf 7969732111551181389844) (lf 52232909840411) (lf 52232909840411)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 954846692946640920) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 123153356161052) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504384708614) (lf 1103475376589717516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040878251) (lf 101166479032362) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731785) (lf 837769595309211702) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 819754095073476660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 134704134553680) (lf 1695823) (lf 1695823)) (lf 25233924214)) (node (node (lf 84023517546408279781031942) (lf 7822194189957278826520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296319124) (lf 963870382527004726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761367) (lf 7969930263337716285448) (lf 1761367) (lf 1761367)) (lf 3293467)) (node (node (lf 119859250970779) (lf 94565516541980) (lf 119859250970779) (lf 119859250970779)) (node (lf 11732696719070832476190) (lf 981902373356781654) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 7969885233938512265236) (lf 14832804045) (lf 14832804045)) (lf 3490135))) (node (node (node (lf 1188959098322862084) (lf 102263641554972) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10846928735012479320070) (lf 7896017206044386557996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630345) (lf 134702523662358) (lf 1630345) (lf 1630345)) (node (lf 69826572574767) (lf 936859785516154954) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252833928) (lf 112159246549068) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 918833286875807796) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1103512763877933126) (lf 16040714439) (lf 16040714439)) (lf 140204310388927)) (node (node (lf 13745439023113) (lf 7822257240352062128152) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 954865383637680186) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 7969660049559096819724) (lf 972895731106496662) (lf 972895731106496662)) (lf 3162411)) (node (node (lf 6375612447) (lf 954863182198259740) (lf 6375612447) (lf 6375612447)) (node (lf 12819308705) (lf 1008926170010091610) (lf 12819308705) (lf 12819308705)) (node (lf 105785658223678075989245982) (lf 7305703369191469744150) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 112157031759900) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1144037459111051360) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214162190496) (lf 972862188216320026) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 112159850864772) (lf 819749699241558060) (lf 112159850864772) (lf 112159850864772)) (node (lf 1515685) (lf 954857685714108460) (lf 1515685) (lf 1515685)) (node (lf 13758980291) (lf 1103500666968145956) (lf 13758980291) (lf 13758980291)) (lf 2007267)) (node (node (lf 46731190542357) (lf 119855828107354) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 981883681524891700) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 6124994647185017716744) (lf 5839151123) (lf 5839151123)) (lf 3227913)) (node (node (lf 119307817394327) (lf 963853890657894424) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416639129) (lf 1144026463994691660) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509781) (lf 828744804740546580) (lf 123709622509781) (lf 123709622509781)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 117655261069340) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 1103478674856214536) (lf 13758931139) (lf 13758931139)) (node (lf 56631493189671) (lf 882806693175001126) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302663) (lf 981883683873701940) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 94565517000748) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 112713566560397) (lf 134702523875376) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447)) (node (node (lf 954862087250813074) (lf 837753097467166744) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282388643) (lf 1144013269855158324) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 7305658325498614562824) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227925)) (node (node (lf 7969822190145161560200) (lf 1143997876692451352) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483373) (lf 1008922872280514644) (lf 483373) (lf 483373)) (node (lf 121510733373595) (lf 747678908312502292) (lf 121510733373595) (lf 121510733373595)) (lf 3260753))) (node (node (node (lf 1105927) (lf 83571944243224) (lf 1105927) (lf 1105927)) (node (lf 10773348927598900822020) (lf 8053882908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430036163) (lf 1103512759985618956) (lf 14430036163) (lf 14430036163)) (node (lf 130857723248810) (lf 891817192172601406) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5436088337) (lf 100064618659894) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 7896044232040197341236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1103489673596534846) (lf 7449747535) (lf 7449747535)) (lf 2105581)) (node (node (lf 118208171548823) (lf 774702706844860440) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307680295) (lf 1008906378800791606) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 5682263784414951669772) (lf 52232641470535) (lf 52232641470535)) (lf 3244321)) (node (node (lf 18143888236557) (lf 837768490630152220) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 1008923970986836054) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001999) (lf 828747003898052630) (lf 53332690001999) (lf 53332690001999)) (lf 3342681))) (node (node (node (lf 10268844169) (lf 116557292929052) (lf 10268844169) (lf 10268844169)) (node (lf 12282290339) (lf 810742497772208172) (lf 12282290339) (lf 12282290339)) (node (lf 1777861) (lf 134700509937690) (lf 1777861) (lf 1777861)) (node (lf 13503584176538181550126) (lf 114361558089808) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 1008922873824018516) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 7896161325630509187124) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192721) (lf 134706147213406) (lf 62128917192721) (lf 62128917192721)) (lf 140754603065534)) (node (node (lf 48929945346057) (lf 918817893578801176) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 102262635266106) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 828744804203675660) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178801)) (node (node (lf 4228112407) (lf 100062403674140) (lf 4228112407) (lf 4228112407)) (node (lf 17248542881) (lf 119853613351002) (lf 17248542881) (lf 17248542881)) (node (lf 53332689952801) (lf 936849887629803542) (lf 53332689952801) (lf 53332689952801)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 15100813471) (lf 963886874261880860) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 139646433362020) (lf 14161600707) (lf 14161600707)) (node (lf 6778806307) (lf 882806692772347936) (lf 6778806307) (lf 6778806307))) (node (node (lf 253969) (lf 94567060504620) (lf 253969) (lf 253969)) (node (lf 1450121) (lf 9371900847131911159852) (lf 1450121) (lf 1450121)) (node (lf 14698504387) (lf 134702523793446) (lf 14698504387) (lf 14698504387)) (lf 2023635)) (node (node (lf 83417800140907063963435012) (lf 123154362925152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 9371927873127721943092) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 88520954912905) (lf 981868289704280088) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515673) (lf 8265105231896812109908) (lf 1515673) (lf 1515673)) (node (lf 123709622509721) (lf 6125039689778361270292) (lf 123709622509721) (lf 123709622509721)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 98965106622475) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 119853479051292) (lf 11476983971) (lf 11476983971)) (node (lf 13758931077) (lf 1103490769484300296) (lf 13758931077) (lf 13758931077)) (node (lf 13208400242012121219110) (lf 972878685722574886) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695903) (lf 98965107015732) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 1144008871808647212) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1103496269726875696) (lf 121509793800333) (lf 121509793800333)) (lf 7986798679)) (node (node (lf 1237015) (lf 981868287690506264) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 918834387595395126) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 882806691161735176) (lf 121510599237781) (lf 121510599237781)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 837764092583575580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 368669) (lf 116556286427220) (lf 368669) (lf 368669)) (node (lf 120960977551514) (lf 882806691967041556) (lf 120960977551514) (lf 120960977551514)) (lf 3391829))) (node (node (node (lf 581639) (lf 94560953008135) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 139646433280028) (lf 12148121765) (lf 12148121765)) (node (lf 14564253893) (lf 1103473178103300116) (lf 14564253893) (lf 14564253893)) (node (lf 1941709) (lf 936856486981271620) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 954865384644313146) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 837768493582991412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 1103512763341062206) (lf 6375989319) (lf 6375989319)) (lf 1941725)) (node (node (lf 118209782210711) (lf 7822230218754297856024) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 100063612026934) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 6272559594774731063308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227941)) (node (node (lf 18143888187405) (lf 981883680853491740) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 9371954913417183887446) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701855) (lf 7969714098252183502870) (lf 69825498701855) (lf 69825498701855)) (lf 3162463))) (node (node (node (lf 106507) (lf 123154362794012) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 819749698234925100) (lf 12416508069) (lf 12416508069)) (node (lf 14564335753) (lf 134702523744288) (lf 14564335753) (lf 14564335753)) (node (lf 202317723713616) (lf 130854232637534) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013707411) (lf 116557293224020) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 954862083894837300) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 6272523563778688778248) (lf 14027448525) (lf 14027448525)) (lf 3162371)) (node (node (lf 48930482233353) (lf 7896161310237346398232) (lf 48930482233353) (lf 48930482233353)) (node (lf 135801968320663) (lf 7896161338824648720460) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 828753600296828940) (lf 48934106603545) (lf 48934106603545)) (lf 3375413)) (node (node (lf 10805829783) (lf 963872580610506780) (lf 10805829783) (lf 10805829783)) (node (lf 104465954111648) (lf 119854284456026) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401457250336) (lf 855766398881218582) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408231))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 855771900802187414) (lf 102262098051100) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1597507) (lf 123152148234336) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 936831192174034966) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42334217805837) (lf 9060532252) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450151) (lf 837764096207568940) (lf 1450151) (lf 1450151)) (node (lf 50032947060803) (lf 1103473179177041956) (lf 50032947060803) (lf 50032947060803)) (lf 974931)) (node (node (lf 12013756563) (lf 117656804704342) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 8265105214304626065460) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 828743704423596040) (lf 15101206673) (lf 15101206673)) (lf 3318163)) (node (node (lf 10330573015638421438472) (lf 954846691403137048) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653869361651826838) (lf 963882478497087564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 972878683977744396) (lf 53332287332377) (lf 53332287332377)) (lf 3211583))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1008894837821472912) (lf 116555749425180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 1103458883646619656) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 891800693458386976) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647199) (lf 94566053412875) (lf 647199) (lf 647199)) (node (lf 10994520702000933650442) (lf 981879284820557868) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 42336231399437) (lf 1103500667102363686) (lf 42336231399437) (lf 42336231399437)) (lf 1108019663920054450)) (node (node (lf 117110136283283) (lf 9060679780) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 9371954894725486215220) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 5903651732698609958920) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 119307817394313) (lf 9371954879332323426328) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 9371909876321398472788) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 6493992585651732906004) (lf 15101272217) (lf 15101272217)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 810731504870522904) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 123152013983772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 1103512759717183496) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906660523) (lf 972868785286086694) (lf 15906660523) (lf 15906660523))) (node (node (lf 2214731789) (lf 98965107179572) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 7822239241346715402292) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 134703329247300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577650871)) (node (node (lf 84022336846697872777953286) (lf 83570937004056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 954863184614424630) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 7969885227341442498568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195163)) (node (node (lf 120409073901723) (lf 1008900880973791260) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672815) (lf 1144030862041284692) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 101165002637332) (lf 14832853197) (lf 14832853197)) (lf 3359063))) (node (node (node (lf 1122313) (lf 98959536390155) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 14027382921) (lf 1103500665894404116) (lf 14027382921) (lf 14027382921)) (node (lf 62129856897103) (lf 972886383511928902) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879587985) (lf 102263641915450) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 7896125296833490157620) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1103492972668338246) (lf 16040730831) (lf 16040730831)) (lf 1720444884563640382)) (node (node (lf 7896026205551422750854) (lf 810731503327019032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 8265096210403906191418) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 7305577262904345001996) (lf 135804250415255) (lf 135804250415255)) (lf 3260711)) (node (node (lf 2214846491) (lf 98964099989532) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866551) (lf 117655798153302) (lf 140200551866551) (lf 140200551866551)) (node (lf 105784551419033653416149022) (lf 7305658333195195957270) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375457)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 53328528777233) (lf 981896874993221660) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570617411) (lf 123153356210272) (lf 5570617411) (lf 5570617411)) (node (lf 1013430876934635680) (lf 972878684917268506) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 112711552868493) (lf 139647037456412) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589989) (lf 9371864818334892130348) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 1103489671851704356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 679987)) (node (node (lf 46730922074131) (lf 1144031961552699403) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124826914795126800) (lf 963869284357554228) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 5682272789415183171592) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 119307280507029) (lf 8265105198911463276568) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974297) (lf 9371954907919625748556) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691900403601495457816) (lf 5903633724897170210836) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 1008923970718318620) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 1103472077786349576) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 195719848296484) (lf 828755801064947750) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302673) (lf 918833289090400308) (lf 1302673) (lf 1302673)) (node (lf 12550774955) (lf 1008900882047959084) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 1103489672254357546) (lf 114912724082885) (lf 114912724082885)) (lf 8523817079)) (node (node (lf 117110136283269) (lf 774702701744455704) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 1144013269855141940) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 6272631650169745866760) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 7969822190145161576596) (lf 83570937610264) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104466155389082) (lf 9371927890719907987540) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558297154224275530) (lf 828753600833699860) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178833))) (node (node (node (lf 13221666949) (lf 963853892201398296) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1144037459110920220) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511622) (lf 1103478675124649996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040681643) (lf 972878686393663536) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 9371765743541136310324) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 134704671424600) (lf 5436465227) (lf 5436465227)) (lf 206716307161176)) (node (node (lf 100615582834835) (lf 7895981166252251250712) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 963870382661222454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775721031) (lf 972852292611670024) (lf 52232775721031) (lf 52232775721031)) (lf 3326235)) (node (node (lf 119859250946194) (lf 94566053412892) (lf 119859250946194) (lf 119859250946194)) (node (lf 96114251522628260181950494) (lf 981902374027870294) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008927827197329612) (lf 891794096388620308) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3178841))) (node (node (node (lf 1188963496369373188) (lf 102258473926667) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 8043591158634331406380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335813) (lf 1103500666028621846) (lf 14564335813) (lf 14564335813)) (node (lf 69826438291535) (lf 972888582535184458) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 112159246565452) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 918833287546896436) (lf 4228243495) (lf 4228243495)) (node (lf 1071971074416656582) (lf 134703731163210) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 140754603131118)) (node (node (lf 48929945346069) (lf 7896044216647034552344) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 9371900854828492554298) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 666609716973174796) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195179)) (node (node (lf 2080595991) (lf 963870381587218460) (lf 2080595991) (lf 2080595991)) (node (lf 17248542905) (lf 1008926170144309338) (lf 17248542905) (lf 17248542905)) (node (lf 1843297) (lf 7969786155846221561878) (lf 1843297) (lf 1843297)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 112157702848540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 1144037459111116896) (lf 14161584323) (lf 14161584323)) (node (lf 9445746396616225063072) (lf 828753601639006240) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 918828891648401540) (lf 954857688062918700) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351817) (lf 954857685848326188) (lf 1351817) (lf 1351817)) (node (lf 14698520779) (lf 134701181026340) (lf 14698520779) (lf 14698520779)) (lf 2007251)) (node (node (lf 46732801155093) (lf 1144034161180262490) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450159) (lf 981883681659109428) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 828744803935240200) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 101715094462601) (lf 963853891194765336) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515701) (lf 112158240014412) (lf 1515701) (lf 1515701)) (node (lf 14564384981) (lf 7969669061156398088212) (lf 14564384981) (lf 14564384981)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 117655797940252) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 134702523547656) (lf 14295802051) (lf 14295802051)) (node (lf 65428391780423) (lf 891813892429758502) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433735) (lf 1008905279020367879) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 94566053871660) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1103486374122078256) (lf 121509793849485) (lf 121509793849485)) (lf 8523800679)) (node (node (lf 7822230218758660702340) (lf 918817891967795224) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 98964100481076) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 747672311242735624) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391)) (node (node (lf 1269787) (lf 1143997876692516888) (lf 1269787) (lf 1269787)) (node (lf 483357) (lf 1008922872817385556) (lf 483357) (lf 483357)) (node (lf 120410684874907) (lf 828755799856988180) (lf 120410684874907) (lf 120410684874907)) (lf 3293521))) (node (node (node (lf 73735) (lf 83571944325144) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 139646433263644) (lf 11611185315) (lf 11611185315)) (node (lf 14430101703) (lf 1103464382010146836) (lf 14430101703) (lf 14430101703)) (node (lf 130857723052202) (lf 936853188446388286) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5436219409) (lf 100064618741814) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 8043618184630142189620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 1103490773108179006) (lf 5302214727) (lf 5302214727)) (lf 2105565)) (node (node (lf 118209782161559) (lf 9371720692151699734552) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 1008906380142968886) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470487) (lf 5903624713299868942348) (lf 52232641470487) (lf 52232641470487)) (lf 3277089)) (node (node (lf 2214830107) (lf 918833285130780700) (lf 2214830107) (lf 2214830107)) (node (lf 17114325179) (lf 1008923971121053782) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 7010456384819777716246) (lf 69825498701911) (lf 69825498701911)) (lf 3359067))) (node (node (node (lf 10268844169) (lf 116553869918219) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 810742498443296812) (lf 12282355879) (lf 12282355879)) (node (lf 14564237449) (lf 1103472079396962336) (lf 14564237449) (lf 14564237449)) (node (lf 17114718415) (lf 1071971072872398928) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570224147) (lf 116557293060180) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 8043735278220454035508) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 5460866824533992112136) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17249067233)) (node (node (lf 18143619751945) (lf 918817894384107544) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 1144016568390025274) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 7969669056758351577100) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 6375596055) (lf 1144014369366392860) (lf 6375596055) (lf 6375596055)) (node (lf 12416589985) (lf 119854284439642) (lf 12416589985) (lf 12416589985)) (node (lf 53332287299617) (lf 972878684648833046) (lf 53332287299617) (lf 53332287299617)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 10805780625) (lf 981901273039798300) (lf 10805780625) (lf 10805780625)) (node (lf 15235342531) (lf 139646433427556) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 891813892027105312) (lf 6913024067) (lf 6913024067))) (node (node (lf 385041) (lf 94567060521004) (lf 385041) (lf 385041)) (node (lf 1515657) (lf 8265105209906579554348) (lf 1515657) (lf 1515657)) (node (lf 981897982156300482) (lf 1103486373450989606) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023603)) (node (node (lf 83418980732527781374738436) (lf 123154362990688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450129) (lf 1008905279289163828) (lf 1450129) (lf 1450129)) (node (lf 14698602707) (lf 7674521149379438624776) (lf 14698602707) (lf 14698602707)) (lf 3195149)) (node (node (lf 101715631349909) (lf 9371927857734559154200) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 963886875201421396) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 828750302298767380) (lf 14564384921) (lf 14564384921)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 123154362793995) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 119853613269020) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 1103492968507588616) (lf 14295801989) (lf 14295801989)) (node (lf 13208400238163494748198) (lf 101166210596902) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695919) (lf 98962757812235) (lf 1695919) (lf 1695919)) (node (lf 3020251149) (lf 94566053969964) (lf 3020251149) (lf 3020251149)) (node (lf 130305886822541) (lf 1103500667773452336) (lf 130305886822541) (lf 130305886822541)) (lf 7986798647)) (node (node (lf 30238247673875) (lf 1008889885857382424) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187621) (lf 7896161326730020814902) (lf 3557187621) (lf 3557187621)) (node (lf 119311307415701) (lf 891813890416492552) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 85232590957989897477251082) (lf 918828887084204060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 1144030862041186388) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 891813891221798932) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424597))) (node (node (node (lf 1122439) (lf 94567060045852) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 8053981212) (lf 11611185285) (lf 11611185285)) (node (lf 1630405) (lf 1103478675661520916) (lf 1630405) (lf 1630405)) (node (lf 1941677) (lf 972885284000301124) (lf 1941677) (lf 1941677))) (node (node (lf 14026940557) (lf 963872583899070522) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 837768494254080052) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1103490773510832196) (lf 7449731143) (lf 7449731143)) (lf 140753864851676)) (node (node (lf 6715326495144419672198) (lf 7896017195049270280216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 1144014369366786102) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 6493920523659648335884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309861)) (node (node (lf 2214830101) (lf 1008905279020367900) (lf 2214830101) (lf 2214830101)) (node (lf 17114325167) (lf 117655798054998) (lf 17114325167) (lf 17114325167)) (node (lf 52232909938767) (lf 720658410059857942) (lf 52232909938767) (lf 52232909938767)) (lf 3244383))) (node (node (node (lf 221195) (lf 123151744991243) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 9371765739143089799212) (lf 11208532105) (lf 11208532105)) (node (lf 1712265) (lf 1103490771094913056) (lf 1712265) (lf 1712265)) (node (lf 202317723713584) (lf 972881979425620030) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161191059) (lf 1144030862645379156) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 954862084565925940) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 6493884492663606050824) (lf 15101206735) (lf 15101206735)) (lf 3187075)) (node (node (lf 84628054144109948558278664) (lf 8043735262827291246616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7010591510958326464662) (lf 954875277900152908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 7674638245168773726220) (lf 66526963769431) (lf 66526963769431)) (lf 3391797)) (node (node (lf 12819112095) (lf 981886979388424220) (lf 12819112095) (lf 12819112095)) (node (lf 140750240546992) (lf 119854821326938) (lf 140750240546992) (lf 140750240546992)) (node (lf 12986944728738332016672) (lf 882787996645490710) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p30540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6243b34fb58bee3ed27f6c62300593fae03081fd0322057a79fc2e501a60c2a3b7cf3f0edd3fa633084c09eff07c402d83591efd01c606780709f171ddc18545df8bc2177c7c583ce88b3019422c4fe78cbe0b623c5c7e30f153f9636b83fe8f571e343d54fe381e205ac0a34fe18052110a7efc06303fa0dac0af4f5d83fa0302396cf5d054d09be02d826e81571cb40554fdd8f5e13da7edc5a70c2d3f6607584e501813f5e07180c09fab19ec27c4fd38f321c427e8c19307113f3e18b80c09f9b0e541c04fcb81be02627e4c0df01253f1e33d83108e5302ac3d387289f8b3de410c4fc3881a123a138c27101553c461748f109f8303ac7de4fbf8f361e9e41487a69f7b0bd40604fbb80fe0bbc393c05701561c9c413871100da00147894fb981ce089a7ccc04b01293ce637185ec8f3b02ac79c81488e5702ac393872b104e205c388879d1f3211227dbc37707d13ed60388fb39eb608627d8c1f100fe3ec23b4c3590ed13ec607a83591ea93ebe28180c09f5b00bc0464fab9eb21dc27a2c4cf00ae3d127d4c0ab0e4e209c3d784f89f4f015c003806a8e631cc40554f9b80ae3e6a7d2c04b01253e8e02b817102913e1e2fa8f869f433d643d94f9f8412100a7cec72701551c5638a88170ef20c427cdc0ab0e4e209c388806c9e273c4c1374f8b9f1602aa7ccc00700d9205641588150d213e3e02b8f8e9f2f3d643bc4f9582e23e4e0668f9180ae01c27c7c03300d13e360b880cd05c61da27a0c0571e613cde02b803500d53c862fa84fa8ed3015c79b87e30ed209b400880051e413cde02b87190e7e3d02138cf3704e13e2e3968789900a1e22792c01701563c9438047738fc61dca3a6c1f100fe1d323cac8170f291e8e3c687a28e9b0f2c0dd878b0fc61d32799cf3301553e2639480aa9e4f0e840558f2703753aae0558eab09ed3e1e05584fb1d573aac3934f859eb6084a7c1c057018a02240358f819eb21c827bfc0f5028d3df628985d10b613dee2e88c0a854702041514f798e761d527bbc7b90f1a1c927a8c0dd059e3d427bac50f0b123c12385c70b0f853b7676e85fa9ee71abc3664f7190621f6641587d8903b207c40e472f8e5e02aa3e6c7cd0fde20da3dec82b0f793dbe1c883fe9edb09ec1c04f6b8d72175c3744f69880a3d9e06d8f08905b20bc4168efe8e671ccc41487129e773cec1f44f6581d23d8e27380c094a303645284f61815e3c227afc061040a0da40af4f5d81563c943b7476d904e1db23b2c8170ec93d6e3aa8f59902e1c527abc17104253d5602c80ab1e720532796c0bd07d11bfe152876d0dfe3cb238fc8290e3d3d4e74a87f09e3318ac3488f190fe13d4602480929e9f20a43b74f379e6e1d927a3c05b1e8d3cce39388270e39294602080928ec3272c4f1824f14a11c1e3b087690dfe1c1c38887a11e653d3639580aa9e673ccc0364f4b902e1e727a4c7690fc61e827a3c22f04dd3d16206844a9e8710342ad84509e8301a40018146861f0c3c0554f3f90521dda79ec4e301813cee0ff84049e6b3cd4055473b902e1cea79cc73b1e6f205c3954f358e5a3b040a3430f8e5e0c3c3bdc7070ef53cce003844a8e6f209c39b4f3180d23c2e0558f0b0e211d2e402874a9d933b241854f1d9e3a1d82797c1ef028d3cb63ba830a9e57209c3b0474790521d1a3ccc8270f313ca60558f278e8e3c9641487289e47034c10980ab1e161d423b3c0f902bd1cf639e88050ecd3c860a380691e3f1cdc78ec8270e213c6e41487329e3320bc4094f1781a63c3278ac7070ed13c4e3b480ab0e0e1cba788c22f04d93c3e08081d09e1b0c2c05587751e17209c3934f09808e024a407c0b107d11c26384880e9d2f1abc38786e68f071abc74b470d8d5210ec2e6854284831c343c1423f847e09043534f07876e2722782c5350f861b3c385c70b10451c3e387882c9e0708342fd407780ee087c0d94f0182ae0e1277fc6af0dd11dfe415877e9dfb1aac77e470f8e1e20643674efd86560d3277dc6af0d9d3be611d802c9def17ec28687eb1deb1efc29a4ef38d761ba23c0c82f0f013bc60a1835c8f7f207c3df4eef81d210123a1c70b0e853bb63dd87d7905e1f5a775c7d7105e2062774c7bb0f8f20bc3e34ee78d8216040a1855e9dcb0bfc15a4ee3885e005c3c888270df93b86372867d105a20bc4044edf8d9617e476ec81d103e1faa76dc50d0a653b6611c823707613b5e1eb83ac9da71b5c2e48ed29dab1b5c2e58ed3844e07fc1ff4ed1868e03f40984573883615ca767c6ab072e0d2a766c1891d9703e40984ec98ec2209c3ba4785904e1e12763c6f90dbd3b1605980bd044d3b0e3cf8ec1900a1cf275fc32d06953af605c802c847708e411d86a69d771a6c350856e9ba7374c6cc85531b9d3ae62e985fc9d6f03840fe8191044d1f7641387dc9d6b0624759c0f902653ac62e584ca9d5f198436f4ead89ee1e64755c8270f5d3aa617d86788ae713a424f456d8ae61a742b64ea78c16181436f4ea588b615b2751c4e3093d08f611e82b49d431b343158e9f90361fce41587f29d3b1a5c74dc6610b961b7a74cc4ff0a0e030274bc6cd0dce206474ac82f10593a4e35985830d9d3a4608481ca976b3a445da857b17b13a462bf858517453a3e35a86ce9d1b146c28e802c9d1708f417e82789d131744743c5130b5d) (ReplayFast.packedGroup 6 0x43be2f784f6a01700f480550ed85fe0302875c65d0ca943a6067806aa1cf1c5c03550e58a621632399c5310e6601aa871c0f101ea3552399c733023d40de81b806aa1c31c04389479d80b21e7286fc0510059437637b86eea1b70c74330808f05b11dbe170830b0ede0a8a86cc2e1045a0ae415250d78aca4356100810102cd434e06e8096a1a30f4419983aaa19f169c30850cd85f20fa2865ce950dc9432611185c90c213bde2bc8ef6a18f186c31550c58a1a15e429a47f18c7a1f8c3f847bf8a1a1efa78cc61b1e311efe2bc8f6b0a6a1efc41950c386321012860c399217f09741a550bd825a0e641a650bb8b92150a85cc51f0b7504ee07d81c8826b04ec00d8134a16f146438650b58a32150a859c0df0a1142c62e985faa15f171428c8544a15b1ef43f986290d1614ca855c5190a9142a61cc8350a14f1b1c1c150a58a2e151a851c39d0369428637d860ca13f01ec0da509d8a2e151284dc6c702ae0e0a84cc6fb0d561b7a84bc2af076142562e39088a1271fa42fc47eba0e61faa77ac50f1dea1f6a848c75b0f61423e40d86cea11b14642dc508b8d261b7a844c4970b71421e2d0860ca10b0abc32a50838cc61bba840c2af075541fe041807d20f141f61eb86f2a0f70c641ff507989e612aa7cfc3091f3d41de7be90758fb641ce40e86cea0e31bec36f506f8a1e16ca709c05b0f423d2c78a8f4d001a09ba6fec0db018137662e385be879f0e841e74dd79bae07bc6fe4dd79bb2375c0fb8e129bb307d40f881f91bb137f60f981f11bf941b638f879a9aff034406280cf1afd41ae22590699fa601b240bc0590ab6205c761814ca0cf07740445065806a418e067806ca0c300d4225905f9fa601aa82ec04101293fae0808feaa0b7147c2dc5059840204040e446158b4e183e30a86d70c1d415e1ca8166a0ab07d41ac81469f57033c174822f1f55414e28f85c30b71414607d875d83f60722381c0cb007612a404642558392073408485b882431cd43ae870304aa04827f6c6251fd9107e1fb80e71ece011c16882cf012a409c2e686a907f5107620f841d0d4d413e3d184489e4f02041758f268e5b020417583a10e5941367a782a6a0973d2413743fb87f61b7a824c5d10429411e1158f8f1e3b3c74136504586560d2a821c4d30f4941060308205018140fe361903d8dee1bca81dc02f095201ac81ccf81011540de38d87b909f540d632e8658a06719dc3774f5d80c23d72818c0c5005e01aa817c2ed1e9940b62e686dea0570f54060502986322942813c133027603f41a550258b2e145c386502388121122810c0f902cd3fc610280611fe110a61bd83730d4d09562148254a03f3e447d084f6a03b3d6c10a501b805e07540f38068a03312a404550178e2201b280ac73d04e5005e760801685a70b4c36f44bb81be12ec04a47158e2a01b2809c7151f213de62f98551042a3de40a450118ab60532807c3070cf1403636a8404a01714c408f46738fc219ca209c41308b13eae15d802f1f5540262a68458a00f0e7c0dd500584760992801c03300d9400678a87191f213f7e17082b91fbd3ffe204844a9ffb08147fdc0f902bd3fe632e86de9fef009c081834d04c93fd67ac806a9fe71c447c84fe39eb23e427efc22d00663eae1528fab00d53f660f381d302ee00c403446ff81020ae411686fe9fab3c7c0354fc38832105c3534fb583e61e927d8c6f70d861bba7d6c0cf05c200cc15c822d054a3d0c3b84fa387ea1b7a7cec38702c13e360b88f2e9f0705a47c843878d8e0e021bfc37f0d3e0e1a7a4cf4908953d0e7ac806c80e3015c0384f3980ae3ed237fc2e10dfd3c4e02d8f1284e3016c1384f2181ae3f52383c05d0e0d20be06884f69057134c790482981063f0a413c4e11e71207e1778fb0902f13647a1481380fa3e0a408c1e91fc5201e0328fd8900b07a47d1480183d23e323ffc07d1f5901b602b806c80df015c037406b80ae01aa0ddc07f037509b602d826c811b01f404642a581020a920dec07f0379070603f81c0889b0174226444b80ba112a044c07d0111122e041848a88930174224445180ba1142227c05d089d06fe03f81be84e7016c139414d80b205320a4c0590291052e02c814a828f01640a3448981061222246c0830919022e03e808a854f0204153448f8106123a3fdc1931fbd1fd640f87fe8f97207c3e547ef903e1fd23d6c82b0f591c0e40b87028fa3205c3e8475d902e1d7239ac8170e691e964138f9c8dfb209c37e478f904e1e923a2c78f0e891fb63f787ec8f871fbc3e147f7902220023f2c8110fed1a4641786908fc720bc3fd478d8f1a1f923eac78d0fa91ee63c687b88f2f1e343cb47e18fc6201a3afc7e30ebd1f4e40287e08f2720143e94757900a1d5a380c8290e011d6e41487928e0b20a43ad469190261a4200bc705002d1c0e38180168e031c0400b46fd8dfa005a034c0cd00ae01a21e5c3a103e20bac1e54f1180b63c42797c0f500b23cba768c04d1da10d3e355834e84f3018c13c45458d5215120afc06102bd0596030816482cf01840b3416380c2058a0b0c06102c1152e354854a8a8f1aa42a345438d52150a2a4c6a90a910d36355834c86a31aac1a8434b8d560d2a75fc6ab1d7d3a2e0318e8a9fe30c1c7b14fef82fa08527c2c06103fa064c0af40699f0a01a23b3c1fd00c2)) (q (ReplayFast.packedGroup 6 0x3d0a7bcc1ed1ef13c9e0f88f268e5b07c43964f3981a23ce27fbc0f91fed471635b91c49f4f03447d3517980fa45e27e3c0d71f8d444e02d91129fdf03347f742c989a60b2240bc1f7102d0f3e17583ce9e43135479051e38d6647ca8e4c65f23c500e601c91c8838307cc0e051538b8e454a8aec6a922b943ce26f90f2a033032c80c510d85f24432894c50d2251419e01b9066a077032c81d482b81aa20aa413c1f9104d48662e491349ebf133c7af51cd806e47328b6c1fd22d93ede1028fb6a30b04048c25217860a09e2408c05910211ffe06287fe8de31be437844bb808e12ea11ec2fd047948560248264a427065476252118c721c1a907c3010181481e27985f89127481c449520d8d3e0eaa903c3bb0772197c430470ba40e1c2c749520b8d3e3b5a904c3330701481e08b912aa40b45443b352038a021832900c5970a85224e32f8893077a219a378c3dd0de147fe2cf856ca1ef43dc32a51fd8d4a0e128fdc32d075947e6204844ca3ef059481081b4a0d70ae479f4707a0d61c1a8b5c22f22d547d60268138a3e715ec2868560a3e30eec1de8a78a3df17242a251ed8d7a1acc35c8c2492ef26a44bb842b130d204e0178812a3d708ac177826ca0bb036482e418b808603e40c58132a3d326fc4e4842b138143a628c85ba8e1f1abc3874f5f8816128c244442387620fa21bec1011ebd0dd601890e8847f01841be8375047e1a9c211802ca2e3007c8b891e7865604c28f2c23504f1478e15782d68fe3186c86386650fe14246254803b01961344204909120461e6c7a5875b0f6610bc2c384f6a12312a401d80cb0afa1604217909109ed048601e8120a3c315f42c08583176d477e8388226a2c31ac430d91610d9947768ee88f50afe23ca8eec5850af6240a012c0b9015a019402f80250032110c2848482a363186c8d886cca30318e48c051db8b9a152230ec6fd0c3a18a28ecc50f0a651c3e38786e4a3af077c10a51d58ec609b28e9c1f70ab605228e8c0c503ea46ba8e7c71f01113fd67fa8754a39b0774063808aa3970d6440051c9858602328e3c22b04d94716332863aa3871a9434f8574a3831acc36751bf916646f61dd8878a37708bc7894f4785d23d1a8dcc82d1ee546de44891b58776217a8d9c3b311d10f9e36283e690fb0ecc1eb88de846704b443e83bb117108c611982310d2146c63488818a35f0bbc3b451ad918e46ae1dd888a9c3b37c40b88e1ca3531abc37251a7892e194a8c3c22b230d46962068488a3431b0c8d051a3914a231c1278926a32f4384035506b802a0014835506d8c3618a20a0c06100be465a09fc141027e3c92830c7110f3211226c9d06d011534562049060861b3e5c1864d0580c6018402f8d051a2a05ec6c94d0580c6017c0ba816f1a09468603280610a2e15c28cfc75b085d4676032806100be353c69185531a91466e6a181731a2d465e8ca91971a0e018402f919982d6345a8cbc061232a017c6945195a32a05c40bb8d94a32b367c0b68ddaa32709cc39e814ca32305c47124d2d80c2017c6918d2d02d634328c7cd451bf205b46e350cba1961f9a8b2c0651cd1008e00c80230cc20992424c847076621228b1d16322c90f9e031806107ce0ccc1c44e1f80ca018402f8df31a7e05c470f518d80c6018419583849c43018402f8df51a8205c4710518b80c601841ee837e9dd314348c48ee91dcd462608b90c49f4f1c5c3cf8fa70891461e1718f128e0f1c1c1375185840215940cc8160a30708ac8c0c2f104dd45fe22580a904dd3d0e27b8f430f6545f63ca87a89f6f0c0c7db517b882a127a378c6c50de145e617380c91e9907062d681c0a2ef07bc07a814ca2eb01640fb872ea2e7036c04951718a4245be21186a6a2db06240b0516b85d209ca248c5c70922416a757c6ab1d5d45a62cd860d0d123a62282c2250a0a184a8b3d16722d2250408b8a22a2d3044c08c8982a2cf258c4f0811515f54596421884d0232211a8b1d16310ca045c43a5163822a044c458516190361fcc314515f8d621b2a8aec51722b71b1c35351598d1a0d128abc6c507ba449a8aac1ff21d9454e24b84c8a2a31b1c2b5514f8ba616ba7f0c01b1fc145361ff83090cfd1fbe3f7880ca2971864750514984ba0d428a3c7c70abd451608a912aa287050c6fc41af844606ba8a0c223080944fe03d81b2a27b3a54373513b8cc61bd289cc7c30a6544de2cf856ea26b16842a15133873a0e5c09851318b92165484e512f87821e0a896c50f0a693bc63608ef0a25714342be8534a2531b040a1857d022a157c7748534a24f1be437951258dae06343b38400904b1ad41ae82418d9e090441251238ba616c2890c02f00d63e043ff511f9e3e051a88ec243048a1a9a88dc0eb0a11446602d822b0df9445e26d840d0c72114288ac08309b21e92889c2ef03f23d32094c39902520d42164c5f10bd5025e06e82c9012d444610183a70391443e35b86e6a21b039c885c1ff01810b1e17a82c7221308dc15a482d905a2062883c50f0b6144163178e9f0d99440e22a802c8d1301843445101894a128c6b250ff8cfe43f63848820a1f7103426b905fa0be112287ccd6d02ea354a7b8cf710b6143de32d865d093d1a26032856c86c303a406d8d6a86b70d6c344836085470ae415150f5805e129404550f38c72113a878c5ad0911) (ReplayFast.packedGroup 6 0x16479a44c58df64322261c4c50dba130a7a4c6391e92460282fc1e91bb9000e0b88fa71d822014009800320bd0c5618e831501814d262d086109f631bdc81f8fb107c20f7c27380c101d610129a3c33106994d161f083df01814d0e03d81570b3e06c29a0cdc51a8605b46fb4ef38ba63bca99fc15b07094c5e98f9240a5bb053c1c252bf8d461a6c1c1424784ea091a936c7470e2537ee1ac8dfa97e7013c09b4bd1a57e2f445f945218a4210928f6c6c725b946668f69316a32b465469491991a0d394e93682b49c97392c72782bb1b0d38b67168d8d0586394a99ed31f22b7147c8ad533b85ea0ad299cc3bf0f054cde1008160a03300ec80c5335865a0d32999c2010202057a998c20303a14cbe4b883b312d1368620a802c9a5734ac6d08d0b02e2365a996c14900161e926eec0f1029134ae6958d2102ee3772695c16b02da34aa210c421093d4cae1c28381040a05823a6c2eb07421d32994c32b22b53e767ce837ea64f0e14992c1050d4d4c7698e8e74a4831b1c9205323865e0cc4016531f866a4c7a990cab10ba62a9a98fc3370059491e3438532900338fc6a28e511bf220047124bd18bae2f425d4d24717514c7673b86e31cad245e49089170ba22432780c6c71e014c6e8a886c725d71a941c04ba9973a17845d4499ba5d6266c2f0898e933f267c2e88998a63303f407f86a68d771abc35d472d845e1cb298bc6b117c940ae31a869095230f4c815498d952215ec2c4898c9737160c4c34a9192fe160c5cd494f952215ec2c4894e95232a442c1894ca62b2a6c550857d12a94c4e1618812a623128c7a1530f8d2641f2986cb5f0d954c2e97d834aa6130f5c81f47cd8d721f3437246bb8d721aec5a853078f4e1ec27edc5011fb52f564d0858317a94c162bf858b13214c0e2bf8b9e8e9b03cc3a64bdd8af62f722d8c5e10b613bfe21c85488f9b1f342af45b1903620643ec8e951dfe16c2416c6af10594c062cb856ea0e73dac8398832a5ff15fc2c28a90a28f451c40c50778afe41da97ec59721394bee12c826100594be61248ece8b5f12142d74f779eee13da3ebc7d7220d4bde3c7871ca5eb0ee457c52ab8d6a4aaa979c5890af6263a89ed13d10114bc605587d30bcd3dc635c85130bc23dc437452ef86522052976c61b1029432e86585fa979f174c2eb8bcea5d7174c2eb898ca5d3114c21247cb82861b0428985d11efa1f2c2af4faf89fa3eba973c5d10bf5107620e8458a4bb10ac8ec925d0c5d41de3599076a5cb1be437a52e3820a058a970c52124ed4b7e290845508494b7629086a6a5b70efc88752d9a54243f48af52d790421fdc31e509b8726426a96ac32306b916ce96a85b2a247143c8914ea58ece3a925afc6af0d6a1ac45af52d5836e482a564c6b50d662b22582cb05163a17445884b058bae174c58252d388020a3c20152d1875a4b3e19c833b0059482e905907ca59b0f5c20052cb8d8641f2964c69d20fb1be483e50938ba2424c74452018a2e4802770c6af0cca3b82963c3d106660e24904839302c14b1687f8f72a543199433e44ab89e6021c25547db8bae3c0a3e5c7cb0fb548be91786f925414b0e1738f0c9797174c5e552c1808e037404952bf8bc2174c5ed481d903a4a4a94ed29d14e94af61de89e8a57717845ea52b98d460eaa95bce9f0d954ad61dc89bea49f0ccc1f183aa9dff493c77f52b387aa0eaa89cd1390ff14ac6287850d17a127261dd89c89ddb10ac77652af877a29ea956c3b913894aae1918815211d29fe21590ac92af29fc551814312ad4aa608a896aa54f021c6c452a58ab635ba951ca6b077a2762950c3d724194a0694087f8a53f0ef44e9529d877a278a94dc3bd13c11f8e3f18818a533186c3588ea0a52f0c8c35f8690959b1ac456652958b0a2c82949c6b10d994a461dd8b02a51f012404d528d8772273a8b7c42122dd4a2e2bd858517a94a261dc89c093930ee44e4528786660f441d6528580920252941c30905b14a063e18538a4ff0eec5114bdf981215e45ef527d88563b6a906d20d0de549ee2bd8a2ea4f30eac10181ca915b024416c486f915a0eec1d9886e915b219c1db88aca40b48142b652778d861a9a93ac07b02611fae3f585fa9dd73bac2d94bcb8bae2f2a839c6af20e549ce1c8837ea4e303ec098526f8b9a10ec38685490b4a04c2849c7d9212549b601381d0a4d70c8c1a252698a4200b2933c7670ae9499608b8f74a4c711d430652618df21bba92fc3b713b949763e187f8a46b492c91a8832a4b71a8434d856aa4b3199474b52578706495610081010395494e3478534a45f1be4917525190361b42917c3d7245d493e1df81b7075949361dd8a529deb3bd4921524b8d6e199437252498776295a894c5e12251491e2e985d717352ff62e98bfca48b046408b8948a487143c8a752418a461a9a776c50f20de3bb42994bd78bc22f5a91fd0ad10353ea606b8fa8a47b04547ba523b8b0a14e28fbd1f7036520b641686cea473175c2fd523786320b7291ac81d1ee5443e332910ea46707ec060523187260dfa917c64f0de948b656f83b713c948ae2bf897ca4530ecc49a522784be0b72912c3bb10e94886910922387760ecc500522195b20edc4ef521f87660eec4fd521d93b20edc569521b84120efc2014acf8d5e1ad456751f38b0a15e45874f4381a2))) (q (q (ReplayFast.packedGroup 6 0x232c2eb80250afe245c77d88230fda344c03180611bd622cc1aa83930d91344e0c188b31196175c03180611bd6017c69b8847123705c42fd491791ea2302481c6630e1d23d631c870e842720b41ac9147238101a603083591bf100964638025027e23d410986c511b2245c0b4890b269623f4356818300ca018c03089031c86379c0a280691c6d245e485934b11fa0184010801910b204dc2d48143022e365a481c50d00ca0e7448b90c50f761f1c2b0835912063952034c06500be018c69a81a5035236c470c8119023601a2012c8f5027e242c0c1891b0ba2245434e855b004a16a41ce88fd00c2008400c888b027204646ca4025a12a009248dc8f504261b1446c8929027e242c47e850d26961ab40c1806312361f242af855d1a26391c1ac86391cfe1bb47424d13827e23d4485934b0306084c36288d911fa1434356892912361f242ae87e91dd2216419185fb041234643dd8d1320561be435680631b6a069434884010c621bb47244d1384122164030805f1a2534661048ee910b2018402f90c51a2704344904d0d9e6e34da490c39d0355247621384f10905084e0c188f5125a04fc46988fd12164d2c03280630426391c741891d0d5a1b9431c89288427060c47a892d027e234c48588fd26962104356805f00aa008400c85a902d211d448e86e90dca084c48fc91b0fd1084e17985f90bf6135406a81eb01561e943ab87110426046409c8d0d1e6e372a48ec83112371ef486289178232222a480c183122e175c2e989009233216c2eb884e91eb04fc48588f507220e7446c88590286244642c8183016a02b403080210032222c0988227041a044c6c7490387ae46ca47ac13f030602e405b892b11ea24b446989290cf2199473e48f5827e242c349869d00c21b1437c88d911ea1c342e685a510b21b7c0a180230cc2468c6f048f58d8a2364494892b030602e4056806500c60184478850909e6399471d8df506b218e472b86ed1ced238e279892a91a724b42eb890a9173233c2eb88da827f04fc44dc5970d1104fe09f86888c4f16143f54511873a06ca09fd1ad0aee1b0c36386ad0c4e22a446588c10d9e206c411859f0f7a1d0c3f68021003204dc4238183116220f405a80ad00c6089c8b188650a6a48ec781820d0a22176c3008181030e367401a80d104d609a409f4851877621a2340c3bb110d189e1d983b907761b0c05c80b70cf21a6c436908510bd060e05c80b7123e060c481891b123a189c45c86810d8e1b0c46989210cf219943c1912f077e0ee444d4681923e060c48186810a2e23d448d86b10c4e22e428f891124ca2144030805f004200641ce859f107f04e40d846278c4e1a7c31386a50d03060c481806500c215d2313c91f12361ac4366881b0fe63b3c48c8249218d0e3687e86cc8307060c48d435580ca018c71b82338ab638fa0c1c18311a6247c35986cd10361fcc48c90c70492090411988b884830cac767423384660ecc471423380c601841e892728307060c0a18851073a08cc0c1814310a2247c359806300be0a84184891f00ca018c02f86cd103620843f98709123a2464863867f22c21a0c3338427007e13c424185a511ea10ac7a18d330c7234fa119c91f0d660924366881b0fe6431c48c4183846615dc120891f0d661b2c40d882110321fcc38487c70306169447a850d23c6157c26e8355123a246c48c86350c72431c314867d00664d421aac577123e018402f8d17072a0e6c14a847511a622e46898d1b1232189c9554183923e09041c6891b1bda18e468c818306aa0c9c3c188e320fa24820c1c91b1bda111c12086390c6a0e3413482330a9a16a4428891f0aee1acc36588230e862084384881b0fe6205428585150a2624442e2818321c220fc0678681123920fe41f8055202d438641f80551a4a405e80b90e1006a18b448c50178066446480b41838aee060c08692ef88ea1522692c0d101aa061268cc91b1bda111c12086390c6a0e341348353123e08cc2bb86b30d962084384881b0fe620642a6883f00c2017c02a86c9123a246486391610cfe19f401f80d707ce349403687110dfa145497743e78f02018402f80550dda0f9c99c835d1a320ca4870533986aa1a421f3c06100be14542aa9119202e348a1c6c91b11a608cc48f85770d661b2c40c8241267237b431a838d0722018c030838506421a421c6cded00c215546fc82330aee09046f68639123e1554387892107ce238c1c683b3117137b648f82330aee1acc36588190f8e20843fb806500c237cc2b0829b08f61a2c6f68e01123a19ec31d533991a6247c12086c512420e44032806300c237cc1bf863926714d4e1ce8df2846708cc1ce8233072e247c428858300be01849a98d2b003200840985353816a02b41134233923e018411988510b0637da119c91f0a9a018411991dd1bed08ce030805f046606c2120c06300c209046f2535188563d0a120c39d00c2018c48f86b310a2160c6f28241072e22e2120c91f04820e4446950e1a1c201b2120c32304820d7a9a7c30907fd226e44d88e3269b421415792b8a10b197c842534b8a9a477447e8579123d1fc635b87f09f4f13447d34fc785ce3f1a1e7c1f1079d417e0b5905ea59b1be49664039819200e28a9c65d22a5419e0639066a2db170c85c50b58b8a42d2864c0f922d904fe02c813e9e6b) (ReplayFast.packedGroup 6 0x374c34082ef0ab223d407881f502da051c1189014890f005c0c1857f237d005e0c1835b03760194030805f002e242c2eb85810af246746e9885911fa231c0d690af0412245424383bf09ea17f43f487d91efa06dc30e854711161a940dc83ad11d118762fe87e90f5a109c21d88f1095a0ee41dd881289eb15e447e806500be13c4241843b11c623c2243c0311082019402f80551ed63dc4418883701e61fcc3ec87ed1d123ae427880d1090601ac213843b0e2223c449384870c39005e1ad81bb1216060c032806300c2017c02a85d70d7246747418e471c12374c42080310ab205b40788859035a082427a88fd215e24542fd87e90fce1f6474a82311d123df47b5840d002e3dfa27ac5590d72175c2fd87e90fce1ef474a82311db63dac204801720a90d6e0dd806100be232c27a81ad041224b4486818300ca017c2bf91c11036208c3de87ed0bf62404857835b11fd13d6486818300c2017c42d85811a56082449691c11036208c3de87ed231223fc85789010bf506ee0dd84f5119506ee0108019027206ec8df406980d238fa0ddc61f120218d48d5863507761ae40c1857f00c6391c0308e0900ca3a0c2ac82130c6a02d401080190262072c0b48e1503de03d479787390e8e0ecc0dd46358d72060c03188c7116a15fc2898e47042622a443288b5016a00840e58e1503724a1c455461f8306019403180610042006428c85c50b761a3c8df86b90c6a231c2bf8e831c8e38242ac82131152187c0984635804a060c8d586b900ca018c030857f1d06391c704855904260eec03185190b8a16ec05a80610042072443483330c6a0e22347c1830bae46fa1adcedb123a18021abc0f10a2a157a09fcdf92322351207bc4850ca500961ab8183004a04fc07b857f237903de1ad835701ee13d2340c06300c2391c1ac8e0881ef03dc1ad813f0d9103de07b802500c601849398635877e20b230fc0b50042187c1e881c88c3f018c03092308ac30ee48da435b86ae0d6c1d98557877621b21f3c06500be352431c8d5086b702d4010920b0396482c07b83570306009409f86ad0c3e17142e385b523ba1b3c40d88230f7a1fb42fc9225237a00640568095218a3b6c08c88710952128c6c540f786ae060c012813f06b60f9c8de86810d5a1b142bf86cf1036155c2ad863501ee1a3c2b08789076623723c4c69d016a00842e281c90b7515861d985608d1f02d4010920b0396187c2e292248c3f1a7408dd22f0b7103de3de857f218a03dc08c88691076046a134c3b31199046e08d86ad064605a4032805f00aa0e741aa8d3f04d201bc40a87110c3e1bf207bc0f701e214d231ac6c5237a21440a186338776210a2b0c8df0ba223821f3c13f07ce060c2eb835709eb0eec447435b86ae060c012813f06b613d42eb85610baa0e7448c45d58afe470441187430baa044c44745d9876623aa2eac181041a223a2b0c4f5004a060c2bf91c110361ef409f835b0bae0d5c0308021003237dc2aa85a51232223c09881131b2915560c188ff218a046444744f5827e0f9e8de835686b70d5c0c18025027e1a741ad83e70aee162c8ee85f10e1a213c05c80ad00c20e742848df487cf1b144678323120e1be437086ad0d9e20944108819077e1fdc3c086f506be198c13584f50aaa0f9c30d890489eb07e434583e709ba103c224879f0f120ecc1e643e78d5a18ea1adc6c506ae060c01286ad0afe17442ea83e711aa244c19191c1104a20643c0835f09ea14341ad88f889eb0bbc3e3856104621a44208904a87cf060c012857f06ae1ab41f386cf10321e043e3856109ea0c8c1af85558c6a4aaa27ac6c510a10f9e0c185d1004a15fc09f806500c21a2c34785551c060f9c1ad93530b510f9e0c1857f0d8a1ab446891c1104a20841df87f725ca198c31d435b8d3a02d401085c50b7216ec91781c886af060c09f869d017202b4032806111660f9c2e888b506ae14342ab8555116217142dc88c3092e22bc28484f31c010d5e09f88b303060f9c48b80250df215fc35686cf1036208440c87f70e121e041ab84f50d8a22a446086ad06be0d6c34683bf0dea198c31e44f58f8e1ab42bf85610fe617542ec86c51152230441e805504d618e431a88bd118618ac33f867d01ae0b0478643578d5a15fc46086c511521b3c40c80650ab6050c42384f506ae0e7468c86ed0d2218cc73544f58286211c1ce835487cf245c36288a9004a060c09f88b30afe1ab4032806300c20f9c27a8e431bce050c42391c10b4a206445887c7124314342ae44f5830604fc012891707ce1b1445488b30afe1ab436788190f0213d4347855906bd13d63568025030604fc459857f122e1b1445486cf10461fb440c87c710361ef4030805f1dce211c27a88b1218a17ec0868209124113d609f88b30d5a00940c1857f122e1b1445486cf10321f1c773884707ce018c2d28e4687cf1b1445488c1116615fc41e86ad00c2017c1348d13088e18e431a86cb103620643f98d351a463824705847b08ea22f44618e071bfe18ac27a803507cd34d62ac83570d21344e3628d1311513466032814306b2211c1ce8e549a2701940308e0522ca050c1ce8846922f00940c1813f116615fc03280611196175c48b8e051a26211c0a19165072222a2689c06300ca39140308e05105a39a41ac83931151245e0c1813f1166)) (q (ReplayFast.packedGroup 6 0x34b637c83dd20f534961eb83fe9a4742b48474d2181c2089a68ed3170059346636186f29a2b147c2104d1380ae016402e8d1c9a2307bc0f38d10842f17d410b4d0d80ae033c17080aa8ae3145c36381570ae12f062e991a894d31acc2e88ede9497102c245917d0861254689885c90b2a253e0278542929b03ec07f85ba923f0c047b2491b8cde26da2becbe3135e15f45e049198d3a4baa48bc4df24212456062806c92271be49a286f2922317342a549038c1a03a4308490189be08ac2048f4891fb0e3434143498692101247ad19b02fa05c46fb40f581ea0522475c0f50379238e88e82b491c3080c1d3825491bf17249a442518766094246dcf970615235e2a9858c91a7103426b844a91a3020403f8d788edf08b415c876e919b273c1dc89e6919707a40b58fc5028d05ae0b58d608f2f020417082b91e191c963cb87249173040499b48b589d2106c22c48af801e223e00a8f128bf3138426a85f88ceb138433a487f8daa0b5a43ec4971bb121ee2e185ba8bb719ac2ed86e490e303e40b1485186121a0a424c2231f62183a420c157036520f61dd8a68861b033c186806c9077014413248398afe41ca41bd323005a048c1a64825825a16942a347ef8fde25442c2894c90232a6c558858712a91fbe2c5858915251f9e4a793148f9b1994897468f8cca1a3a3e4c67d0fde18a235cc7830d724b123dfc5cd0995178e2f180aa8f13086c1ed83fc8e731fdc41a46b9877e4d3a1e2c3c5148d18d618c91c8878b2934357863510323a54410870910361fcc52583c5138e0ee44ef83970d721b9c33f83bf06120ff47f28739140244bc4f882410492431c524473983064cd475f91fb009a096407d81fb005a072c2928733893a16e235cc73914950f165258a4d0c6a206474a88210e12206c3f982b706321ae48e48a01078a443c52443c590fe21ec1e183c50e661ce63328a488e67206474a88210e1219f48d4861f0cfd1ae615b86af10fe21ec124825d0c56277c30c83b314020abc84290d10cc627c433e91a90dce19fc0fc83c70c3d1a0634089c68d1f431c33787f3077e202c8a646818772277a337d10f1ea6431a31acf73149918c61c58efc8c3f035c2698f0c8c3b01446d045ff896642ca2fec5ad1c1917663f987bd0c5e0d0c29b45d583f603a479e455d844e172c1fd4559806203cc0e980cd037a49b4035455583ee15446ee451589ba408a27ac2fd0181121e26b840d08910f9e2f981ed1fdd0e26018873286bf07bc0a4435b83ee40421abc40906ab14c4217432181be138c2598095003e127a134c3932315084e2e290e883770fc43794055802e1be401280550de621f445940698772226202ac1830426015400b802500d2050c0dd42319c7a0d6472c42138afe160442c406980d202b4031806100be00646908de91bee0a5414d8de31bde00cc17180cf00da1c643bd830b056e0b0c0498d7680d301a400b8025037741f4424406980aa1b0400b8025028601a44638e9310321e0437c86f320fa0efc455832706b901a600b802500d20ecc83e88e880d3015419180170df2050c2bb8025104a0efc3794055802e009483e915704d222a200bc183002e15dc0dd91bf2382208c3f680691196175c02a88471e06219202ac5772382206474a8f6b0bae1c3c179883d10461fb43e3881b0f7a1acc031805f00aa05a42d288b10a1a431476d86270bf2157c2ae835703d203542688f4d1e6a3d641098d0c80d346fc0dd80170aee00940c1806904620d6c1908169034a06a41ca88b906aa236a190c017037646fc012806904620d6c2bb81832382206474a835f0bae492c19088d686bf0e4446d435b87222352190c5772382208c3f688190f8e3a54359806500c601842eb8f6b0e1e0efc33182f30cde0e24190835b0c720f9c702855d08f607d428a8e8101a2246c41c8f3486ab240c031806100be175c387835f1bd6386c69b83551b690d7e03280610c720f9c7138e051b9e0d56066881100623f52118c025002e06ec8df8069064608c41ce835486b7019403180611c8a37ac31885590d210d5600b85770376060c8df85d72382206474a806500c2017c1aa88552496215a1aad1c110323a547b583c70bae1c3c41187ed0e861e04359814306be348c70288f509be1c1c69282110bfd08c60128017037646fc0348231073a216a118c355030501a62bb81832382206474a881b0f7a08c403485550b4a216c1aac1430ba908c62bb8183016a018c010823111b64b1c2ec4231a382206474a806500c601842eb8f6b1cd238fc1df88f506fe2352034c0630bae01a47b541bb9216231c0dd8231028605a4488423186b606ec012818311a62364243806300c20d541f682310711121e0308d2d090e368c0b88d98890f05b40bb8dde86b7008400c81bb02d204c21aac06106aa450c46c4355918e018c03083548377005c012818300c6018442c835b034a13d446381bb11b20d561c28231866646ca0ddc1a5021a15dc118892d03761efc243835906a913d6469818286b721641ce835a890f143435c806500c6018402f855f0f9a348c6f58e050f92137c31c80cd0f7a345476d435b90b2005c2bb818300c2017c0d5820911a6231c0dd82318b4a23f20ddc91f0bf5005e0dd818300ca018c030835b002e1abc2438efb10323a548df85d71ed646747418e471c12) (ReplayFast.packedGroup 6 0x40de81b8d62a44b478c908cee719ed482e3e9879ea3c735b487c817d03fa355a8eec28b1ab546f62348d66a377118c6b551b58ab6113a7c6cf8d1aa946ce1418d60a36303447cd51ab89da11628d1c20502cd4676267840b0915466e1438d5ea32711ac6b3519185363582139c46b1ad900460fa805906b246447a68f550eca00441395191801600348c9517784e61cf48bb4fa98cf63ea28c4d147043145f60819324a2cb35848a6c3eb1ac5451e0b4817102be354a859c54d0ab642ca7c3c4d31f0d450e0618d6b06c203942318d5719ee35b40be8f90a23b0fac6b050fd9ac209f46ac429385263562874c7b30f5e1cec9964fd780be3f5a86fcd6f21be153c7f58d6ca1bf35bc3cc814f02d2030c224800f000e3584035836b06d23d646ad91131ac541ce0f582e50f4906b604082eb1e99053e0d68feb029e40060c98d609fd7066c6b04fc185c60ba46af8fc11ab906b67e18d6b08ce065e84f8d66829f055c2668c49036a0dbc1b2814f1ad61344824414f82ae053c0a9819701ca06b20cbc15702a601840b48353099a31240cb8cf7036a0dac1b783651ab6412405080a9099a137c6b880c106023574117900104d93f0e2698d6e9cef3f0c86f4d8f84560b8c268805d01ae13ac6b78d690106363c6ab81ed0bea1e943d784d109ee11e48804d8f8106134402e90730f423d2c78a8f4d04da07dc0f983531aa63fac6aa471580ba357c06b803300da1c443cc8f2b0e2a356c171822b202209b46b8835309d635bc6b49115090e07dc0f9854d1aa643546aa47159abe035c019806d0e221e6426687151ae213ac6b78d690106121c2a6855b0a9e354c6b681951b1e22e41bb8d551ac607c473b50e18066415a859c1671aa5427e26e8d6e9db73b6c31c87a11e2a460a839c4871ade153c2408d6ca0af0344036504b86d63582824c41d1acd40de1b38d60a05702048dd5017a0223dfa80ac0152301404606b8fc585e2245a7d8c4e11add3dfe67b8293852635827b8cd551ed707cc6b7437d86fa35827b2cf9119ed1da66a990f90ed13d5e7818d608e2b357c17380d7122e356c38a8f5384fa358238acd5f05ce19ec06b8d5900661c527a4c28b1ac13c0e7818d571f0a04046aa81f11e270fb46b14f0383ce35541ce93329dd346046b34ee7853e35820cbc1971ac13b6e31c840909be114249fc939127e16144a34eb986963bf4026813296ef295c1db8b769d1f145c9804e238b12162c5d8463fa5261f8c31f4d299c4634a40ba8dda9d0b3a3c5ad463f8c3618fa54ecac31566161454e4e83819a3d5a408c7ef10213a06713898a9cff15a43534e1d8d8e15ba69ece1d1a79374673f8dd1094e35aa73fc4a9094635a2153c3a1054d39de1728f9a9cd701442214e69808e04e26ecc04b0d523762732c04f0271376620a8dd89caf07bc760874b0eae052482481bc9cab034481b4e498aa6153c6384e47868230a20e3c1c723f5391600984489c87250c512811713c5389e92292a913d1386e12491c89c33041c0e441ad836a415c0d64e1589e61802705c50d0af614d2704c50f022a14d2698c5a123dd33fe0178fd3122933f61ee83fe99f733f46988cfb057233fa698c2bb057a34c269cc5c30b7d34be0ea821499fb33f469782c31a71054609281510b3206c2703c2af2392381616d80dd0129380e2cf909e9c0313ac8074dcf9b9e2c024d3c6a90d562cdc4d38bc49bff431c31e824904ce0a826face9f218d37be07881f70291373e2158af09b6303440678cbc9b471fcc3174d998f321f3a587c66321092b1e7e98486933f035c185497d86864a62499cda31b6237b2296c2af21a10d064cf857712fa24cc1a0817b0722373a1a0c99f0d521aac8b3834112ba14c46cc4341933e0eec35486ab22ce24e44a389310a6214b44a1861b0d621b348d8881b06821fcc3164933933e1aac3549167158e14b45878def0232251c49986b5064646c44a14def961e14c435486ab1b32459a6f6c6db0da645a26ccc6ab12d245844b24b0f8d56162408b811513cd2b1e4cf897d0d521aac2bb8d99161e0eec4ae816f0b1605e40bd8af91b9e0a7c35586a9158e1a646158c2d26660fb481f83ad18722c0c1e08ad29b9f1a4c34b8dce961f366435485770d261a5c49c816f0b1605e40bd8a21161e373e61b846d0ad52c3e35489ed0d320a7c6158c2d26660fb481f83ad187228ac1e089fa92fb1aa4355897d161e162450e811315e9267e03d85771b9e04341ce81b504461a4c34b856b133d37ae1e28a4e933f1aa4355899f161e161450e83bb15e9373e232839d00f605a46e78c37199a14c401e806f0e2e1e4c2c685f119a137a61158de785c609ba6f1c295186d37867e9806e9bbf1e643c84ddd89a23ab42434dd9896a110a25cc4b91f31374e0658487094a364a6e7c45f198d372e0688f36961f1aac5874d49894a3d0a587cb0f0d5235226dad1dd121536c6349869703fa15ba6d1c6db0da618426cecbb30b162612127c969049e26aa6ccc6a90d562c044c481131451268e2c285891345365e514811713cd363e0af8d8b804e09e26bcc395268535de2c28a269aa31a4c34b856a9a932e9408c8a369a7f16244c84d378d261a5c69ac4570ad5269e08b89b292fb1aa4355895f127604644be4357807a0d5a4cfc6a90d5628bc58381191739266e4cd899f134d)))) (q (q (q (ReplayFast.packedGroup 6 0x13346c58d5b00b604046aa807f01521cbc7a687311e2a3d2c3d586751ae21cb42748d670c724054266844a8e5b04046aa8d8b1ab606f46b18d69099a01fc054805b0e621eac7a68f590e5a16b46b7472d899a123c206840b1ace3594230845d19ee3eec7c84675899a13b42758d671ade35a42d68828837b06f416481011aaa01fc05481f11b16356c02d8029020604143f087310f5619d43a580ef189235bc3968d690b5a07041d08d5d0c9a1a9c247840d1ace15a48d5472d9aaa016c327872d1ab91f866248d6f09ba13646b38d692356192c73f4675837a0b240808d5503e2362c6ad805b00fe02a401080110e2e02ac26680c11ade134c26e91431acd0b26010801101863e3406084e71ad506f60808d5503e2362c6ad80a901de00840088d710592030c7c680c11ad613942718d671ade35a431c86e30b5a1f842a78d6d037a200c33a41bd9f1a35ac6b784e31ad216b4050874b0fa606f42f485ef041e484c6ab47e1a22e482c41342c99ae204046aa81f11b16356c02d807f01523ec40558f4d0fa63d2c3f0854d0592359c31c888f08a10b262a681011aaa07c401080110aca35bc6b686e3104e0b242d585ad1ad635a47d785728fc304046aa807f015207c46c58d5b00b63ec439887ab0e5e1f846b78fc10c72359c45a84651ad2117c6b585ad1ebe35927e0c6e3015219d26c5d04b1b15232e3d3848e8153009c16f80a904f202a48d98d5f05ca40da3a7c029004e485c3258337248246aa18ec1c11ad102a66b78d5b05d235741788d710c9e35a41778d63063a0e9c6aa839f05c6357c00882df11963f5c67b8021221a355c7e08d6b015203bc2d681c10e921d3c7ac87ab091e1234003840d2202359c22e82731ad90c766ad82e31abe004416f88cb05de358c01080c105d23574013831d1dc9232e0108d5b1f8235ac1748d5d05c6357c1778d6305e235c404f82df01de00446248d6f1faa411c1f483f106a60cdc6ab83eb0c9a17d4993837b1196354a823c2f11ae213ac6b484ed1ace10346b782e91aba0bbc6b180a901de0e7c1d38d550b5a07043a787ab091d3f5617886771ae13f061788d710022139c7e046ef8dde1a6c3294fbb9ada05f46b08f8787da355a3a9c1f91e060da46b1437d8be2134c7c687b90f1a13dc250857308be16ac6b285e700ca17c47c681f703e607b40fc8d531aaa355c6b1810106fa3cdc38d87b90ea613a48868d5f1f0e15347dd437d82d20df27ddc4e9006a17c42698f8d1e6e3954388871b0cf61f743dc8d71105e403c25086e10ae616ac2f24f87802240040b04f7980ae17c42698f8d0f4a1ebc41787530942106c27485730b5640249784f6383da3e1a79cc2f10ab618e48bb4e5789aa137c6b588071acd374627b84a10ae616ac45a854d0bcd1d4e7c684f11ad2374426784f68e4f05f479c42a785f63d8a139c0cd04d705f403540a38ed63cac3d187110896001c0374011854e35ac7e182a71ad63e347dd8d570e4e33dc0088d63040a080c6a98d5521c635bc051826b1ada075c7bc426b8e4e33dc3a9919281471d4c6b3817304e500461538d6b1f1a09ac3938cf700223eec6ab87531ace3d246ad805b03ca0bbc05587571ade17d410c846b244900461538d6b1f1a1d4c6b38f491ab601fc0518d550402080c6a98d631ade00442a882728e4f3eec6ab82a71ad63e347a48d5b0e4e01fc000800b1aaa08041018d531ac605c47ea90548e4f3eec6ab82a71ad63e341358f491ab607943938d6f05de358c10282032552354c6aa90e31f221c5c0eb8e569f770a9c6b58f8d04d63d246ad81e51dce07ec0ff8cf71aaa3eec6b14f8d81a24842135c7531ace09ac797c46d19ed3c7e27b87b106bf1e9c245426b86be3d246ad82ef04d6358c9548f1f1f190d7e7978d6d23c60d7c000926c9e5f1d4c8de481f8102020c9228d5c8ea73d246ad87531aa608146b182ef054e35ac0fe8d5701aa207c67b84d10e0e18e46b882a71ad61d4c6a981fd1aae035426882011aaa01fc0f28f491ab6016c1028d6305de1e943d78d6f0bea207c67b84f7094202ac3e980bd017619e437085e90b5616b46b48f9b22f600d46b2481f854e35ac26887531aa608046aa807f03ca3d246ad805b03fa355c06a82051ac60bbc05587d31e9a3d2c6b780bd017612046b6854f059243cc37086791ae11d4e95282a71ad61d4c6ab84d101aa000c9084753854e35ac2688f491ab63b9c0fd81ff19ee35546b78d6301a2156c40f42a7a4220a9c6b181ff040a080c9548d571aa6438c6b780cd08e211946b28d67006a3f548e942a7a08e3cbc6a981fd1aae03346b781e5054e08642f9847b1ad90a9e7978d5303fa355c06682011aaa01fc6b78f491ab60bbc02d81e50ea61d447a787a51f6213746b882a71acd3cbe797904788f6478a797cf491ab60d6417791eb1e5e355c06691cb208e4b1a8f5c73f1e2a3d246ad835903ca46bc8f580cf258f35641488d5ea5571c5c0374f1f9e3e3e42954c1ff040a355c0b88d5286bf3d246ad8d6f1f221c447ac87372226358c10282031aa635542a890e306bd49b68f18f491ab6016c0f28f3100fe355410082030ed2358a922c64f1ad10a9e05080a91e92356c0f284d91ad2118c3b482011aaa193c6ae822f054d48c606792109e5f07f40fd8d531e5e35527c6c1ff040a080c6ab8f8d1aa5) (ReplayFast.packedGroup 6 0x2ac6a9829905261d3a14cc1471ace05ac6b886390156354c0fb855b015209c20b5c28f1abe02ac6a981f7028e359c2ad80a901de0bec164881f1eaa05ac1ac8d5707e2358a0b5c28f1abe0bec16480ab1aa607dc0a38d670ab602a4077879d02e205ac14c8cf6851f484491880ab1aa607dc0a38d670ab602a413886391ae2207c0558d53015207dc6b081471ace156c077879d1eaa05c41ac8f131aad09c670988af08a1065e0cb82711ae23d246ad80ab1aa607bc03f81471ace02a4077802100220bec164828f01823f5c07380eb19ee355c6b5817109a2358479a835922990a3e1388d710156354c0f7807f028e359c02c80a9099a13ac3988d691ade1e8c18e419784e235c40558d5303de01fc0a38d6700b202a46af9231032e1cc43d1828f09d635a46b7831d881a156c224428f9abe48c40558d5303de02a403f8059032e1cc43c68f491ab60f2c6b083591ac60d4c14781b70052006c01080111ade0c7421181471ace02ac6a9855b04e235c40f7802918921b8437585ed0bd616ac2d68d69093e19041f68d570dbe17d42588d6a863b051c6b380ab1aa609c46b88d5f051e0f2c1a98f491ab60d646b18d6f0ab648c40f780a900fe01640cb87310f1a3e243a380ef063a1b842f685ad24890c7600883e90c9e0e7c18e442387d24b3c21143cb828e359c84f8d5f246202ac6a981ef00fe051c6b380a901de4a947aa428fa46209c46b88f491ab602ac6a981471ace0c1c1808d631aba0d6484f83ca84e33d246ad80ab1aa607bc0a38d67015218e426f828f0ec6357c918827106b219d46b14763851e051c6b38f491ab602ac6a982f505f235746b1822f06b23ce46b7428f828e359c7a48d5b0c7202ac6a9828f24621d3c6af829386b24592147c1471ace137c7a48d5b0c7202ac6a981ef00fe0164054872f0e623c543d18271051e357c149918119ee0054002845102863cc2147c0ab1aa63d246ad8d61028e359c26f81ef015201fc02c872f1e2a18e414791831ab109c60a38d6709be02ac6a981ef015201fc7a48d5b0c7209c23a7c1471ace02ac6a980ef004200440618f8d018235ac2718d6f102e35a239fd2312335065e0a38196879702ac6a9807f03de02a402c872f0f160f2a1f5c3eb1abd19d617c82ff1abe3574918902a829b3f0c6b54147805205340a38d6b08ce33dc22d8d65006a118c05590f908b215346a980ef1ade07dc0a48ec12555051e6b78f8d0156354c0fb84d31e5e00a40a684590a9a02ac6a980a901de051c0a486750f39051e0a383530156354c87c817108ba35846ab8d65006a136c6ad873d86b23c4a26dc0a91d1635740408f9a829b02ac6a980a901de133427484e51ade35a46b581f701063e340a6879d1dce33dc23490f8829b13946b58f8d0156354c02c84cd1ade07dc05484e91ad2020c3d28711028e050c2a88d6d08ba11ac6b28f3719ed051e0558d53015203bc0a384cd09d213946b78d691ad607dc0418f8d1eaa15442348d6c828f02ac0a68ec10e2e3b9c67b873d1ab6051c6af84db21f211748328d6489b748c47c84147802231240a382f7100e395c26d8d6a8e7b3b9c67b814d1d821c5c39f8f1501521cb439e8d5f0142051a39ec0a90ad315a4036472da0c615a6002826c829b02ac6a9814d06d307dc6b7414d8156354c07780290299051e0558d5300b202a40778029028e0be417a8d631aba07d404083690ad23d32383c73d22d5051e0558d53015203bc010801101823f5c06180e719ee355c0b881e9028e3cd433acec10002439a26dc4cf1ae21d3c6b443698e760536804814c837b0d6413640ab815606f46b883011aba0bec6af83071ac635840808d55074248c414a876f1ab106f626d876301560da46af82f71ab60bd46ae822f1dd202ac1b48d5f05ee356c02d81bd0202355403f80a909b63ec47c485699f1a11946b544db8202355405583691abe0be46b182f51aba0e8417b8d5b045e02a4826436986d2356c0808d5501560c0c6b182fd1aba0e84918876f21f90da691881bd0202355403f8d6f09c20da467b829308da359a149d2310c72461c1494369837a016c0808d5500fe02a47a68f4b0e5e3c5400883691ace18e48c08271002a00141a984511e6215340b4816486d306f40808d5500fe02a47cd803508be35920dec1011ee102ae0808d551ed606f46b380ab1ad204046aa807f015222d42b2845f08ca11b46b68d6f1aca35ac7bc8cf6838315a422c41bd8cea35c4010801106d203046c58d5b015206f2055c6751ae2008400883690182362c6ad80a90156359c0dec0c31dce245c67b40ab86d200a422c81bd0dc219d46b884db004200441b480c10186362c6ad805b0202355403f80a90a9a35bc0f985ad01561f4c2f641bd8cea35c426d802100220da406080c3037a358c6c58d5b00b604046aa807f015203bc383815b07d235bc1cf81f31e520702383c7071ace0da401484588e0f19d46b88d8b1ab618e438346758cea0da433c4707804200441b480c10186362c6ad80a909ae3b9c3838cf68ceb008400883690182030c0de8d631b16356c02d81011aaa01fc0828103015200a462486e10dda1a9c6b781f30c9635a426c85ad01561cc43e987ab0bda153424791ab081a359a1b4c369037a358c7738cf7019e03346af83f11aad0da60de8d630cea35841b48f028ceb)) (q (ReplayFast.packedGroup 6 0x65c6a981f5014e030c054801102e23e3c388871703921e1439b8757073e35bc40291890bae0f32137c26f04fb3d246ad42719dce33dc17c80a684df065c6a98d6303ea029c0618ee719ee46bc1a981971aa6358c0fa80a701863b9c67b90f902e2355c1b080e71abe09b46b2845d1ace0dac000800d1e3a418a136c03506da3e6c388800d1e5609b20cbc0a7063e065a0cdc5f50bd5065e144826f1ace35bc2b28d6d1dce33dc6af819b1ab6029c06182c90eaa1ecc0cb8d6b09a617c427b845f220235946b4829906d9065e144826f1ace35bc2b28d6d1dce33dc05380c301d2355c0be81ed032d09be6af819b1ab60b8c144854d04e21c443cc8f2b04fa0a3c1378015089909f6144854d04e21c443cc8d5f0336356c1718ee7014e3cac0548d6b01da1344224801504da0d4c7c28d6084e33b9c67b80a7018602a400882711f06057a138cd5f0336356c144854d06a635bc1718ee719ee029c26e827103da355c1b090570e5a001c827876a84e3029c0618ee719ee015c138828f04fa35aa0cdc0a90022066c825815e84fb1cac0009056833705a46af80a701863b9c67b8d61033609f46b68d5905063e3a144c2891ace02a4008816702c205a405380c31dce33dc7c890df0e210a26054801102c23fac054801102ce058405380b31dce3124144836106b50a26054801102ce058405380b31dce31241448d5f01ce0d6e0da836f06ca1072144cee709e202a40088161014e0c2480080ec814f029c1b18d6e814f0da46b580a70512359c032835b1e92356c1718ee719ee48c4008837d1aba0f2c6b2803506da3e6c38c80830ef635a427480c106023f1c6b843cb8512117c6b3437d814e0d6c7a48d5b05c63b9c67b923100ae02047a68ee719ee0d6c7a48d5b06d235ac7ac836d1aca0a246b3845d05910db601a905686d30a240a7c4651acd029e6b7835b1e92356c17192311dce33dc053814f0526358c1448d6700ca004426984e109b235ac6b88d69060e3cf20a7c2891ace35bc26991ba814f0a246b380651dce33dc1ad8f491ab602a400880a702be0d4c6b784d309c213646b58d711ad23cf41808d5d1e223cac388906508b63592053c0a70512359c7738cf706b63d246ad9231015200440b4814f02ce15946b68d6f05921d546b08193032e355a1b3c19502c10a3e31c828e85130a246b5835b1e92356c1718ee719ee48c448b828f851e35c2144c44506b63d246ad82e31dce33dc918801120220a242688d7106ce357418080c100c2354c1b4836b010649121b5c0570f4a3d347cd872b0e221d940028f91028609b21b3cf491ab63b9c67b835b202235c4222828906ce358c183836b06d241046a9436b9e92356c117808109a23b9c67b835b05c648c402b80a900221e947a6872b0e221d942a68f9104da05a40a1836a86cf3d246ad822f010213447738cf706b60b8c9188057015200441b387a51e9a1cac38887650a9a3e44136816906b20dae0b08d5286cf13447738cf706b63d246ad82e3246202a400881f51aa60d9c136876b1e561c448318f91000e05a40b0854d209d0d9e0fa8d5306a63d5a1b1cd610ea607dc6a9435ba322357a18ed1471aad0bf6129875f0e310a9e2688ffe8513359c6ad82891ab20bf46b8901124210a26171805d1f1a13340548011202e35c42758d691ade020c20682890e5e1e947a68f150e223d2c22490b306a615a47bf4289815200440f681f71aae354c773828919ee121c3d087a31e2a1c6c7c8856902d20a9a17ec2e3061213ac6b48d6f01063e3426680bf0022363c67b80330e2a3e6c0f68d56850709f46ac87190ef602a417e8d63063a354c1b587fb050607ac6ab431d8e220bf46b1827d1ab21c643bd8737016631240fa828306a60db41b1814b0a9a154c8244283818602c41418e8b1f8635741b0906b1aad0bf613e8d5901860d9c7458fdf1ab90be6061806c85930b8c91880a900223d643b28f910e5a05a487c82a786a6057a14cc71b116a15341be8d6e8527354c0fa8768851f35848ee91911abe35841478d572462016c171829f052a33dc6ac847b1ada05f47c787111fbe35bc6ae81ad24890a3e074923109ce0a4c1538d5d0e221db414c828f1ab50a9e7738cf700da00d42388d64853302a47958f1106a63e1439e8d5285273b9c67b80e909ce0044180891f1eba01946a98d6708f635b487c85531f223f4c2439244851f004403184f50502357486c8d58851302a4008854d0a9e05840ca8d6c8507015c74591e51aba356404082eb00663cc20d6c1ed2229065e2f9821882d703ac1534147a35e356a084c7551eb209ca054c1471ace427c6b781ad01520d4c013816b1ab602ae1818278815305ac6ad81ad060602ac6a981f7028e359c2ad81971aaa042408380a901de009c624873f1eaa02040418d5d1ad209e432883790d4d06b60b58d5b0e7e358c14181471ace03bc0558d5305120d6c39d816b1ab607dc2ad81971aaa041c02c80a9004e3d540d68d5d05fa207c13c8d710706429c36286e3121d0a0e14481471ace03bc0558d5306b61d043d1816b1ab607dc2ad80a90506357c2249231001e3d52144c16b1ab602ac6a981f706a646cc6af8d6124620a2413e8cf71ab200cc26d416b851e357c0a38d6702d635c431c8293028e359c0558d5301de0bd417c8d5d1ac60d64383835a8527) (ReplayFast.packedGroup 6 0x6c7fb4d3b8d564ca2697c6af233134a62e58fda8a0b1bec2824d258ca61964276920e9a47036c7cc4d2181b60252684c04d1df1031e0638d2e99ef04c409a804f216903d60f780f49893136425185f51ebe4c1c417429980c208dc07c804d005a3b9410283a31ff60a640b04c178d3a47f2601c42b0b0a348a5f8d23f0da12fbe384856897d31be48418568979b1b0c8934b9d87824962456c661075222b49674af79dba470254acf7d03ae4b9a546c12b087e151a4d2c4370a85268e87f86cc93330454782485190a210124c0c5c9210d247e27381468e731ce485d490f980606e453048af8586032476448a79f3a057a451c1ed03d620b2377c0c10cee228c36e86d70ddd228e2de85b925920952447c913106719dc9304831974e16244cc48298cb2194c413c3010cf1207e89e867c8ff7199414947e98b9a150a39cc60d1d4a1842333c665221e1ce431e41719c2e37940b88d328bf702ac15041df8fb21fa40ef85fa87170f741c5463f8c7e17bc33385850ff62a7454b881d8cca4b123fdc6670b0a4bfc361907d15020edc4e046e787662a22333c7fb153615e455085ef102218fc1cc881714fa2aec35f86e7100e2a743328666900f1b0c93047e1843e1e82373c5ef10222a6c2bc8aa1102e29f455d86bf073218fc331866780f62adc33f866705223afc403463f8bde18fc2c2857910222a843738a7d0fc2205e1208281071d1f8631f85850ff51b9e31f85ef0b0a15e4550881106120e7455b8abb0d7e1f843738a9d1006201e3b789ce90071be469246f1864e2052333c61b1016199c40646e78b0a2aec55b839d00f615e455088a3114e0c242bb85ef0cca1bc492585db0dce177499085f1077e0b9428f829307fa3c3489b856b0a62033c0c484651a111bc630d86f08fc317bc40885770d862a7434f869d114a1f843fdd1f1139d1f861ce834b069a092413082590cde20dc1df8455240a0ff23e4c51f212918fe2f78a9b10222a5454b857f0b1601ec31f46f1906220cc333c7f30fea37fa31fc811073a186c3588309253245849498249007e208415087f704ce18f431f86630cce19948118a9d0f361e8c3788f4f0e363a2c86c806f1a750e36358838d0cf91eae950881d101913e626884f88e4b00ec21787250115123626784a509191e8618f840480071344001479d83d208522acc1770ab11e2e28c90888abb039c2ae47859c3a45440ad91028edf0ef41db8a888ed3390c3b48115023225923b4c98502262bf23b1c0db01311d7e1cc834a8ea713742f9854f089236642c640a18f361c4c22480a100d50f9e2b98ea30905042608483e6871303cc1c4474f89b243c239fc0bd015e142239ed05709a24182398d069090d1cbe07f92688e5b183c272856c86d303ec1b4471581b61c1e02380948dd70eec588467587762c9a320c5d3219517b65e88c168bd719748d345b18afe1acc83a8e888b0f189413642db8cbe0abc16d456989e619f227ac7f30efe456431544db885618a2258c44123b5114636b84ca889b09040268630808b013402281b0871f0cac1c78f0088470974120438b865609041c58f6d07fd08861108614883b00a400f813087d70fac08a811713c90fae513811315fd0f361e68a1f02262bda1e6c115022e27721e5cabf156213cc546436ba3c20dac2c4858b17390e7e4d18d9c86fb1b541ff436ba3c20dac5ed436f8a023ac21b5d1e10b0e2e921b4c1fb03950d962e88be886c72f342eb8bee86b72fc45e78c02863b07ec69042c9859226944c48579132d07461bf806303a2429c1c186c5063a07ec140828d04ee0a1c2ea82411fca072c0e6802901f60ffc36a86fb044e3b1406180db093e472425084cb08ea10ec1b0899b06b6353c6c68e2d22410d869a083611b2a05ec68b436182ea05bc683435b90220d6c164c2c925e626021adc3b912d10b262c2922a83a30dfc1998337059207421a7c69d0d4a0e0a164c1fb05910c761bf82c9850e0ff214cc62323d90a4e30d87c8851f23d4694428988762442141c5130b6109f632f8652845f3d3c11782e9054909c62bd927c84df197c157865884db125c81a426384c604bc1a742358dae1b542608fc90991065e0fd8e53014e4cd20a7c6a30d360e020a6c4d303f21e920a3c307221502a60b481352329029e07d81ca80230354821400d8cf213ac32c400b84fa358400582ef1ac60b8c1f5400b814e002c0068fc306c100360058ee7001a029c076909f029d003600580a701d60532005c00b1dce33dc0cb8d53001a35840b88f86801b002c0cb8d53014e030c7738cf7001a357c00887170e3202a43ab877b1aae0c2c0f483bd1d0502a61f68d608023029c0618ee71ec9003688e800b832e354c05380c31dce33dc6b181f50016357c0738d5702e200340a3400b814e030c7738cf700ae065c6a98d6303ea002c7a687650f4a1c440068d5b06b21cb2006c26f1dce33dc00680331ab208d405380b104f100360cb8d531ac607d47738cf700ae029c061800b0f4a1c44138400b84de358c0cb8d53014e02b40548081010600040068d5d1ad2002c6ac82370c3a359400887111e5606f47a98d5a8023029c0618ee719ee02a4008836d00d60d8418e400b84de065c6a98d6303ea029c0618ee719ee002c6ab83611e92356c1ac829304da11d46b2400b9dce33dc03f8d550016))) (q (q (ReplayFast.packedGroup 6 0x19402f85a10906109c882889d077a220a299c85f0fe20194031805f030622642418427072e0a8412488a10a6610ec412884d0b1615fc42b8853109e215442584f323421fec42d484d80c2017c365881b10461fcc3f6862f124a214c47688f51c2914ce1cb8183112e14cc42688f70b164adc317453380c2017c2c286cb10361fcc3de85330a721a2c086862d06c2214a450c6ad231a22a244bc3971f4a060c030805f0362043444b858524761f043e187e510461b2c8af86850c5a248a44bc897077a21d244cc47510be1fc4031805f11420e642cf8fa50542235443cc879077a226246ac2490aee1acc365881b0fe6239446a85770d661b2c40d87bd0b4a0e647e09335021a06847058f15077e23e2472c883218e221a46ac6cb10361fcc12483b711ce431c47248a18aee23542cb805f0306217c3f880b5015a018c00c83971f4a0a841248227012610141fe86d50dae1be41df84cb1a5e3efc36588a11c42206c27987f311da431c47748d58b52217c1cb8fb500420064099834c91531ad435888d490bf1fc442f8927072222a435a86cd10361ef4495839d0aee23a442388b1125200942d4892d22c63c12496c06500c2142c2ba492b80ca017c2418427117a4584460492991d2166c45888b31eae2192493c06300be0a8412488bd25322302436c689002d217e3f883bb11060ee442f8887253209241d991c910d923a62d28f8e8fe346b405bc06300c2017c1cb82a1049224ac4938929016e2364939918b077e19bc49640b7925224ac02f8063072e0a8412480b9016e018447483bf07fe1be449686790cca37ec3f848e9872e3e94452806300be0a84124866f125a200c1da88e89fab008400c91329fa71b5c2024fc38042006437d9141026522864448fa5077a22827e0c399266a06849664fbf90b2215c42d925910a929a62bf8a689f77233c3654f3580c2017c0108019027206ac02a4db5a69636d2107c20f1e693ed60328061238504562c481151cfd3ec6030805f0446169c2884fa580c6017c18c8fa49f53018402f8223036523ce479884f0af62132682c0631a0a36ca764c32d1d912bde2e290aa923b3cac388906291ff134422448fd8afe2bda47dc06500be458448e88fc91f3092447f88f911ee19bc47d4fa584ba0a827cec1ed04293e3e2cb85a100a923ce2c4858311e534f6030805f1a793e3635a89a29f0f186c96b4f838d424252748c2b3076129ce4e4929b14e5146628c8e909eff27341dd8a769efb1a9c1d488e29ecb0e742d28f649ef3169441248cf8d661ad44674f7189d649827b6cee50ca91f861ce87e0904b04b41cc88251ecb017c03081b0904b42f435283991eca20927b5c6530cb20c044714a8395060ef45014825951a20dc21b88249ecb0cbc85e4f57822a382a54fd2ff153e15ec5494f5594e216145354f53894a1ffa517ca3b145e17845274f01a0ba29442e58fe896272c147808b129e931b4c36d860c9e731b4c2024f31a4c20fa20d6c5f503593cbe26f844e96a71acc5a94f298b4217242a545499d1a152268ed1ed1a390b261b582c88f0f14c43a947479aca151a1e7c1f1079e0e843c38747037d209674688248a4f1a9c292c5270a4a00b273dce7b0cf6393a1b7c66106dd3c561cc83fc9a4f473c3cd44fb89aa19ec27d46f78dee40f4308891f0c19344625e8f98982709bc275908493cf0edc1d989e6976b2ed46098be70af22f12687cd111a4e07a46874f138cbe189415686549e230abc7f34b9b8af62e6a787c07f1f693c0e0198f429c33154407a41ad899e03540d68fdc874b080c1d28e189e032c9c2f08b069dff4aec6054ef98c4618946b24ee98d5240b2764c3d7075507160e290b895871b7432b4abf86ee02aa55bcab7157e2b0c3378aba8c8b126c764411987d6251408c89668b7f1a8432285be95030edc1de8a809dcf1dbc50483b5139d3b7626a8fa89d93170c2de4ec39d8603d2758c031019a05dc0354ea581020b847a64e83952618fc54c4e81a04600d46f04d619ac23efc2434e7f88564a0426d44c7898e3e942604247855a1894123407580ea0a8272bc51d026135c628e8d709ca716941444e438d6e174c3744e2d89e61a0a713c07b0b3e2102709c585225937fe204873c9b3b293c2c28a2a9b2f13ac24f41139c4e3a0451581131605362e014801f027120fe00c802100be20fa5b7cae3141604645b7497f80fe16b426c92f092c3095c12f802c879b0f344bf811912c12b4e5698d8b12b12b4e089811515a5365628b90ba9b1f363c6cb811502262c026c7c989128e04644b44d8b9b1627ec08b89349b170464089896c96d72dac503811915bd35c604881309adf0a8474582d485d70bbc1758e2e9adb48b41d983bb140d35ae08191a29ad32b541db89da96a71ad43578b528d831aec3608b629acf2f446024d65824a04ac01640c783ce031a48fc0e9123d15660f3855880ef0e7403b4109806a04220dec2ef0379358e26e91b49a1b02046864d6189ae46926afc4a323392a362d28a8c8443141c1104d5d89a2408a1b3c1fd06cd356e2e68efe9a5b0e446964915805e24522b8c5990ae117fe27185fe8aab05bc2aa45158a9e14523c4c3930f1114162e585049ab3171484648d180fa23424a8c51712a1355e1008f0e8973037c25c4d558d8e45c22d1c337264d13162d184c49aa7) (ReplayFast.packedGroup 6 0x1852031c3d9062e018a472c3d1080123661dd8b2e9187230c46c48e1876e2b6a46ec5830af6260a46cc9e10766280a46ac33725b9233e1de8ab4918f0b940a648c3876e0eec56d48c181f20e122d1c5a3265522f62eb857f0e1d22ce42382409163291c1dd8b1e844b08943d048ad81f604ca455ce7b1ce522a61068e14914b0e7444f48a18b122662407c1ff101e089a39cc5170b921ce22cac5951b291ce689885950e71018e1118062913f1bec8a0489d8b963aba3e5c1b90f9522661ce907a85ab1f5c16a41c79132071a44dc7e110bd1d7e32e8ee88ddf42bc4a68cf68a9309248a543998732152425284a31b01152672d84a91b050e666c28e6d094e3972022c3d71f822f34022411ba592046a022c3d7065a455c76491fb07321d7c86a8803259a4cd4022823705ea086c10f812306d200b424e86ee838f0f5c1cb854910064b340e38fb890cb0c7c432489980ca15261eb91fb1d920cb41cb8803259a42fc18b8196802f005c2a44897802e48ca293c0170a4d149600b8524912b005c68e4747802e1d1a448c0171df1223e00b8d089117005c4b04889802e3592443c0171a491bbe00b86ee9107005c48f4879802e223a43ac01711591cbe00b872e8f0b005c3c2486d802e3cf2434c0171ced187600b861c82d7005c0b54147802e051a432c0171f9d217e00b8912862b005c18a485b802e4d12424c0171091175600b85d4906f005c41b4859802e368242bc0172679215600b8a9090a7005c991484d802e4c7a425c0171f5d211e00b92fa908b005c9674843802e4b4241fc01722a9209600b8fbc8fe3005c87647d7802e37f2060c01701811eee00b8e98805b005c016476f802e3a3239ec62325c116f619690c084ab09542de47338cc23b1a385c68b09b51a1e2158c030d0a1a1c89c86288def29fc84741df8b1218ca0ebc5d103be44b477b87bb03ae1f5a0efc1db03be441a1c5c6c5071518ce53f92508ac30abc95c826e8aaf4254350828f8b8e125c13688e10b7909a600b85250e6600b2118c5c30d421a6c2dc864b21b9061e0c086a683070cec19681308303005c7f64141802e1bdc86e412d8b86184205cc123016b005c98540ad8b8e3fe2032d07d0d3a170c08d4063873a0ff2030c035019a465a02fc0171cd200b4746805588721fa2012c715026204d407f870c80470e9c0e6402181f2058200cd17d02c1005e0118319002e1fc402a8397004a005c010801900be226c099405f816a02b4030805f06c205042cd822680ab015403183bd10c9018e01183190ac101560118319236d009600b80630c66019401180190042005c031813100aa46fc2c180250172219438585a110e902e6749881b0f7a0eec7ab88e9116101968d6806380460e5c031829106a1018e011806305220902031c017004200640998529072e02b4011831901260194030805f00c62164452888b121623640a18df31a2e35d40178915010e1c4c478875b087637c4034c409085d018e00b80230612233c031857700d2215c42988fb10a901a62bb88cf00460c242c18909120a23ec4834063919e008c18c86cf1042208c38487430fda018c43483bd1129018e00b802306321fc400b8021003204cc08683970046018402f80690172018c10483f10302168411840b98b420a3a034c01700420064099810d072e02b40118319012602d4031806100be060c113828f02e2387c29f8d3d081201a41068ddb1af6061c3008143005e1cf2034c0230612222433f8639110d0096030805f06c20fdc69540179f6220fc011806100be0a6c18c8291017201a409681ab215200940dd801680d3008c18c8fb1030620fc3b785771b6a15fc4128069116504b600c80ad012605a4031806100be09a409680171086155c96683d70342396471e8d431bee47446c34843876621941de88908aaf155c45542698042006443a81391d7e210a05cc02305220c6414d8fb1107e1dbc0c1858504d2206c3de8529108a043485480b9002d2116862887890870edc46e42699f763bec36582690d66243241fc06500c247fa3b7c0230632229441f802306320a4414d8ebf0ede222a41fc3b9118d1a261cc85338df6088c20041bb8df206ea05cc6f9004a06ec79a40b78d52172432f9070804714cc23d80b7235a02dc29984f100ca018c02f80210032008c12480b902721a248b182a1072222a4366881b0fe61ef44218865117a22c442388c311823d5c2c48d0520da20fc1c648438d9a206c3f98065077622244418843110e21d42c48d0520da0e34385883f9db63732344c061073a20fa05cc023049202dc29980b91eca018c02f8fd5054102e601080190171008e05b8533004200644228023017304c434480550b9211c42a54023908a02dc29980b9015a018c02f8f651faa0a847d4886d0df214240118ee8908b02dc00c8021027214cc278806500c6018402f8845073a0a548b18d031b4e36946d58dad1b22033c1718175122e215c1c68854908b0064010813900c2017c41f83610c6718cc42347f1908a0ef442140b7872e017c03182a104923e9405b88a10d9a206c3f988e5077a2274863889e8a6714cc42f87f100ca018c030805f072e3e941508fb1114209244258fc3069a4cd4352869f0aea23cc365881b0fe61ef4472884d076e431c473484f8cba172c84c484d90a623dc7ab89049097)) (q (ReplayFast.packedGroup 6 0x2a8c55985b1155139b67738e5da61a20844e68a85077a0ed4384867f0cca282a72dc3170daa36d2711cebf06960cbc15a86a30d3e1a941a882411c4610047fe8e438ade11a42ba4e238daa1be46da4b7b8d3e11ec2328b7a9c4319746da4b7f87322dfa6cac5d3027d35361fe837d1ece132a6a5c38104f60ff26a3cd952619347e2ba818f0ad5346e762840507fa1be405f4279815e0fa2055c0ab1bf609e2680cd011a9a352c6a384a51ac133e668d8d1f095233e270fc2b1112d381e1208ebf07d137f6202888307fd2cf61b491fa954f442432c86d51e760df2550d28707a22a2645c837e932f130c59e45e1932e26742f089b694fb3d447b447cb92aa2a9c53e8a8915622a843e589ce967b0e6459e4dfb9b3a0ff25ecc85317b113262e684c89be712541cd4df190aa3b9432c865b0daa051c20241759c7a05d46f24ddb8cbe48da6c2d1b11f3603146c24d7f9afe3e426e6cf591c2236246fc8e7d1ca207bc8bc4db5801a19526d5cda71d5200343118ebc9b4f060432a4da5809e25826d0c34b065e17ea15ece291afa0af471748ad967e1002226c631089a22b49434d9d816202ec1134d9590361ef429c89c09b231aac19685269b070d340da81b10662086c0b34d81806200bc0054d7b819a08622fdc5fb07fd3056202880f07fd089637d82248f433d9c3d0809286cb08ac4578de686b70d941ad4bd9825e0d325a3cba502862d1a5e7c66123bd2d5e0a18b5696eb29541db8b7486b72f6460a85e106b50d965e7836506b502fe05f8f2c9aeb0d2c1a6804d1d651f8e30d8e7e8e171f8c366462980f614042418661116a130229bc7f30f7a18a434585368bb31c2c2ec4b0789e615a470a92070d0617e417381ed1e452bd65838af50afe2be26b5c33905560ec495980a6927724e42bd893a96931a2c7824b4596fe13cc5d84b438d3a40f25a0cb43168a2d247218b40930f0b9430f411982320fac4c346f18a1e1bc26b2c69f16f61154429494192820eec4b14d178d4a345a05cc32d0171071e02281c68d0f161434344fb81ae13ea360c6b30d81066e269819a842f035410b4003819a000a011c203004516fe36e85be9ab70dcc6b54d558a36356a395c05d0e5522be17188ae9a7f00a46aa4d3d86563ae2695c05921d134a61738edc8e6300d4398438982f60e223c5c5c70f1524ce0699072802307b4008419b83da066a48bc65f1c0d21262cd89328afb245c2be421783da085a2cec59d1091349654f83bd1247248c2c2857f14392a062cf856a93832a044fd83b5138125be438934702c525b64b6857b0b1225ba4b6c96d0b062d9268ecb9b24313466097884706a1345e197812f0962214a5eac5770c2e0b2241bc6190d464be4315439b8736214c41b40b5872e1a9428e851b01692e6e21f8437025e1dbc6984a35944e28d489589449517169c5cd4a87942e0ef45454a83944e0ef454c4a0795060ed478349cd950e281c1da89cc950f0edc1de8a8696fb4c145ea497392e6160c5be4d098b0a2aba41bc837004e02d244dc6f90d86226a167c2cf21a52e8e0b188710a3a47ba05cc39b01724cd25cdc39b04461a2459fd1f7040a1442094c26102512a4637d82231a5126565cd8ba30b12265219dca9106762d0a548c5850afe2cfa4eccf55077a27642c289de93772a444dd4b078b0a15ec5834d05944a16146f54d038446428a467c8cf14a533de18c88a49463288c7058a30981b1be442d8d189807165c8524bfd85c60c325eec43b09952f4e21f804d0a95005e3b789a5026200b421b8016934b16942a285a5134a22225e5d12d1c162f4a483cbcb120d2d2e58f858515f5249674582d6867715ec5a541c3924a16145ee41598676148c0ac81c302152f5e0aa91fe959b15bc22e857491f34a2c47c4a678d6a2b324d8c6b114cd0d8e1b185d317ad25965e185891361250e4b283bb12852a165fe89cb076e2a125fec3bd076a281254ecd9d077a2a725f6cbbf0b0a302a5e6cbc30b0a30425d0d29515f9242e711890a973f10fc21b885296f71a942b54a218b1228825a7c5a521692ad61dd928894cb0ef4532492f877224ba555c3b913752a461dc929e94cf1acc35a8b4e923f247c16b4a0387760ecc50249bd81b60b624ccc6631781264e3308ee8921f243c5bd495f948e0ef45554505a07e141442d495d9efe257c4ae4985930a0ed41db83b3137126164c28a67077626f24c2c3bd077227524c1c1a1034a10024b0d3190265257e19e83b91efd25761de89e4929f30345fe8c22925b1b3c40d87bd0efe494c1a2492b816202fc28443e5a2363bbc284415382a60f941bf492987260f6c0a9837e924f2d942bf8b66924b2ee42bf8ba6924749ec510491fa50a0b6246ec8dd1a7e2e7a48bc9171742160c4c249178b1215ec4c9491394620eec584490d8776280a485c9a10b0a260a484c5c30dbd241e77f8bec920b43241bf4053887e014a47dc5b90db61a9a47cd303176123de02382dc87c70f8c1f280c091cf0e041c283e3208104be09788e68883173421cc4410a8a150c21c88888883173428d876f111211042a548f5929e1512479c8f312ba160c57a48f38af616244af4831906215ec2c1898a91e341040d948ef886e00b2476c33307a2495c94348e9872a166c03d82231081239e093802c80c70e4411185a700f606cc0a980630f76) (ReplayFast.packedGroup 6 0xa04055438381da02ac130825907060f4405a85270f0a22aa293c0ed07a2049c055826104b20e5c2cb853d154209ec2ba43838a4e049c076835b0156098412e825907061a7434d88ab07b23b944e688ef0a8522ae09380ab072e22cc21b85430dae3f94969827b12090e0e1cb80ab068e0e0c1ed816105020e1224ac4952069149e29d8577024e02ac12e852710fb1ab412487cb9dce18b6365881b0fe6281c8638a848a4f02ac13083470d56061a1c1cd4b21920e0a1adc0ed01560d1c1cb835b1a7a35d429185270aee3872293c39701da0d6c69e85231a7602ac12e84c3940e20dc3f288211dce457c542435b81da02ac13082590b2e145c3c243498c46196a0e2c62303890c065528bab218e253c37441c58ca619641808aa681db2f44055834704b209841cb86ab01da1f2c09980ff01f61b240e2852710fa0ec432885c0838b03b4055834717a209843e5813301f61b2412e8249072e1aac4a681c5076225841df8651155e1aac36489610c3204cc07d8347076219340e283d3077e2de416485a9005204341248349084e110c316884b11560d6a1a4c2c902660d2411ac235109629f4261494d81da1f2c05582610d921aac4b080ab05922e4a43ecc150dae2532428c5ed1cf11f2e07686c9024e02ac12c83971a3202d41a386ab10a115d613481c5967a0ff2076cbd101560d1c12c825d04c20e5c39781c517fe04cc6ba80fb23f60efc0768249155e09242ba839f92164a641cf457596be03ec0868249261a206c40c87f30f7a3a541a4887d0cba15bc2ba869b08ae20a42428a870f952a965dd912d17ed0d2698688191d2a206c3de87f316be04341248349150e13ba54bc49b20b503b65e88bff015615dc0e28261026603ec8fd83bf04ba0e5c1a38d7504b21cbc086824908d203b443e865d155e15d65af930d103620643f987bd1d2a15d4543ca83119e2ecc5df4a8396be2d022bad30d10361fcc5d587bd1d2e198c2ba869b0ca612143e540ed97a22ffc0558577038a098409980fb23f60efc086825d049203b41a48ab70fc62f94300c6010cde2e7a3f1cb97183630843f18bc4869304341248b5f261a206c41187f30fda13bc1a488cf14ae0ef455c48cfa18e18ac5a48bc2869304341249259129a1b5c1a48209119e3c14345862b1722385460348cf944a0ef454b44ef95062a1c37b88ce81db02ac12e928f08d211ec23a8bd117fe15dc0e28261026603ec8fd83bf068e00a41cb8d7504b21cbc086824901da08241fa8ec5093e15d435684ef156e2a945ca8be5984a307c5e487e317312e56300868f0cca2f92300c3bd14b513be98684ab1036206441187f30f7a3a543f684ef16822fd45ca90c70c023042277c399150d03b6055825d17a22ffc947846908f611d42408577038a098409980fb23f60efc1a383b105fe2de41cb8d7504b21cbc086824901da03042ba86ad09de2adc5528c0917f22e7a604c3bd14c52fe63378bf889df4c3440d88210fe61ef438484ab090a13bc3318e97175619f45ca8bf596fe2ece8968bfa972b18bc86384a317292eae61190c7183912ae98688191d2a206c3de87ad0fe630245a084ab0c56431c345853517852d0692c8b411e0a44b4345862b17e92d065a08bb31de62eaa604d30d10361ef43e5c7cb077a2a0c8968a4097ff02ac13082590e5e0e5c0938d190b2e2ffc22a86d7240a0d220e2c0ab04c209645e8834704ba0e5c60a86d717fe04cc6ba81c5129a305468d81330dae1b542b68ebb08be11946048d4d201e3db2604c029093e20a20e2cbd1072e305405582590dae2ffc1a38d7504c204cc12e894d0e5e346c60a86d50dae04cc0e2802908d215d434d8c091b3a0ff48078ee521ed302688483e918123d9c1fe41c5805202ec7b081c52212302623a847b0cf2132c600c49f0cad2ffe1cb81271a3210dc9004be597ca30225fccbff135e36546074be58c822fe25e8c29101552e7e1de8a5497270974503825d106e1f945604b7987aa47ea560c821261a3b9a55dc363180217445f24ab386c63042557cab7154a2aa61de8a5b14aa19bc5314aa5877a297a316d30d105a206c3f987bd0c5a14e629c8bbe9547351c77348518c461a9a055c39706961a7c0558079106621422f6cbd10bda359c2e88bea90a30e5c1a5885106a2090405580730d4a3afc60a90270dae2e7c24085428957295c55c8b930956302a4e6c6dd1b69214614e80aa8b634c3472e8821139a2a14384925910a22a3c2798ab281570e5c1a58241065e16c405582a0953311542ba495796f20ed455d45b1872e3afc1a5832f062e0c6415a831f0d3e090435186a506a24b042d88ec5044e1d9c82881bb1d5223440f283091b6a43ac32d86dd0e7e16ec2b9917b090615d42bb84d59dce4c3472e881b104227345038a850fe61c24863906d0d0619fc01f84d50cca19a44ab8a8f236233e23e5cac1155e2a6477a8aa48b630c641cb8ebf06960cbc18b82b5063e090434f85b1003e1f2c419c85f0d3e20ca3e5c6a30d4a36d436a86dd08020e9405f85bb1d5243da2d8c31f072e0d2c351869f0d4a0d448138853173e16c442f84531ee210922d8c397069609041a89027173e0c5c18c8e231d7e0cbc15a83310d461a9472d8401077e0e9405f82131d520ad41848dab0cb61b7424285430aee39b43e5930d103227345428e95221e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa442388d011afe1c443c78d871ce612347374363865a0e5c75f83ab075a0ac41488f151fca087c54b8896838b02fc039832d017211545eb8029072e4cd475f85bd0252072c1d883ad05fe07141a8c4351be608d20e2c0bf065a01cc05c802908aa2f5c0e583ad077e0e5c75f82490b7a2abc03980bf0b7a04a419680b9005211545eb81cb075a0efc3558623072e4cd4015872f0d4e1ab47bc810d1d7e092425586cb090a206c40c85210fe61ef42778e95084e2a0c317853881db0e5c05f9335021a3afc12480730172188c01585bd065a3de409486ab0aee167c0d080ed1e2a0efc1ea83d30d9211d46c8916f046a0c0455b87e30c02149a091cf7b17f503b605f839705223afa05fc073072e02fc77e812304820964094802d01da02fc1208259072e3bf421181c51dca0e0a0e2c073017e090407681c50522188c7bc83971dfa048c086842300f6081c1be83631a4a3b9a103c623092a19646da841b082a24ac24141c580e60e5c05f8efd0246090412c8129005a01cc1cb80bf1dfa068412082590846188c0e284051e2a1b5477283d91b69071605f83971dfa01cc0c7857704820924195842304f60e1435687ca81db01cc40b80bf80e601ec1cb80bf01da360c2bb80bf01da0e5c1a8914904922b043f281c512ae431c5ba41c596a618b2076c397069a1a7c352807302520e6c22a8a80817f01cc094839b0c4600ac03d839701da09740e287e105220ffc2028ee5017e068424a83e51be2106c20a8482838b03b4103834704ba01cc094839b072e1aac36a8291038a1b248b7420780e604a41cd802b072e1154397859f040e1b5414892050809081e12e807302520e6c311802b00f60e5c10381c51be610542264207805200ac18b82c71b5503b6039807b072e03b418c865f039f249415040ed9d9e04340398129073600ac03d839701da1f8426a8309062e4cec0e78207115a086c06080731ef204a41cd86231d9e1a94229849906921094331842715462ed433f880b140e14dc4e0420780e604a41cd80ed00f61354311802b267612542bb81a113060efc773807300f6135418483970b61073e34f86a508aa347a076cecf0d3e1a9403981290736188c014802b00f61aac36a8f6b1be6106c20a849d0932073c10380ed089b120c4958307856a36d2076c1a1031e03b2103c6d50c4600ac7728655060e0032076cf15040e2192039c39700e64524076835104c218c499a834d04b204b42ba8ee704921bec2be8b53049218b20a3c2250df60ffc9698317043a0302039c0ed00e609640a385c3025a11322e1c0ed109e051c039834704ba09641cb82250df6170c2f08d3d1aea3f842df83db07b23b9406087bb06b613b42748ac30c191786076807304b204b22e1c07304ba03b412485770b363b9c697862c8b7f0ffc197c27b06fd051e039829701da01cc12c812d04ba051c130813301f60e5c1128347075a2154322884f1fc20ec41588b790f760efc01486fb14fa09243558291080a0cbc2e190710b7e180c55b899706b6115c32389470bc24a9c4bc464787322e1c50c8b83171a44a45cc45bf96be1aac076807304c2096409681330052051c12e80fb068e0ec44278fe1072e08941d688550c8a1bec1488405065e09241588b790f7629f408690710c060d6c22b88870b7e15f4365881b0fe61ef441b8a31077a254a2e1c6dd0c8e45a436493188b7f0e5c1cc8259025a213c11286ab20e2180c1ad8457110e20b4365881b0fe61ef441b8a3116fe38245c5432f8c920f9c3019070828f01cc13080ed04b204b409980ff01f60d1c355814722da170c36490990b7e1a9a0a3c397065e03b437d83ff00e6098412c812d0266097411280bf0052051c2808ea31be23b9c30c825d04922d7c455457d8afa2654418868f11b922ae7508a06828f22ac1cb832f01da1bec1ff807304c20964096813304ba3b942028225017e051c014860d0dba172c60048b383ee3842455c0ed00e6098412c812d02660d1c2cd86c90d5603fc353857717250cbe1488072825b17245cd80b5226901ce07686fb0d563b3c352869f0d460cbc68e896100e6135418c812c89ab09041cb8da0825b1aac76786a301da1a9419783971d7e090468e869f12c201cc00f8da50df60c5c99d84d5115602fc1f88611025a172c24f86790cb522ae18b82250df6100410e80c10f76120c27684e90cb520b62c4897289ab0e5c12080ed1d7e1aac76786a30d4a0cbc68e869f12c201cc18b882d12de4cec18480471b4a1bec2bb88ab074a0fc486688d103ca11ec30985cb09a922ae2bb8397048203b475f86ab1d9e1a8c352832f1a3a1a7c4b08073062e20b44b7933b008e369437d840120a2181c6eb88d1072e03b4184896f109e135243ec1b91dd920b6767869f0d4a0e5c112859b0ad6115c0608b7b043a183a2bac59b1ac903b61cb80ed069a15d499a8631017e02ac12e826104b23b9480783311b4e1b541488c148aeb0e5c076834d01560974351933504b215d415a85751b6a0a441be4575862e37ea293cc051732307c92e8bc886c7097412c8ee507b20efc1308249072e36d436e826910a20c0669786cb10323a5440d87bd0fe60c041b18bcb119e2efa1b1c82d24b20d8a1c1c291050224141fe435b852e120a076c0ab04ba03b41c1844d072e0d1c6ba835b0592149c43e83848a4f) (ReplayFast.packedGroup 6 0x2bdc36486a324f2425a364c26f1826127a347cf7310461fb441087090776291c44088851426294c5118585160d1a26213810d1e5115f63f9857c8d0b0eec914465b8766243232bc39311c909e605882788c8f2e047058b8484f309e420146458c364a8426d84f315f1190e2e28b4f2402259c1cd8b0c8c7f198c9a6460da3920c243578b230c7e268a2ecc60d0d5e472418485d923920c247b988210e121abc31689a31c5a18fe3328b208c5b2c8c3438afe8c1b170c90e8687244118062e18f7310361ef4357921d0dee09c42c48d6911d2178649883b712b1176657789a30cca2bb21cfcaff073e259a2e1c9d7076e2b422dfc24113c214b447045bda3922b6a2d8c3b9151d167621592470ded1666576842b15f914867e587630a41160646c8a568afb10ac2ec408793d2021c5794579877a0eec53a40f78cc603da2bac5170b321d1a2a3c6eb147114e64fe83bb15a90f361e6893c840f1b1c103453786322612293c6fb1edd148637d85c90c251446238926287830f0477944ef94de0ef44ee44d587760ecc4f544cb87762aaa261c42513bd12ae37d839d0446169c03d859d11591236226858908b32ad4951445387ce275a226c44d077624ba226c94b077a24c221ac681084b0ef41dd8a7088470f9c95a89d687cf0ef441e415582aa14421f2c3bb14350f861dd8a7a84ab125c2e3826f105202f412a42db922e012c16d41b5836a06c40fe816687bf125c2f58829025a139c26343d58df624221cfc5890ded045608a85890d0a1bda1cdc5810fb50e5e365881b0f7a1bdc50d8b89228a25ea1c5c84b09950b3e01e8a4a8093012416743838c361bc21b1c93f0b162882131c263143a144c50f435197be2ef2131c50f0a1a28b212dc2630696096c5ec434989e629a2198c51325d90cbe5268a290af228da196c9c713863a244e243018a023a8a147c51f24ed09f631f8ab084d309d413b830684c32bdc23a90ae84bb166c30742598caa195c311849e846b00b439780f90add08c648b804705b5081e54483ac80eb01d406041c788f2150a0e2cfc90981065e493857b0b0a2dc20bfc231212a0a3c5a1414788761efa0a1cbeb136e050c5b1412d816202cc33c412995762aca093cbb9174e424c5d740b9920e2dda05ace0505ad02ae4d989af123626aa049c14317cd01ce9998ffd0759011603986f9071601cc1cb8045012601ec2ce8a8a812701cc1cb8045044a071c05a82610156211c12c812d10a60d3405c86c30d5a1a6c07f80fb10f6043412e8d530126092437c884f1fc2049c1ef83e10dda3b943dd86550cb61b7424286130412051c85080670aee04a43168947133a26244b889ab10fa25e2094c62d16ea04a495885350f821f143f28745218e05fc5f1814316b9051e1f385770f9504a65148b6d15362e0c5d68b47010e06e46b941278df2051c33b86f48173449c42f83df07c202e205ac073072e01141128ecf0d3e20ca055c073072e0114112802b0052007c0968133069a1a7c05a409b87ca0d6a022c0730df20e5c04d8129008a1f841cd80b50d3e42fc7678207005602aa05ac6230056217c05a8677093209f205ad07d224e217c77281c481571bb4772819710b5026e04d80ab04ba01cc0e38ee6813702ac12e8073016a071c35682490136049c164862c824f02ac12e8073072e098405a869f069a071c12c8bd9024e10dc356869d0492081c3768ee51b4e1b742a185770c59081e37c829107fd071633b819789320d2205ac0730156097483e80b51dcd02fe22c8482816b01cc04d80b5059202ac83e825d049202fa05ac073072e02ac12e825920fa0984124809b0d562f6405a84370c461a9c1a385470aee02fe4d8862c813701cc05f809a81db1b0c81940bf8d86449c1f083df20fa226c05cc6771e61026e03986c320fa02ac12e8ee70d560e5c055825d00e60964130809b04921b0c83e80b9069a25841cf84c2817302ac13080730d86449c1f086a50662214c0af8a9881371aac2cb8bd91aca1cf2039c073072e026c44f8689062e169c03d8223036608141488e06813701cc094807b072e02fc2de80b91d7e4cd4015802901360f448689287056203b40cb8207031207142df420791ca071636b8268832f065c92a81b281db06840c7832f07f9026e05f80730172188c0158129040e0e0c0398f79013603b41038bb5017e0e5c75f824901724cd42de812900f607141df8b3f07aa0f4c10f8855093208d41808aa9156d0c065a98300840f03b405f8073017200ac1cb9335025201ec397832d093a0d8c10383a70b81081e014802b040e1b74134432d817e01cc19680b908aa2f5c355862302520e5c99a802b0e5e1a9c04d8ebf049200a42de8f7903960ec41d682ff06a20efc55783bf0d5a0c0654e8301084619bc332881f168a16144af44239a0a0ef431f8aac86030c041de8d091d050c066bb8dea813702fc03980b90c4600ac094809b06020e0e3648d908603026c0768397017e4cd40868ebf049201cc05c80290b7a0cb47bc812900f61aac0e28b3f23460f541e9821f1ece0fc41b488550762133422984991a2608d42e78fa30c860c042f68d8d1a9e373448a4235886a08d2180c3bf0601071619683ab075a0ac486a81970365026e0768397017e3afc03980b90c4616f4094807b02d2153422a81c50b56127429084350136)) (q (ReplayFast.packedGroup 6 0x1ec02282a105fa2bb20efc3bb1291045608a808703be0eec1dc82db003e27420efc115010e01144f483b7077a2b8c00f8a7a822b021c032811507660eec1dc8deb03be090400f89f884830eec1dc81df07660c6477d88230fda206474a88210e12206c3d686af04c6472483f85db1c2a38b42b4886b11460b9c78b41df9df6208c3f688191d2a208438486af008a257442e8861137e176c5838e151c5a15a410888a3258504560438045022a114c00f85c2822b3bec41187ed10323a54410870910361eb4357804500ca045415b831904c647246ed92210e5e021470a92071c5a13cc2ed866d20f212b406985d30616102c24787a70eed0456022895d0e7a13cc96c929c810f021c08a8169008a01940ef8b4b0d1e2fb20efc087008a13140438065008a2c7c5978b2b15d613cc96c8b28810f021c03281df067e0c641dd8deb0b0a090219fc1df008a019422c85850e79077e0438065022a05a402281df06320ecc1dd8deb067e123450d433f9df6101441187ed10421c2440d857d144e21dc4398b0683bf0eec1dc84590c6626fa043c04500ca04541ce862d03be1abc043836306320cfc5d087fd0fee1fd433287f3106a203433e86e50c8a17c45744363808a276219fc04500f61abc1508ba105fb099c30d86650c79021e3578045072e18d404341df964e2c0c3438af2822b011417e811503be29cc296865a83bf019419f811585fa0e44022813500ca04540ef8b1f16962bac8b38dc509e611ec6e142fd85fa01143f1831906c6472432d436380ca0bf419fc04507760d8c36888210e1237ac3f183b3067e0e7c1f2848d8c6628aa1cfc31900ca0e7c202d1c913f10e7e1b186330ad2199451242fd808a2b3c03281150d9a208c3f681df163e2d2c4b18aeb115227820efc0450fc601942ec81de8483472490f4221a0ba3e64241408784421162032c06504821bec0438cf70446195c4c242d591aa04e2043c06505aa0e4437d907b07a2021c32d85be85ab021c032824114e5021e0328241091a0bf403283910df6021c18c907b044a10141ec83db05aa13fc4c0408785fa01941c882410df6021c29083b9073d14861dc895d07761ae433289ca810f0e4411a85a10a421bec2ce8a7b12d62c4404385831b0d16764ae86b90cca4a7211ac5a10b921b1c2ca8951213a10dc098802704690bf6032824105fa12363628d2d20fa261217ec0650722090437d848d20f60efc1e8860105b635b41d983bb05fa4964502448d8b3a11641dd83b9091a47a45f8459d83be12342ce46018c02077a2cecf731036116453f84528a33088c1ce86fb00f6169c45644c594e618d432d43d394da0ef44ed439f8776274216ac83f05a90e5e90e86f70b85077e4b58b0303be2bca19fc3bb144e25140ef8a1684c701144ae831907a504565958aff13ca2bbc08a8966844318cc2294065844202dc032822119ee0c6402291c904c60bf690f85890d09098e2f085892439019611080b7044233dc02282fd0da2206c3de806522ce098c32d83bb261228c2131d16712c62bec4f0912b076e2c249848ada80cb0114110831919ee0bf4368881b0f7a1fcc40c83970776098c31d86b100c9098e49c859d126d01961dd83b30c76186c863833f0d220e7c90f80652612098a1cfc59d24ca283c03289f8872f1ef41cf859d072e256a1cfd1c924390e5e3de859d13ae170c8a2930915cd0bf61108cf7008a2d7c17e8943128233dc365881b0f7a1bec8b08977072e14644c5859d12f50e5e67b916112ee1b2c40d87f3218e00fc2cd84c5072e262a17ec045044233dc5af86cb10361ef417e859b073e459c51883bb15f644ac584439f844233dc17e859b008a2d7c365881b0f7a18ec94c9161007e0e7c2628397252228aa262c61b0d9620843fb8cf706320adc02286fb246a496496c8665238a07e41df92c50c7a017420182e501ae08ac10e86030c3e0c2c0b288930ef248dc7ac876520e2417403681bd18550e7e08c8647146a0eec1cf42fd844233dc022813506320adc26291671b8a36b46dd828b053e36cc685822b00660bf483144c5808a088418c8cf716be1b2c40d87bd026a0adc37d84c50c764a648b0803f0a32044c6e28dbb05160a7c6d98d0b05c6418c06788da8c7718ec1dd8a250b3a285231dcafd0b322fc228cc6cb10421fdc30d92d90cca458431d84f10d72109c222829f0905131602283d3a39235b2110c4c5044201142bb85c90df6237c4c089030a22087427f92190d4a14644c280c107a60eb2262c221098a202c11085a10a42361c37d85a10b9201144c087391cf2144437784ff08ca11fc5d18e5f2432399c6a18df70842156c06287311cdd088640587e50fb615dc111807b0366340c37d86150442184427f9125113e0c5c82047db808a1f6a405c0450df6202c2e488df0b42144410e83ed0a861a9428c83ad1309202e1ce87e5808a1f8e24687db88b229cc3198bf107ce47a41dc89d68f970e5471346c18a9a1b0224ac6230929015628d805480c3015c03047c5808a401202fc04700bd1f060f9897e8f7f03547b14025808e0092377c5c50ddd1d1e27783b9077627121f0c3e107724af21f0c3e113a11d160fd82128e7b10946f5472f90422fbc2e1462d8c5a2bba378c2af24191bae5388a6d20ee29ba16dc3bb0766282a00fc2af122e0b6c118801b003e) (ReplayFast.packedGroup 6 0x3b637d80ed0a09092e4f483b715c5046e08d80f707c2045437c875e824327544e989dd13c6276c1938330823703dc08a832d02420f844c283b9077611644e385850da2206c3de811b068a384c4be89ca82430cb407b8115024226e453d8a6b14e21614368881b130a1ef408d8a6f1c26076c96586ea82430cb44ec80f7065a26141f081150da2206c41087bd0fb21c241de84c312ba116443389d310c642b435a811b13ba143c70985b3253a186c94c881504960b04194868302421ea46af411b8b8e046a196c985022a03dc1f086fb0b964c3c7fc42838df63a7490c41cf873a01ec18c81ce81ef011407b41df812210f48a940f7822a3dcc40c8e950d5e0a0c19d80f703be0eec1db832d06c62f042e986630dd20efc9a68d6d0cca2b721b1c6af16464884306854906c50cb67b988191d2a2c6456b83630d46420496d8b1683bf03dc19d8283022a3dcc40c8e950d5e0cb41c68bc10ba6198c37483bf269a35b433281de871b3dcc40c8e95148227741d989ff06c61a8c84092db147d0d8e15784950cba0bf484288450cc6024494192c4865b0a0c1e240f786760a0c08a8f7310323a543a3895d01ee10945e086650af103de3a38f7310323a5440d87f30d022f0433280f70c321d8431540f79ee6206474a87470d022f04331865d10361f6407b85130a1e194c22c8485204a0cb41dc83d281ef2f0407b914e86770a0c08a833b067e48840328f83212a17ac28f8663225e22f429c433f892e155c2b0433b822a3e0c2e3865d0dc20f7a141c1150cba3dcc2e586fb04e23fe477486990d2a0cec548850105060bf46b6833f07661f341a4c3b713c50a0e22c844d0e8e261434c86af050649941e9859b1e910d1695684ee867f1abc19f83bb15a648742f08f7515ad0cfe35789d513fe27ec93289348677045437d85cb1ff21a5434c806505fa26ec2658a6485fb0abc8408c1321b62152032c4d500c9098e4f28b1915fe2c8c2c28e1304c6448a138c0ad0d2e4252131c1d3216108462eb8a2c8417175c90341df949227d451f83c11409045602281df022a00741249299077628520efc115003a092494c8aec822b04541dd81df022a007412483b704160ef494c8211253a090637c929915ba08fe1eb86f084232b3c5938b3914f62b8c75086cd0c322084384821084170074124929904161b3440d87f30c5e109c2cc85c9016e3ca490c85a117a60f8428e84ab0261082e35a8ac9159e4c2456241df8d5e045400e824907763dcc1db92991d42206c410881910460ef430c87f30e123a543f6862f084e10ac0ef8afd04162c8456e929d04232c3c2b4420b964629dc56f8643210a266458c41df803a2bf42ca8f290a32013472b9218822b0074124811503be082c108823f25321ad4366881b09ea368c086842715ee300c52c8a4914660d2451f423f803a092494c89f48423007412482110d6a1b3440d84f50d12368a108c0b70995082e00e824904160074124821113da1a1c4f8420b8416084635a92990d9a206c2be8a24841727dc4f6842b076618bc4f587f926121f0c13889ee822b045400e41df803a092494c86af0dc23dcc750881b0c321a2c34687f30efe1f643178427085604541d983b9068a04345128af71e52300c0ef8a05139628fc1378485229d077e50089c7147628bc2d7826e822b092494c89e2810f2d3441c8b54803b01dc8ab801c80cb2b141db89d2803b01dc37c804500ca021c1ce801d130a04541eb907d10064b342bb869f0d860c2410d807b12ba3b5c86a922f0362029c37a8d590cc63e3419d401d8df2007208ac39d0df201144c283d720fa200c356830912ba1b2c4108709227619fa043c04500ca021c0ef86350229077e910858b02a31a142f04115889a162c21a4087810e0c6415b807700ca472437c8045244235b408a86ad0d861b2c40c88230f021fb40a883b30776135434289f913fa0c8c778921b1c29054641187ed10421c2440d87ad008a178439785c30bf241fc7168e1505ce0834105821110c63c3208acd6d02a20ecc1dd86d113f20454410415194ce1b2c41085c3022b1c245f4408780ee01144c283d70df20194368882110461c243f6895d086a108c70a8f9f1c59007618c839d00f617ec00e823e80ef01dc0228a730632021c08a89e1076e16f208ac01f0cb501de1208065022a021c022807715e62e3c2c5857f12f62e240a885b080ef090408a808703be098c2bf807707760ee451c89d102a301ec28b8a8d02a208fe18c839d054235bc745809505ae1b543f041518f9635e438a8dda80ef0454131857f03be0e741208577010e1aa40228b3913d22cd458884f300f6145c0a88a8d255e0e7418c838d0542198c32f8ddb03020b5c32980951d1608fc03b426384820194022826283bf09040328115008a098c2c581df12d5098e33a8a4e84830cfc120811504c60eec50b8a150f5617c491a426385fa0cfc120808707660eec13184f30f56007c502433f848201941dd83c48483045404382fd067e162c18c86af008a0d8c577895b15da0e7412086650f561fdc2f8883523510d8e04382fd067e011413184f30f56278c1db801f15b90cfe0228065003e488217ec1150aee021c022806505fa1cf41dd83b912ba26fc27989cb0ff63b8421385d3216a271217ec065008a1cf44ae845309e601143d5929c8483))) (q (q (ReplayFast.packedGroup 6 0x2a8407bc6fb20f62612055c01700a604d4146839122ae03dc1df83d11f6e02ac1b0932f025202e66e2896d076623ca055c27701ee0f6c3dd83d10722455c05582870bde0efc05c81298226041621487828173341c6dc80b91b8502ae7db83bf020a0c641f89195015504163dd85ef1b1e370c6c78db91a0e02e6140847508d236a46de8dbf00660db42688f430e32128c3bd8dc11f8e38046e440178722014c37d86a90b42172400b8105024e23d409880f906fe0f6405c410580a609dc37d80f701730f6c3dd8980815702e405540f7850e149a00bc5c91a623ca434e851d087e076c00b405381ee04d48ab8053053a0e4407b85a9059237140298067020a04a416483bf1b1e044c2148e968253333c0938fe507fa0dfc0a78209027a22e40fe85bb003221443568e790d96266c4118743030903de082839100a601e407b86a9024e042e24081c6820b0a3402940f7872203dc18c82851542261207bced31fa5014e8ab805301ee0e44550853681ef0a1c02940b9849e2552029c10500a602e416485a9026a0e446a18e4f07a20f640858dc506f600c40ed90631f2e10d205cc39100a60a84124810507a20f6c35481270252008412483bf06a604ec7688213070a03dc35682d710021b3474f80b88253098422980f71fa5049e34e836281ef0efc7628227039a403c07483451a5e1b3440d87f30172394473a8e7d1c2246e433d890e817304a405c90c716f902e607b80b880a704141e883911f6e014c16485a9026a042e7278df704d207dc73c40538722014c7e9810b020a40341e8837906e209d41ed83d9024d0b5e2f6813f0155049e3548281130a48dc16b80470ede1a9c328811510960f5a08ac01d0689042e082805307a23edc1ed839104c207342154053820a09d41e883db07220fd4029811513261c540854115a0a2084c11e8329044e03a43af8115003a17b2029c10506f20dc413a83d107b60f6476287d700a5042e1408dda80a71aa47db828104c2014c0e6876f021504161c883fd1fca041448c837f054222e48648249250e16ec22982c90b5239e46e285ed133604a45898117076603dc5b441058722041409382c90b5239647278df703ea04d4134cdf71a860d4c1b08dc506ea03c488f41278722041495f834f1fca049c134845307220ff40fd92870e8a1aa4104837d050248dc0128715008e15dc93793190d5a0d1491087eb160a0b6c1dd821084d3049c1c8827706fa0ff414092371d8a1f5a093c391020a4afc1be83fd024e07ec134412787220ff47f2837d024d09a69438268824f09dc76287d7044e03a45ee82811d8a09dc33c822701d20e4400e895d07c21cf41f283c1263904161c88fe507fa22e486481fd02c204142dd8459059216a473c8e591c9e350c7078dc503f2266c58980cf05ca01fc01881171f362ea426c84d3024d11661c88fe507fa07f40b081052192114e9778544889b009c00d8264887b38dc26e8e3e88730e4437d8400886b38f472782e31a860a84067830b056e442490a8e4a85fb0bf48b344298232044c33287688217042c0c341159ca20454214442ba32a266c6a28e251c223f646e344299ca2393437f8e2a884b0fc421142118ba60842211c9bd123d0e7e363839e880b1adc33343f389ce20a21f2d1f125190f5e21d8fe887a7158c21443c5a3e223321e0c4f315e10ede1dd8946873f0cdc99f4397883a3552123c335048d0e3624c843725d10e0e45c85ba846b011411a43638d421a942d1434593ce2b841dd8a0886770cec53c83b515c10cee1dc86e686632c948f98b00865b2e642158bc8848f095c12341c58b9a07142644329809a099205fc0b30a0602fa193cddf00d10bf608981190cde1da2137c6fb0b36172c90142418b3603046f684570f0a496c352889483df0f4490441db804e0cd413a932a83af1c3472b8288839f16842e48045204a10ec386828906de18a46b8417f9f423e42090cf811229046e08d88b31ba9046e0f781f31bf1045606b80cf1a8103de6fa915e81db0efc33740ad8b9a169421c4065808a0192047c5011301019603286a90236045433085cd1d8e03dc05b875f011e02b41dd89f714c21ad436688210e1203b418483f30c7e19fa076c2af092a3c448e4809104922114750861905f902b607b811b00ca1aa408a86610b9a3b1c05b82db011f04544f48acf164e1b3440d88230fb20edc3f68ae3067e2c74056857f011d02b654a808fa04a2c42032c11b011e02b437c823f01da1ad403240ed81da02b408a86cd10361ef409083bb24420ecc90f858513fe44b44be8a0482431be413840ed822a02b40bf8115077613541d9921f0d6a27fc9328a910d0902b607b811501da048419f80ad0d6a1b3440d87bd077628ac5228a4f1c2625f452e41218cc2172c83886990d2a0bf2076c0f705b502b61dd89f6811f046c09086f9047e04840768115244248742c28bf1084e023c2c286d11036019435a81150cc202b41db8ad7048248f412481cf0bc102b64ea89dd0706278a047c6f9015a454c349808f10f1048607680f7022a27a45678b0304962c9c36682af067e161440d90db163a1ef43ec923d1c2625ac0ed81d720de2c44242859f04de158492d845710a903b608a86610b9641c434c869505fa045407b824b01da05fc032921d0d6a1b3440d8d69152214342f088a10241) (ReplayFast.packedGroup 6 0x1f406f8e3b1c7e134c1358245002109ae06f8e3b01861c443d784f7095238d422e8e3d08c234cc017826a848b015c03c8d3281d706646f240df81be03946be8d33048a03ac81842c584aa38ba075c0e91c2e0d1c16b8e4101ca03ac71880c3058a11941e043cb8a2a38fa1e0cf591a66015c3278e2f087a3a921d7c64f1c5d0b1671c82c5070f119471b42c5858a38f438887990707121c1bcc54f1c7d0b160748e1701be35f40758e31068e0b146d7846306f10b16389871f058a419a1bcce37048a0b5c72080e51a66015c06f8d7d01d638c4057843d0e221e647ac81231c5e0de42a68e3f017237941bec18f00410de624382f98c9e38e2122c0e51a66015c06f8d7d005e01f40748e1701d638c40578c9d02d205f40b8817706c638f46d7802101f215342b28e37087a38fc0f682f90e223d643cc89330246408c2248e331c5e38d420383d3048a013c01642d79c7e0b5c71a80eb1c620394699805701be35f40748e1709c207b48bc8f5920c904a66998e17206205a40b881771b5e00842a68565025238da1b8c08d0576444471742d781d638c417380e51a66015c06f8d7d005e01f40748e170186116c71b84df05ae38f41398711068e1e9216bc45b1c6e137c0758e3105ce0394699805701be35f4017807d01d2385c06180af05ae0dc48bc8f591e823ac40b4817106eb00846d7437181d20d1c70b42d781d2385c16b834783da38fa16bc45b1c6e137c0758e3105ce0394699805701be35f4017807d01d2385c06180af193a45e43d28f590eea3d04758816902e20d8c16b8daf0ac6159c0ad8e290a7e08ec434834717e50d8e70b8d3302e205dc7fd8dae86b7011457d42c7909a0e1a11ac045046a2cca158d081055e4d342b084950d3e0ebc86d84eb10be3aa443a427b8cbe0abc9a68561245e13ac12ec12d1d52247a120c391218508d61dd8a5a844b459c0328d8e84430eec52a42078816129c3a792f70115076e0d181d18a7e2fca051c6b11f0e4a4a00ac4df0c72028c8c08015000a3784225415d810240ba0a7cb6100ca2d6203ac86500e904a6811844f1cc618e471a4063808a026429b400b808a053c1ec83db00c6005c00583f10f760972005c04500c60e4400b8235026a053c1ed83d907ba0efc37d800b048e197c8618225018204a46308ea708ae166c13782410442489a005c09907221bec0a783bf07ba0f641ed8063008a005c11a815d03a2030409a812903b608f400582a0825304a46c741dba2d2115c2cd86dd24b636d20e8c0c10f7645a422b859b06b6172c8a884171cd505761c88224829f0e440a7853302a7011400b414f887208741c886fb029e1b741be831722d1053e21c821d07221bec0a9915701320ffc18b88650926053c00e815c829f09ec163814f1b69057602283910df641ec1e241538d8e0e4437d907b0132054c35286990d463dac36e837d08020c5c10e916882a70e4437d86c7214e0e040ae8277050e3f948b4409987a201141c8809900ee14cc00b86c720a623b203bc33322ae02641c890d105620acc296928707a207441be8fe5040e076c0a9807707220ff43b181fb008a198c029812d044e426c69786cd10323a541b1837506e20f821bac83b07310dc61f38a110bae28321b1ce751ce2362437284a5151e0ef450d420781320e448ab90d1056214b4103815382a6194a103c053025a197426341d185224a1c1e881db003a074492a828724e5074604c839122ae07420edc0450a5a0f120e8c5c702a6076a0d8c0450789054e350869b0b7223b204cc099050e02641c8928707a2054a04cc1d1250e0ccc8ab81b10df60e4402290d1056214b41e883fd0baa081c8538017043e225c249849b013201dc2f68e2b1cea39446c482c3079507461c883d103a20ff4103828124e5081e0d886d70da64344328833305624a1c92a915b0b6e126c1c1821f112d07461c8928707a209ec0a9c1ef06fe054c92a849b10c906c61e8839108024a1c1ff81fb10ca126c1b4849321a2192492a88ed24e607448458285036214cc2d285ce83df0f44199820703dd0d866c0806a865f248c197434f82c2215c0af432981b64a1217ec05d0106135c7a642db85c6471a16bc0d3052f0b0c185428d8daa1142134d04517e509962b2816284c317b403280ab8156241c5f04255846e0114132424f8df208fa0edc5c70cba09541ef41cd873a430a0e3c5a1051106162548ead054d048e0648ea481ef133c251882e81731cdc3cc855b09ba39148e940ab920e048a054c41d02622134460405389ce19e200bc017026a03dc0299157002e02ac05483d907b61eec14e83bf07222a840c28129090202e20c2c39106a6363c6d78db91b860b8c06b800b056e0c2c3bc8765238e0a5c6d4400b872236e46d78a5100160b8c1a982971b5222bc8e340f7872202ac55080f700a502a60298017015606141ed81c710ca13341f8831907b21eec1df83911542455c2f780a90252341c6e182911b5200742508f02815313346c78c611b5e341c6e18d9f024e0734054932e839b318445c837b02c2354c6cd88e31b5201fc0f38db700660ba48d841c780a6005c055818507b20f6c3dd83bf07222a848ab85ef0542092417e8d071b86071c05c839101562a841a241c79b72033c6d7847508d236f46df80351f8a13446e48f431c02128c6e041858722)) (q (ReplayFast.packedGroup 6 0x8546d7817102e6048c71e42bf9c7e156c2a883d11c6d0a962548f7720310a3e71f80df1c7606146be821704d338fc0f680df1c7617d403e84d301861d443ac87dd0f7217a427b86e3094a390471c864f05d609143d2805d1c6d061606f8e3b1c7e134c00080c3015e037406d8e170bea06141fe8255820607b46ad83730a9a057c2f381690f1a1d6410a418581be38ec71f80db1c2e17d406c80c31bca05c43ce87551eb20612114c46b1c6d07862ac8e0c82cf38f40b3817483b70004351869f0d4a02c464e82b705763df471741859f2634ca09cc0450271059e0b4817b266636bc1999050825334cc017807d01863e6a091c04501fa076a090c4cf1c71038e0538e0c80e315346ae400181be38ec71f80010be238f4010802388d238da010c0af016202cc06f8e3b1c7e17d470b87d71afa0384699802f01ce38c40108e39004613cc0388e4105ce0c3471d84a91c6a38c415b82c3057638a4717805104a9008e0108e39015e02c405980df1c7617d470b87d71afa01f40708d3300ae039c71884d300460aec717864f1c820b9c33d8d291e42177433987b6804702bc05880b301be38ec2fa8e170fae35f40708d3302421ffa010c0df1c7617d470b80af016202cc3eb8d7d01c234cc269840d01be38ec252848b07ae1ea2000ce3f004638dc0008d7d0042385c070800704d638e2003c0e11a6600bc00380df1c76134c7a1807181ce38c40708d3300fa017406f8e3b09a6030c05980af193a1284254864f0c9638d4717841522f60b8403887711e9e1dcc7ac8f8922ea40c400781f31bca05a40288e0d02020d3a038c2bb05c2017415290d9045238a430e83d7024607cc0fb8e0d02023792010c07d00ba037c71d84d3018607b403880111e9a1ebc01084f71a6612a423c8e3480e3001c06f8e3b09a601c469980e31c620b941708e331c5e04a43d987b11e961e9c3278e39081a1294243874f0912156c70685ab1bca0e9c6ab412981be38ec06184f7094a0be2038c00701be38ec26980c3005e008439087b309ee129471c864f1c5e0afc0f08088804300bc033820901be38ec0578c9d1e963d64818827302d205c40bb83631c7a36bc07c80210a9a1b1c2b18d5d11fe38d4203853f111e09a2003c0df1c76134c06180071c7210342528f1e800f39040038e3101c634cc0738e1700ba037c71d80af00e2059c41587b30f5e3d6409487dd206219c40cd816902e205dc2a6837482cf001c71880e71c2e07b40718d3301be38ec26980c3016619a433681851c6a04a43d987df09ee17a425085ab22f504a60578f4b1eb23cbc6b190310a9a37940b4817706e901c6699802f1c2e07b403e80df1c76134c06180af00223d343888f4b04e638f423a8128800f01f402e80df1c76134c06180b3015e3274173867b09f61efc3d987b10f5e385c7ac871f0f4a053478780e1001e07dc7198e0d1a6609ac6f2802f206238e4080837102d21284254815f117238d41bd8d1504761872000c0231c6e017471f80df1c76037406d8e311c2e000471c8083000e3904173867b0f7d001e71c80d91a66037c71d8e3f00e2001c71a407189a600d498840079c72103406d8e1703da0374718805d01be38ec26980c3000e38bc7528f4b0892153c0384007809638e406d8e1701ba38c406c80df1c76001c00782cb04a9003e69990e11c51001e206808303da017406f8e3b09a6030c0578c9d0e221c5c3cc89330eae1124719854d0ab604b46f282190dda19340b480188003036c70b81ed01ba38c402e80df1c76134c06180010e363d643dc8ea509f60a3a000c0db1c2e07b406e8e3100ba037c71d84d30186000427d8e410c9e38bc75280071e96003a003c0db1c2e03646998007081209cc71a807188ea38f2007c0df1c76037471884fb1c82134c06184f70942192c06d8e1703da036469980b3015e3274224854d0ab63794327812d1c5e1b8468687d30bd216ac210849f0d4e00a436281668003036c70b80d91a66017406f8e3b09a6030c3d987af1e960ebc00880011e1e003c0b481711c1a11242a688b8804738fc1e980231c7201c46be83af81ba0eba038ce3f07a6008c71c80711a66038c1d7ce3105ce0b84147c3af1c8101c60118e39014a037c71d84d301860a3c71880e71c2e01c46d7817703ba4074818428f851e1ecc1ebcf59122901c60118e39014a037c71d84d3018601c4388871b0fba1ee46e843c18a9a22d2038ce17005e019c05780712061008e06f8e3b09a602bc1e087b30f623d643d3871f004638c406e80e701c635f470b8d33094a473401790311b5e01c6139816902e238f42b280208047037c71d82e505c238cc71780711afa008c71a89150533118469940239ebe16ac2d680231c1901c671780df1c76327406c80db1a66385c03890e11d6205a40b88e291b5e0b2c14c43c181be38ec06184f709460f021e9c0df1c7638fc26982451afa036406e80db1a6638c41e9828f1c72117c07b8e3487a734cc02b8e1701be38ec26980c30f5e0004787816902fa05c47068e3d0aca22e2147c0df1c76030c27b84a1051d000602b87b30f5e3d64008800100d50a3e2b980df1c76327427d8e410c9622d4147812c87a3117471e424581be38ec71f84d3048a385c0708d33005e3d0c25483c188be38d216bc17b1b5d09ae699802f01be38ec2698d48848b) (ReplayFast.packedGroup 6 0x11a471e40a78052001c70b8001193a029c6d7817b07a1029e0b48715097a12fc8ef81fd08ba05d2014c029014e38d405d817508f234ca061c00102d2089a014c02902d2001c70b80bd83fa02c60a981648053001c70b81fd014e38d40b480c31ff636bc01485651c7a05ec14c40299afa001c70b81fd02d2030c7fd8daf006e4ccc70681d9017a00842a680cb1c6e01740148dd31c7100a60038e1703fa05a47fd8daf006e4ccc70681d902be03bc014801b004e0fc471981f11e4e38bc17a88430161030e6be80bd0186036206dc2fb09d63d7206ccdaf073e0d4c0038e1703fa05a464e8fb922620fc40f786311b1e38cc453875d066a38340ec874d1c5e0a4499d801d0cbe1572061c0a71c6a013c05e80071c2e030c20b84191a763b32061c04f07e20b1a05ec0a71c6a11e40538e35008a001c70b8d330542014405d8e3d02ea05ec7668dae8177029c23a8e34814f35f40538d3309520db4389871f20320ef43ff40af86ce3792053cd7d090211b471e90911c6d00862698e3e800f001c69980211bca05cc045408d89521c92010c0071a6600846d781790117120471e402182d2001c6998043008a3b2a003c20902d2019c0bb817d02e236bc71e80f91c7e001c2b28161117202f47068413116a38d471c84630b5a312471d400780ce08240be8e3d1c7e05dc6d7817101f203340b48e37000e383400c85290a7e084c71a803508120114098841d008e35f40ea82070e4a12a471c84a11d4638ea00cc0450269001e033820902fa38f421e80071c7e07b40bb8daf02e203e4066805702d2000410093331172229c2a680211afa01f400c820d24aa072488885ab07c638bc97885e705da1f4c72087b51fe213ac71d8e39094a13da010c13b014e0f8c2488706803322e42b1854d266638dc07c802f003238e401081d11c6a121c2538d92804315343638e37193a0d2c11d804d10d21f1471a82b71a4e408a00cc8b90ac64ccc36380f9193a45bc447834b00fa22e42a6820101f2015c00081d11c6a408c3cd8f4b0e3e3d3480c82df10da38ea003c067041205f471e8e3f03da05dc6d7817101f2033402b8169193a1a7c35180211afa01f4017808d06a60dcc19983350656074471a80af1c6e10f400c800720b23832003c02f1c7e07b406681d5040e001c71c401981760b7c00c8f4d0a9a3d2c8114007836e38cc0178e3f00ae022c0588e2f05d6001a058c07d056a193c15b8e4101120bcc79940af8aca22e470681d5040e02a645a8e38811b00846be8067041205f471e81771b5e05c407c8169266621c4132854d1c6e10f4045ce0d1c7e020471a804f0a7e04dc4298407082a112471c879b0b5a232a040c40919fe1122010c6a30d3e019c104817d1c7a05dc6d7817102d23274023802110e2165c4b04021808e03e48f34007874201fc2ef83a100fe06fc1e7874b0bc5000605780010d3e001c70b80211afa0364699808102d205dc1b18daf0656011c0544081804235f406c8d331c7e001c70b81ed01be38ec2fa80c31f663e4a010ce3f000e385c06f8e3b0bea134c061802109ee1ed43ab8217011636bc0038e17010202bc0ea80e28043037c71d84a9004238d2045c0df1c7638fc0038e170bea134c061803703ba0a9471a80211eee022a010c08101be38ec05984a1094a45ec71c40079c7e000405980af01621f5c0738d7d1c62036c6d780070e92008415b82bb03b638bc70681f304860ad40ec80f3200d00860038721015e02c405987d71afa0384699802f0102037c71d80c30e063d4c0468e351c7212848bd400781b636bc05780b101661f5c6be80e11a6638fc0008f4b1eb240c40b6817b1bca38f4081836704aa153471b8021090e001a06dc0811c7e0da470681f30002036c11c80af016202cc3eb8d7d00fa0384699802f01ce38c406f8e3b1c7e134c48a8d850e260b9417382e10e3e38cc7208e2f07460ad432782b71ea638e206dc0af016202cc3eb8d7d00fa0384699802f01ce38c406f8e3b1c7e134c71489151b0a0b0c38982e705c21c7c7208e2f1ea60be2040c5ab0246020470680db1afa07540ec8e171b5e038407380dd009a0a8206ec0010b56048c0408e0d01b635f40ec8daf01fa084c09c40db80021a942d5808104261704706812301b6385c0e98daf01fa011c734849d10a5020606f8e3b1c7e134c00080af020e0e940e48e3307520ccc0fc8e2f010235f406c80dd01b634cc7188e171a1a17d43ab8d7b02d20d8a040c0010246041c05781c9075238bc04083a51c660bac71f81f901be38ec06181291a66038470b85f504d2077410c8daf02d2010c0c1412981be38ec71f84d3005e46c2091c0df1c7638fc00080c3030a35f403e81231c2e03840738d331c62015c01781290be2008471e8e37048a09546f2828f11d638340ed826b011238cc463871c851f0f5c3a4426b874a000212ac1030aca0d9a122c0211c6e38fc06f8e3b0be238f400081f303ee07e47068de51c660dcc86b41298246385c07081851afa38fc09480a5048a09ac71b8007800e38e2094c0c301be38ec71f84d3030a35f40918e1701c234cc0738e3104aa0a9471a80010bce153415f8de51ab638cc172812884ab0f5c3ef4123830a35f406f8e3b1c7e134c00080c3015e08242fa81ed051e38cc12a8de5054a38d415f85e70fbe1e3439d875920be)))) (q (q (q (ReplayFast.packedGroup 6 0x179c706810b8b560da2073c0d11fe5008e001800f00460064104913e804700ec71a800f01f2008a06ec0d5000e05fa01dc0031c7a38ec00780071c7e17c4269803b1c2e03746f2818b1a6603866e5871b0f72042a06ec1ed01aa134c2f880070aa2039c0cd85e70b5603747068e190e821ee407040dd800e03ec06e81cb09ee080c3d98d2b1c661cec1e3814a81cf03543e987b501c3037427b403b9c7638fc26980031c7a17c40038001007637942a880e103ee38341b481fb0b56089c2f3819d0fbe34cc7ac8dca81c338fc0018e3d1c7600ec6f28551000e38640738ec11c6e1c5c6e5846d1a6500ee000818901c1000e71d803b0342068c70b8d33000638dc22e8e351c7e001c6e5871b0f7217d4269810b81ba20ba001c03b0342385c0c78de5034634cc71d82330005041e69980071fc5039e7618d5c81bb000425081068077003c00c4023808a3992007c0231c7a003c71d803b01ce38d40858e3706f20372085c00708da34cc6e5871b0f7201a4054c0f70151037601180e71c6a38f40078e3b0a52001c06e8e3708da34cc0858dca81bb039c71a80231c7a003c71d8529000e357406e879e81cf008c71e800f1c7614a4000843b08f2117c6998e3701ce02ee1bc8007024500ee0078023017638dc812854d1c7a38ec294800700021c1c6be803b1c6a11e469980dd1f4d00ee6ae803b09520c9a05dd0251c7614a4003800108da117c6998e35216a00d46e585730e0e1c4c71c83990eb602ea091d03102171c5c06ec7930b1a01a62f88e3e8047003c71d85290a7e14ec29e8e3501ba1284011810b1a65008e00380351b961c4c3ad80690045037629f8e35001e38ec294800708d238dc2048123025234cc01a80dd1b9504a629e853b0215048e29f8e350002041e25480e78e0e35f2071cdcb0946102c06ed19f0e25003e071847b001e14a471e8e3908fe119469980dd1c6d038e007800109c6142206ece3f081a001c2a787530102385c38a8d7c818736642c740bb881610ba040cac72061003e250800f017606840408e168177119471e843b1c6a003c3f484a10a52001c71b84090176379460b85531c7e02e43c887cf085a01942c740bb800e0624053ce170ea638fa007c4a1001e385c040843b193a38d43f4851701fe049c0b18de5014e11fc69940a79c7a1284294803504e61c4438987370eb610bc00988050aa238fa040c52908fa14fc6998e35019a00d4003846300d638dc389875b00d1003e2508529000e10ec8128e3521923794007847d08c634cc71b803500d21e44014c0b91c7d003e81284fd000e000438690b70d3a38fc42f899a800f001c70b80a71a6602040ba8e3d02f636bc3b380f903fa003c71d8001017613fc061802907c60722014c0dd1c62001c70b80a71a6602040ba81fd001e38ec05d84ff0002030c3f88e2f05c238fc2f78e3d02f636bc864854d0ece00a46be80c500ae05a464e8e0d22da1f0471c8d3f0601030e0078e3b000e385c05d8e3f0a0217bc06e8e31014e34cc04081751c7a05ec6d790c90a9a1d9c07c81fd005235f4062805702d238cc453891926360b9406140e183fa089a06ec0071c2e029c699808102ea07f40078e3b000202ec28084ff104a0fc40038e171c7e17bc0538d33010205d471e817b1b5e43242a6876701f207f40148d7d018a015c0b48e33114e246498d82eb0187059c43d85731c1a1f0471c40bb800e385c0538d33010205d40fe80c2810300a46be80a71a66003c71d80071c2e05a40008607044e07f471f8de508c611bc71b843d1c6a156c04040a7801e11fc71d409d826a04c407f85428053003c71d80071c2e05a400080291a66027411386071c7a05ec6d785010e2902760148d3300ae003c71d84b91c6a001c70b816903ca07ec0ff81fd1c1a38fc7198de500fe05b46d7841f0e2a38c425084b3019e0b9471c840b09b21ca43a74029801e38ec0038e1702d2010482e847d008a140471e81d7026a3adc6d7816f1bc9003e0038e1702d20004014800f013a34cc82e8a5106323b5204ec00f0052001c70b81690002027411386030b9638f438382d6813b003c01480071c2e05a40ff81fd1bca05b47f2841f1b5d003e0538e3709a200a40038e1702d2000464e80dd0bde038c06f80bb1a66027407081690002001c70b80dd01c602ec04e80a50df6327401480df056e477c16982d11c62236c00740e38052001c70b816903fe07f41bf80e320ba29440e78045044a04d46d740e3800e385c0fe8de5005205a4699817502da18246d787151ece22742d08134817703742f780a71c6e134401480071c2e05a40008c9d043a037c69980d1017603867b3876322e636bc250801b009605b427b8e351bca1ecc20481611e96153422440bb993a00040b480071c2e00a406e821d01be34cc06886fb014e38dc268805d05a6477c71482cd05a202ea06fd05d179e294206ec0a71c6e017401480071c2e05a4000822703ca07ec0ff8e0d1c7e38cc03f80dd14a240a415b89871c6103760538e37000e385c0008169044e07f46f281fb1c1a01fc0f28ec51b3a01740148c9d1a6605b46d787151ece107c25087331c6234a433c8e4081b307cc71f40bb9c621e5c71740a788da00a40038e17017636bc7b380470e2a34cc0538169000203640fe8eb50506089a06ccd3308d205d205dcd3302f6) (ReplayFast.packedGroup 6 0x17c471c800709d213ac71b8e410a9e3cbc31b866511fe164433486cd0bca103c7878eea80a338f40098e3b0be234cc2698007000636bc018806b0e361ee427b84a122f616ac6998e3d1c76000c6d78007006201ac38887dd0f3217c42698e5508be38dc2a788ff089e179c2f2841103f2101201bc0031b5e07f410081e11c2d004e71e80031b5e34cc018800700d61c443cc84711c6a14541c34009801238c405d8d3300e2004c028800710260adc15d82c4801302ec6998071002601440018daf011a03c46f2800901de38ec0658037000e00040859031094a3d6471c8859046e38fc71784d301ee385c06d83f11c8238cc0fc815c8027000c6d7808d01e237940798e0d040203bc71480ff00260b0c718807b00c6057a009c0ff000636bc04680f31c1a03c46f2801300e238ec065803701121c847a5846100f638dc45c854d11fd03fe07f8d33000e204a07fc0ff1a66000c6d7808d01e237940798e0d0402004c0778e3b019600dc042800700020af4412806b0e221c4c3cc871f21ea38e42748e371c7e23fc07b854d0a9e385c1b38e3c811b000c6d78037000e02ec699808d206102ee23c807080d301a427b408d8176204a038ce3b1c6a406439087351e96001c81d8d33000636bc01b81371c7a02342978071023a08a480c87210f2a3d2c38e84a900fa01742048d5d054e10c437e86bd049a0c9478c4071800636bc07880f31bca38340cc9185117201c471b408da0321c8439a80cb006e0234009811e826f40643908735019614c48058013011904ce0018daf000e15342b28def1bc903fe6998e29000e4c4c71840f7800636bc0ee85f502c103d676080eba3a638fa073c0031b5e38340ec8d33018a001c0008e3520760e2471d8e3d09c60386303850881771c4c78d83b9023902e605c847d1a6502e605d8e37000636bc0038001019a031c38887170f321d5c07081dd1afa12e47e58e351c7e10f420480b9089237942a6820120b2435443682af249d038627180010a12001c2f783470429031e0018eb11b5d02ee0018daf000e11f46998031019a3fd471b847d1a6603340018daf006238340f381d30aee13c42428007042a11bc03585591c6a1c4484980a98f3210f481140678a9a156c03388b91bc9019e2a7855b01d638f200cc45f003100ee942801c8053372c7d080f68043020c26784a31d55006671a8e3b0bde001c2368d331b961c6c3dc80a88007000c0b3803b1c6a00646f280291c76019c0c58d3300420382033c5952192183a014c029070d006601d8e3502ce38f4003801901f638340338d33006a05c409d40678032000c0b3803b01fe42ec0a54019827a02ec706801900ce34cc021804524e9019e70b803b1c6a059c71e80030bde001c0008067009e06cc38b8757018e35f40238f090e0e04cc09880551a2e096a00cce3f017638340b38e3d000617bc00385511c321d0476087d50e2e163429480e71a66067400c40e7807638d400180070002372c8188e3b1afa182c7848707113a39a205dc0bb20a200ec0b38369216a029c1118002817738fc0fb81671c7a00a471b803b1c6a000c2f780071c2e183c2338d33009e1c5c3ab8d7a814f04d4099804d1d7d013e01a82728053059c71e80030bde001c0278529014e379446b80290f9d029e001804f0076059c2ca85291c6a102471e80072192029a027c04f0006059c01d84450a02120c0ba8018809f00043838d7d088a02ec6f2843d009d02ee0b38e3d007638d4003818b1a6640c438887990795013e0b38e3d007638d400185ef000e154c811879f1d821e4c07a85911c1a007407d81388077059c71e800708be38dc01d8e3b097235f40278e390176039c69940bb807604da027c03b1c7611cc6998415095e12e46be845f1c6e013c00390310e2e1e4c05d8529088502ee0b38e3d000617bc00383790b1900ee22f8e3702ce38f4003800109a202ec0b987b30f5e3d640b78e3902f235f48188d33031600640ce8de51c2e154c0f4803a82f312d4383417388be38dc05d817309a2013c00185ef02f234cc06884f70942110a0bcc45f0176052a0b9c0451b1505be0b38e3d1e960e0a05dc5291c6e11e469980d102de059c71e8173017635f20bac19d0c2905ce25c8e3b00021c1c00185ef01a20482011c00708c234cc068802282e31c4439b8e191c7d05be08387b282cf000c2d085a70031038600185ef000e03820b1c4731a65048625084b5024213da0b0c0c5000e40c438b8e3f0eae3e720a9c46f1c7904de2398e3a821740c40629038801f2bd419840038216000c000800f09661c1a007c00f026e34cc0a5c07b0031052603d82c8826f04dc71a800308ca38dc6be800720621c443cc847b079638f209cc04523e9042e001810b024711ec71e410b801e042c0c58d331c72000c00384651c6e048c023800f021603e409c410b9c7204dc71a8003000e00046f2847b08ca11fc71e8e371a66154c01a8081090e35f43cf87a30e0e3b0438d84a101ea09cc6b08e0d0216385a09dcd33000e01ba09bc471000504a625c8d7c824735f4073c3790101000e0018e3e80771e6439b844900260522011c4a1096a38e4267901e800738ec26980031c7a17c401d8e35009e003c00380231c2e3ad46f285510246039c6998461033a15b44c740e7800e039a091c55103ee001c39b87dd1c32)) (q (ReplayFast.packedGroup 6 0xee82e80df097a3c0201bc0231c76004c71c8e3709ae010469940238036006471b80091c2e004c71c80031b5e001c01185ef0c0e181471e8e3f006e00ec0c88d33010235f424384b90f3e38d43c990e48077002470b81fd002638e40018daf000e05940af9333213a414c0818e0d069a16b41e640378012385c01186070032327401d80370012385c011803b22ae000c31886070c0a36bc84e931b0226363c1df81048077002470b80231c7e181c71e801b003238dc0098e39000e00040c88d33010235f428092850111008e00d80091c2e00640fe80131c7238dc20680031b5e001c0008eb7044e34cc0ca80311c7a02046be8487014212e43cf875b1c6a1e4c1ab8531094200ec2c7401b9c6e008c00d4037824e00da020c0091c2e004c71c80031b5e001c01880d1005201ac71a871b0f7213dc25084a51a4635f201bc00323de38f40048e1703fa004c6d7800702ca22e494386311c1a34e46c7893b131a06e44b640238a9a002470b801903fa0654058401b86f238f200cce371bca08cc6f280131c7238dc24380031b5e03c400380f50f3d002671f80191c7617d406a80131c7213640018daf000e006c71b80091c6a00f420584a3005213dc69987b308d61e541aa8e3c8013006c71b8019001235f471f8e3b0bea00040118f98803700640048d7d1c7e38ec2fa80d5002638e4000840d008238d401b8e3d0a9e23fc7a5801a8083004c71c840d1c7e006471d85f501aa136400384a3005213dc69987b300a23d2c47f4037803200246be8e3f1c7617d406a800108ee041c00dc7b30035006671f81ed002638e40018daf000e010471a803d006e006423e84631a6638dc066806b1eb20bf200cce3d002638e404180411c6a38fc26c81ed006e006469980031b5e14c4205800708ce1d4c71b40379c7e013c01b80491a65014671f854f01150126233847d1c6e153c71e4037809e0b7c71f8049006e38dc2a78122806f000c6d7800108c6139471e85551bca03040098e39040217f401b404f813e013c69980031b5e010471a803d002638e471f84d9000e01ac38887170f321e4c8118e3708c638f42f990e4809f004c71c80411c6a102c71f80031b5e001c233847d1c6e1e1c71e40499d821c5c063404182a6010471f81ed000636bc2f98163006209cc7ad8fee8083000c6d781dd0251006e0908f988033015c0668f0b009d00260018daf03ba0022009c0031b5e004c00c8e17003635f40ee800908c6006c6be80191c2e000c6d781dd0012010471a803d0026001c05c84a108fa042c699401b803612cc71d80191c2e38fc2fa84d3009238dc06a84a1002613dc23580dd1a65012600d84b31c76010471a84d10032385c06a84a1000636bc0038e3f009207b42fa821509ee074c3d980dd1c1a3d2c69980671ab9006e00c8e17003638ec06a80031b5e001c71f81ed0bea475c024c007008238d43aa8f5900c5006e00c8e170026118c05c4019802600040248d7d0032138c25980e0803338ec02c8019116a38da00cc007008238d40288d331b961c6c3dc87110f323d64068805700b201246be8013054e01c46f28367003207f400d8e0d00fe036426880011e9a0b7c06084eb1c82057433482e71c5e13e471884a1012d01c6009805900e2001c0208e3500a234cc6e587110e6e03aa038c0031b5e03bc07880ae80b3010471a800700b21c44031cdcb00a234ca02cc54d008238d400987990e6e357471b81331c7d014624080128093010471a8013000636bc024854d00a2069c02c8e3708fa38ec00480cb0952357426881d91e9638343d990ef06390166028846b002501460248085008238d400980071a6603140288e3f02663b0438b8f3680a334cc2a680411c6a000c0038e3706c202a438840498006004c0208daf009238340ec800908fa34cc71a803d000e042c25080e68093010471a8013000636bc00380191bca03c471f805100b238dc21e804880b3118c0094051802600646f28e3f03ee000c6d780f100b201f40208e35007a001c0008e3b019601442698e3709d2225c23582df1e1604ea028c4d10093474c2ad87410f46408a020c475002500660808366802701240288d7d0026010471f80631c1a38f40018daf000e000404a84b3096a244471d8e350be214c4038858d0a9a154400c8de5065e3adc0e98e1680e317c426980410002025425087d10f6613dc06b90291c6101260288d7d0026010471f8e3d000636bc0008e370a9e025425084b3096a38ec71a8d5d1bbe0d5a009ce3f00a235f471e84851a66004c03880cf1c7638c42598465009238dc044c54f000636bc00384b9003a38d429880c30a29018e71f80511afa12140318e3b00e2010471e85f109a6000c6d780070002417425084b51c6a00f4298808909ee1ecc7a5873b0f2a1f4428a8555085e10cc2c98e371bca101c03284e920b2070442688e68113018c71d80511afa1214038905d096e29443308c9d01aa035c70b83fb1c6101c669980d10025018e0288d7d090a32742598e3f00c616d482e8fcb1a66004c06780cd1c62385c32f83fa80c701441908d7c80a3121403180511c7d018e23f80031b5e078c00440519a660314009ce3d1c72000c6d78d330062015c00380131c7617c4269806b1caa1c4438b87990f26018c0288e350a6214542c683c11c6d018e3ee879909a6) (ReplayFast.packedGroup 6 0x5b40538c6d0aca11ec23a80f5999233346ff8cc681d7167c03d808d1a6e2192073c22b1e3a400a072c225015d038e6188c3d0c72311a059c0c9052d02c61458cce81430ce4748405180a2022e05080b10115028602291570141022e0228d2d011502c68ab8065008a093c5394097812e28bc1088a3880871994370861b06a6010c0049235103a4a643c1882105b61fdc3848765238a4a8426880d701a1000e00186cd0d621acc05883b301322dca058c6cd008a000c35886b31615010e02286cd1ee61acc2a38003a2ae000c05886cd0d623dcc55e802b1831000e8ab80030da21b343588f731799000e7b986cd0d62455c36889650df61b442bb86cd0d5a088c1c98157035e2104396804301c602cc001828501ca1e2406040e3871e0b52001c8410c2e09fc00140cb8196475203ec07d1dc5018603e8060802301f400840e180fa1caa06fc07d0299037603e87be81b701f479240d980fa3e6a06ac07d2231034603e9112819701f438040c780fa1bf2061c07d1f1102ee03e87a4817301f47a640b580fa0c3a053c0a7199d02ce18182f707f9029e1a08c608127024c0a7409b85fe20fc478408f884e0e2a03ec045011e21bc01d807c811f22fc1dd888480fb011444683bb119100b6022803b130900ae0228065056e02644c2401f808a00ac21f807d0162026c032801f25fa04c407e80fb212e0d1200fc0b1013601940158045087e10dc2e2801f011e00b40538344803f02c405a802b204a007c18c86d70dba0b746888d2304f1023e01585410b8a1b7405a80b10136019402284370b2e409428b8319068a0abc3648159123e023c0598258816b026c0588065008a1b0c83e83448137011403e85970dde00ac21b807d0b2e4094058851701360abc36486a30d360ec4999856e81370114461408f8d3615ac0968457062a247a015c045016200ac361907d068a022e03288c2805700ac14a8595180601f4015804d026203ec18c8ed1240202c47e98fe5212e203a015c31924021b748128c030b2e42d416e905d0976120c22a802b046204bc08a407d81162d3c812807d005700ac05c407d811615d41ce808b18064804448807d08aa1b5c2ca8597204a026c045920118061b7428b8595151a409405880b511220aa4156857508aa4b7c745808f00f60a8418d873f10d902e632f86250175022e06180b9204a02c436b865f039a348c0ff83f1084a087c78882a901160fa205cc0b90187197c21b8517151a1aa497e8ec7024a0604016865f086e40941568f130cb2030c24d825c81770ab406140b98dae2262058c04501620cd419b80b90176031c016841b0ae204c2063c0b1066a0cdc05d802d086e02ec0588335066e1a8c96f802c8177409402280b1066602e40268114817302e412f80ba818719546cb8658817702e428b8045096202c41998114817302c419b8335005a10dc60140b18172165c85285170d8e1aa4058843f030d02e6363804522ba189431180bb0632145c3548889017102ee0ad86c71d1d02e632f841d111e23dc09840b182b61b1c2918acc8117022c60640af98c21b7a054c6bb0d822faa053c239046e49e476c40978a9a28bc2eb809681430194539409f87722a7a04ec04514e5025e2e88a44812b03ec0539050811f01ec2cf8482811b086c0aa408b8cee201a044c2e1045a0a8a042c3430081020e0228150810302742a5407f8d6a4b5203ec51b071901de0058b3680e3011c3d0406b8066247416d4059963e2c9402c806480d30efc033c2b104f5016659284c30a5a2c8426186b100b21b3440c8e9510421c2459182b7116e22ec5909157164e492c887866503f20f0c4d1861f2541018e21d85010b42023c1468f670c1d0166022922315b101460d880450df208fc1a2404f96ae2f6a025c045076e0102024c9a1132225d44d4820b135901064b489630bc200ee04c8064806f1b7c34c83aa8037222c16e887f01220aac016401990e24b8c8ed400b965600dc586801915fe15ec8e0881b0f7a002c59190c500ca0d4c41187ed10321f1c359850d118a27941f5811100362ce42eb88bd107248e4490855f05e6137c0fa820e806f2cc49498b2b006e2c8c00c8aff1662186c40d87f309b609bc57740379656006457f868715de0194598929310461fb440d87d90f7a026456f83b514ee00dc6968b38806f00642f787c904c5008e29290948033006400e824916564a64598400b9656002c032401b9656455c03240198b9a1aa44ae8d6d0cc241c403b80651655004e023927080131ac4385863c800f2edc00380651761001e0038a930a5a2d9c1d9804515f1001e02292f48007172c00e4001804638d4000845b1c76004c71c8003094a35f402584a10012348470b4003800e006469980031b5e00c400080231c6a116c71d80d100d61c6c3dc80131c72133c00d80691c79008e0018daf003638f42988007003234cc0098e39000200c407184651c75006e00c8d330002004c71c800708c6117471d8e351b96008c38840198002118400d8e3d003238ec0098e39000636bc71a803d0816128c298842f0f22008e3c78d5e803711ac000401988ce000600d80191c6e002470b80131c72000c6d78007004638ec0008eb71a6600c406890fa8003008c71d801b0012385c00c81fd1c6e004c71c8001193a17bc01b8191007635f406584a51bb9))) (q (q (ReplayFast.packedGroup 6 0x17465d8c9b1972102401c405d9bd2017465085151951018601580370166003c2328471007e01841458089011a1c443cc8cc9198e1454668408d802a09cc8318c7a811303a441f406180c2014e388906300a50186238879900de01846578cb10a2a32ca037cc9101e6323a030c79900ae00541168089197632e420491f9018e15342a980ef18d60ddc8d1400f88ca02cc01b802b002a1a5435486d90d5611c401f806100de354416480e7001e2ed404682a1072a01941dc827d05ba17fc329408d86060a2c04681b301d207fc060408d840a2afc1bb8027204206d2037c02b006e02cc238803f00c2141c01b86db0d2a1b4c36c8611107e1952030c6db0d261a5c807808b0ad6050433184f10d521aac1b5800f176a01bc44187110f32018463f8ceb014a337a030c6ab0d52003c073836b059203142a784471c92338c64b8c85011a468c12680ef00c1031635480e70c361aac00782c9174a19f414988090a2a14ac046929716a102ce01b86db0d261a5c6218465187a0314059900f011631142b5854f1106050461685f317b502ce23280c50166027c07140c58d2a1b64061c4e309ce194a059c46508e200ac01b82350116403c62380ff013f0a2c61b405d802a32ec6f48ca2804b067c0124053802a1aac036827300de031463d816902f6009462f4039845645fa01bc0370da61a4c01580150db61a5c232847b0a0214442b58611007e00e402e8053192e330467582e5013e07940fa81f10f7631c463a90d5117209dc07b409f802a3304067806d1eb2036417e84df19de33d43278fad1965014e00a81f900a632e466f8ce1019e0b9426e854f01c1017600a8cb701a6033c8344053802a07e40298cbf19d2033c17284dd01b1014e0fc8057002a014c03687110f32145465d8c9105ca02cc88a8ced19ce193c7d68cb080a7005406780c519761c542a7834118bd00e600a8c35187630e46218c3d188a0b942a7805d09ba14540fc83411e9602e461480c90e2a309a01bc6d30d261bcc3548697006e24ac029847108f611942b58039187630e46218c45188e039c37181c3065900e60158471007e119423d86d30d261bcc4958053007217fc062806d0e221e6406980fb05e60344059828b19a100e634986d30de6033201bc6d30d261bcc01580150db200dc07e82dc806f128436986930de600ac00a86db0d321b6427e809f006e0eb4413850308e2119423d803f007230d470f80c280731a5c349856b002a1aa401c8cb9197632fc6608cc309be153c1b58e8080731b4c34986f3019e01b438887130f321c7c06980fb05ca02cc64b803918a603f62ff80cc816707e427080d8813f1a5436986930de613f436c88290bfe12bc34b9095094200ac00a846508f615ac07e81011c42195416f8305016632fc660809f0bd902ce34b86930ad61aa40598c2f192a3224625836b1f56321a059c0b3184e3eb46264101802a08f44138cab1986326466e8c5505de02ca07ec03f0d2a1b643318655047a03f407f82e701a103fe61d8c3d185e240461840d1818a01b43888f590f32034c07f8ceb1946138406840ff80ae137c7e280bb03f232a207ec015197232ec64589011935031600a80cf018a313a07dcced19e6339428a8cf481e7145464b40d399aa335c66c851519b50226067806d0e261c14388876d057208b4128808881871284232802b187630b461c8c3d185e034c17281eb016601742048c27096630fc26b835f018500fe0148c3b007e30ba059c0390e461dec05940eb819e0362066c6950db20fcc32940a587760422039c6a90d5604d2038c353044900ae14a8c3700560a040008465002a32d40678cd31f8a3322015c0150da637f2014c0350066323a00ac28701d601cc0b4802b0da603cc14d80fb014a22b4038847508d211ec61b8c7d0002331c6648ccd002a334c2758cd1199617d401440a5805601cc07580f305360a4449480a508ea11a406640f380f601ca073c8f906a103360b486db0d2a1a4c34c86d30db21a5c1a98fcd070a235463e8001186e32346638cc906fa033411580e70812240405782e900c2334c65680f30c9e31cc47d83a72661029601591f706a631f40008c37191a333c06680e7014a0bc4669816b0e4e333207dc6db0da6433a07bc6930d323f441c040eb80e6088c34981bb07e20fdc0b4802b0db61a6434b8cc501d630dc14382911f9a0004646822b006601bc3888f2b037a31b486a85bb04c23342075c19108da12040ce8c6d1992333c2a980a680e700ac35580eb07ee005c03940eb81d60a6c14e8c3681d71aa435581350db61b4c36c80eb009603dc14d80ae81ef1aa404583090d5603d6089811908524b12075c6a90d5604d401580eb0b520b24641817718cd03ae36d86d30c261b6c369847b0c21039634a86930d321a5c24d88fa813f1aa4355809f001d02361ca8cd080e30e7418f8319062e05a401586db0d261b4c34b886510be086c2009041040606ac2dd8261190a311463a901b00e2314a039c6db0da61aa436c86ab026a0392015c29d05360a442a68317063201cc0758c8d186e00cc03a8ccf10921aa4485802b0fdd01d623d847508d203d2039c29105360a1c14e8317063201cc2cf808d0d261a5c69a807480e71b6c36986d90096323461b803301ee02bc35586930d321a5c19d809900e6390a07bc54d021a) (ReplayFast.packedGroup 6 0x9c1598339014209b493c4005808a2cba000c00108fe001c2bb86930d520004004818b0d2e15bc00385770d5200140004009800201ec3548007001215342bb8f490591002600080070aee0a7c053400780021204000829f199d00167a48148800300141ce8000800b0004002800f000e00e400486ab0042004414a800d1902324c0bb8084801b00546d8803100da1c643bd802518f231dc171800c804b19ec0bb86a90096022c355804107723cfc3c181128023000414a8021001e001c01c80090d521aac0128029002a36c402b86a90d560b8c09a8c5918b6400c388801118d100a635486ab006d008600786a90d56008401b8039001e00240108ca50002001c35486ab052a324c038806a804300e4002867b0002003c0038009052a008401580290d521aac8b38d8f01461da2015c0151b6201b438c877b0d521aac039802b18b6459c6c792990ed100ae17180151b620036160830a8003001400a800f000e36c401c800905420034666800105c6005436d86d30db23ce466884d300561c443ba891500da0c2c6288031056e3d9c057402b80ae1b6c36986a90db23c3c05d8c7303ee025463680af117200c42a68075014d003600a8db100ae1b6c36986ab0d2e05a47c887110e321dec79c87e104363334000867b05c6334c185802b056e33442dc844d09a6072c7878c72800b003400280151e71001600686ab00ee005400780071b6200e400486d30d5200bc1718391073a100c188814f077e1de41918f590eca400c03680050062379c93586bf0efa1e041ae8f95026a3162017c0151b62329463c839d007a01b438d87b9105632a2006c015001e001c6d88039001200341c8839d07da053c01782b70066327c17283110ef23d64036803d806200a2019c6ab05c60c443bc8f59200601b4018807318b6318c22683591f0a315a017c0151b62015c18987790eea3d64036803100520b8c0398c6518c6037c63440298d521aac012c13518b900863558029006200bc019847518b60094625400d802a003c0038db10072002400082e3001a05a4809400d8d5601dc36d86d30db201cc057803107722ff2003cc37073a01bc355802100ee00e40048c3105c6016c0078c4101ae1aa40038577007a269c045803f00ba134c0068e9703f20ee405a400d986e001c006800900a5017635480210d5601dc01e89a7011600fc61b80070aee0034004870f00a711a414a80fe807f26d408b8bc6807b001c01f803c800f003461d800f188614c46218c410d5231147a485f1000d00fe0d48c36807b008401c800918620b8c02d800f188230b406e8c448043003461d8039001230c4171805b001e31040298c3f094601840068c3b004230a401e803f001e31040298c3f0946102c0048c3100b630dc14a81a9032630bc6218c2b045614c4078807c804300fc007800d00a630fc01c8c411876002461882e300b6035c61b81a5033e06346218c2d185617dc0f48020807f003c620800d1876014c61f84a30816133c36c86db098200e40048c3105c6035c61b8295007e30bc02e806f80e630a2030cc2d035a311202ec22b00b61aa4355834315ca2bac0208dcf15da14c4087808b0196036c57983c924b1014e6f18c2f0072003c620867b188e193c61980d70dfd00ae27580150d261b4c1ff885f1c0100366f1800f0072002461882e300b6310406b80150db61b4c35482a108ea117c6218c3d09a2003401580530a9a154c5ea80bd1855014e6ec8c3f18861aa43558341090e30a47a58bf30026009405c80f91a1d00ae6218015001230bc6188039001e1b6c34986d30d521b6434b82dd184e0b0c45788110fce0b6c30b854d06a6499c723400d8012005422f802b01c630c461e800f188211d4150803905c6035c0068dd90c9e33ec619822f1f1500360078c4109a2310c01c800918620b8c02d80d7187e1034029834111fe30a47a5819f031a003405c40539886153c622402b8012117c61e8c31185e08ac01c8de706ca1dac61387a3005500e601c86a90d56014c09a4039802a003c65e8c350012326c6d8803900a700541ce8cb48073005462f80390d521aac025808b01e900e601c871100ae005465a805318be05dc63d83ed196e0bbc06f8cc080a705a40394039802a1aa4355806d1f2200c40b4813518bd003661581e9185900260078009001900de09a8c64801b0a2c666400985160a0400a800f013e36c40048e8b001a32d46468cad20060b8438c877b133d003600a8281013e003c6d880091d16323465a82b919590026133801504ee32d464680370582400c38c877b0e261c143888799002a32d4189808b0066005465a86950db219ec669800d104e193c2768ccb19923d1400480a30c42094a01bcc8d20061c643bd87110f1e1e6400a8cb504ea09dc36d86950da61b6401b8db500720c4c33d8cd3104e193c27680e5199633246688d5f090e331c2a685110bd900e634a86d9056e02641834037802a1b4c67e402b9bb2234c61f400f88f61a5436c80c3016600dc015800f192a11c42328ce1007202c465340398066005465f90630e221e6467484091eb2033c02b86930d2e0b8c03580d506a603bc678856b09ba468c05c9023028a31ba007c0b3006e00ac007846508e200fc030805d0112014c00a87991e5600e46438f471911017604687110f323cac03780150073)) (q (ReplayFast.packedGroup 5 0x295c32f8015055e47244f9824900f649349358017021a002419f842307fa06ac70183bf027a002a00cc003000249fa005c003011601fc0054011800600044e44003808a00045398045000227841ad80190d5e197c18c8011002a000a008c04500222294004923d0081000e0008045159601642c280028033022c0008004802f1abc2c28efb10323a542ed88230fda206c3ec87bd0002174c709924323b2481c16740158132230a006c0010bae0e6c76f8a1309e6294a005c001010e2d6a001c00100ee2ca45ce925900d22b6a000c001003a0924032800310361fcc8638045007600548638a028003002c19e80650006206c3de8007000200340868a91002e002401d92211c26487a00bc02d03be005a006c02d001a024400c8017802e008a00cc0650002006401d800b000e000c40d87bd00122a446bc83b3243e0d0c0cb912c803300ec03280031036002c27a83b3000e022c19e8b6f16d6010c501400d80020194001881b005a003436b8661063248dc3c482d904920aa40478da2801b001c0008a9100ca00b4045800b067a00ec13882411af234bc10480210766488447e862716c90006003802d0002002c19e8019076600ec0064019801600641dd808b1bd5006600580650006206c27a8249076600b400c83bb0c6a27ea00cc0650006206c3de8e130b0a002429a850b212900360068082802f0ab42c3400b80ca0114005808b0076092c021801586922b72009c0450049000633085cb000241c2006cad313f6045c4ea4007802e00340328045000e230a006c045068a001e3c5843b002616840e3800d243201541b78d6b0a3a001c02f40138cba01140094007800e04ba009c5cd002a10ec0138013051202040268047246e0f12009c001002a01442e68027072e1b7c21d801907f20fbc00d91db00263c441e2401b8a3a006c1e240198aee012c00b843b204a00643c585ed015217347308df90286024c02784810002002409f8d45231e08241b483fb006a190408d8e5105ce19ac07540278f16394c0568d6b07890056028801700ca10ec3c59025000e02b45a980090b9a02ac5be801510361f640228b7d11623b7c27884c1090a3a1c489402584422cb200bc045204a005c2e6843b0cba01ec1ca85a51ca6224409584410a8601540128275048e246460b8f09038a051c2498ff101361952012c43b204a01e405f4021812e0eec5894013808e004c42140159df63a12008c00107a9003e0008e9a801b018c0e34009808a00441dd8b1b001e00340044011948600440328a3c8023003c04c8008801f0ecc92f400d801a00ec51e400d877600ec58a400993fe0eec56b40078c4a) (q (ReplayFast.packedGroup 3 0x459d400394c600060058003016e002c04580010006003c00f8007001a492400240078006001c00e825f04ae0c64004839d1e220ca43b78fd3134900360018007008a00045a98b7d0d9e208c3f688b100920034489400f81320022005c0010139002602280011185000e00080090016242c04580450b021abc8b380110632000c00c892d1c36230a005c6fb003200040228009001616244a0400b80161abc00080450012459c0088003125a0924007801c80170004001808b2491002600c80110006022c00083bb14ae1abc67b8deb0b0a1b3c40d88190efe1e04045800307760044000804519ee37ac1ce83191186) (ReplayFast.packedGroup 2 0x1a0014000833d0015000600383bb00a2000c000804500ee0eec0044005808a0012003c3b90776001a006c045001900160058077049e0014000c31923920924000800f01da019a000c0010025003e0008234801b00041e2400b80020d12004c00114bd001e00089ce800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30540 : (runProg 6 (evenMask 217) (s30540,get4 s30540 0) p30540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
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
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s30540 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4972 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5831 u115 115),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7273,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4097 u78 78) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5225,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6330,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7824 u111 111),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4590,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5380 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2067 100),Z6727,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3319⟩,⟨⟨(R Z569 u28 28),Z4861,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1389,(R Z5714 u120 120),Z1389,Z1389⟩,⟨Z2249,(R Z6993 u28 28),Z2249,Z2249⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z802,(R Z5014 u78 78),Z802,Z802⟩,⟨(R u65 Z1703 65),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),(R Z7448 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4242 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),(R Z5283 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,(R u121 Z2961 121)⟩,⟨⟨Z465,Z4670,Z465,Z465⟩,⟨Z1235,(R Z5398 u115 115),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6760,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375⟩,⟨⟨Z585,(R Z4883 u114 114),Z585,Z585⟩,⟨Z1461,(R Z5756 u115 115),Z1461,Z1461⟩,⟨(R u100 Z2279 100),Z7078,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3967 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R (R Z5033 u78 78) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z6010,Z1756,Z1756⟩,⟨(R u117 Z2748 117),(R Z7596 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4294 u115 115),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u30 Z1087 30),(R Z5311 u120 120),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1971,(R Z6522 u111 111),Z1971,Z1971⟩,(R u57 Z3034 57)⟩,⟨⟨Z499,(R (R Z4745 u78 78) u114 114),Z499,Z499⟩,⟨Z1296,Z5465,Z1296,Z1296⟩,⟨Z2180,(R Z6843 u28 28),Z2180,Z2180⟩,Z3430⟩,⟨⟨Z625,(R Z4927 u78 78),Z625,Z625⟩,⟨Z1566,(R (R Z5781 u115 115) u124 124),Z1566,Z1566⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7131 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4055 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5055 u78 78) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1848 100),(R Z6130 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2818 126),(R (R Z7745 u28 28) u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4390,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5338 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3211⟩,⟨⟨Z541,Z4791,Z541,Z541⟩,⟨(R Z1366 u28 28),(R (R Z5506 u120 120) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2213,(R Z6891 u28 28),Z2213,Z2213⟩,Z3498⟩,⟨⟨(R u30 Z666 30),(R (R Z4946 u78 78) u114 114),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u96 Z1589 96),(R Z5806 u114 114),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2413,(R Z7205 u28 28),Z2413,Z2413⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R (R Z4977 u78 78) u124 124),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5841 u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2499,(R Z7287 u111 111),Z2499,Z2499⟩⟩,⟨⟨Z268,(R (R Z4110 u78 78) u120 120),Z268,Z268⟩,⟨(R u84 Z1004 84),(R Z5233 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z6354,Z1893,Z1893⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z431 65),(R Z4610 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5384 u114 114),Z1182,Z1182⟩,⟨(R Z2080 u120 120),Z6743,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3335⟩,⟨⟨Z573,(R Z4866 u124 124),Z573,Z573⟩,⟨Z1393,Z5724,Z1393,Z1393⟩,⟨Z2258,(R (R Z6998 u28 28) u111 111),Z2258,Z2258⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R Z5019 u78 78) u124 124),Z811,Z811⟩,⟨Z1720,Z5958,Z1720,Z1720⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7491 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4254,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1053 117),Z5291,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,(R Z6438 u111 111),Z1937,Z1937⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z480,(R (R Z4702 u115 115) u124 124),Z480,Z480⟩,⟨(R u57 Z1251 57),(R (R Z5403 u114 114) u115 115),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,(R Z6783 u28 28),Z2136,Z2136⟩,Z3384⟩,⟨⟨Z591,(R (R Z4891 u114 114) u120 120),Z591,Z591⟩,⟨Z1490,Z5761,Z1490,Z1490⟩,⟨(R Z2291 u124 124),(R Z7085 u28 28),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5037 u78 78) u115 115),Z864,Z864⟩,⟨(R Z1787 u36 36),Z6030,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u117 Z2755 117),(R Z7631 u111 111),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z5318,Z1105,Z1105⟩,⟨Z1975,(R Z6542 u28 28),Z1975,Z1975⟩,(R (R Z3069 u115 115) u124 124)⟩,⟨⟨Z515,(R Z4750 u78 78),Z515,Z515⟩,⟨Z1328,Z5472,Z1328,Z1328⟩,⟨Z2187,(R Z6866 u111 111),Z2187,Z2187⟩,Z3445⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z4931 u78 78) u114 114),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1572,(R Z5788 u124 124),Z1572,Z1572⟩,⟨(R u126 Z2386 126),(R Z7136 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3718⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4062 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z932,Z5197,Z932,Z932⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6158 u111 111),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2832,(R (R Z7751 u28 28) u111 111),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z369 71),(R Z4414 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5366,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z546,(R Z4797 u124 124),Z546,Z546⟩,⟨Z1373,(R Z5545 u114 114),Z1373,Z1373⟩,⟨Z2235,Z6895,Z2235,Z2235⟩,Z3505⟩,⟨⟨(R u7 Z710 7),(R Z4951 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1605,(R Z5815 u120 120),Z1605,Z1605⟩,⟨Z2425,Z7223,Z2425,Z2425⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z776,(R Z5005 u78 78),Z776,Z776⟩,⟨(R u1 Z1675 1),(R Z5846 u115 115),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2503 u111 111),(R (R Z7359 u28 28) u111 111),(R Z2503 u111 111),(R Z2503 u111 111)⟩⟩,⟨⟨Z292,Z4190,Z292,Z292⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5268,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1899,Z6374,Z1899,Z1899⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z447,Z4622,Z447,Z447⟩,⟨(R (R Z1207 u20 20) u32 32),Z5389,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2091 57),Z6749,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3351⟩,⟨⟨Z577,(R Z4870 u114 114),Z577,Z577⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5738 u114 114) u115 115),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2267 u36 36),Z7039,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R Z5023 u78 78) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1735 u36 36),Z5978,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2625,(R Z7578 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z321 71),Z4274,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1064 117),(R Z5296 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,Z6466,Z1952,Z1952⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z487 u78 78),(R Z4735 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5409 u115 115) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6795,Z2151,Z2151⟩,Z3390⟩,⟨⟨Z596,(R Z4897 u115 115),Z596,Z596⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5768 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7100,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5042 u78 78) u114 114) u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,(R Z6062 u28 28),Z1791,Z1791⟩,⟨(R u117 Z2764 117),(R (R Z7694 u28 28) u111 111),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4338,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,Z5329,Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R (R Z6558 u28 28) u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z523,Z4777,Z523,Z523⟩,⟨(R Z1340 u94 94),(R Z5479 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2196,(R Z6882 u111 111),Z2196,Z2196⟩,Z3469⟩,⟨⟨(R Z651 u69 69),(R Z4936 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1580 96),(R Z5794 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2402,Z7158,Z2402,Z2402⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4078 u78 78),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z942 u20 20),Z5201,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6222 u111 111),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2843,(R (R Z7756 u28 28) u111 111),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),(R Z4546 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5371 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z6690 u111 111),Z2030,Z2030⟩,(R Z3259 u125 125)⟩,⟨⟨Z551,(R Z4824 u124 124),Z551,Z551⟩,⟨Z1378,Z5552,Z1378,Z1378⟩,⟨Z2239,Z6900,Z2239,Z2239⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R Z4959 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1640 96),(R Z5820 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2459,(R Z7249 u28 28),Z2459,Z2459⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u32 32),(R (R Z5010 u78 78) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1695 65),(R (R Z5856 u114 114) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z7416,Z2507,Z2507⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4218,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u84 Z1013 84),(R Z5274 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1909 117),Z6398,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2953 121)⟩,⟨⟨Z459,(R Z4650 u114 114),Z459,Z459⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5394 u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u121 Z2115 121),Z6755,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357⟩,⟨⟨Z581,Z4875,Z581,Z581⟩,⟨(R u96 Z1432 96),(R Z5752 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2272,(R Z7050 u111 111),Z2272,Z2272⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z5028 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5994,Z1743,Z1743⟩,⟨Z2632,(R Z7591 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z4286,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R Z5302 u114 114),Z1077,Z1077⟩,⟨Z1963,Z6502,Z1963,Z1963⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z491 u78 78),(R Z4741 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5416 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6818,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424⟩,⟨⟨Z609,(R Z4921 u78 78),Z609,Z609⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5773,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7118 u28 28),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4042 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z892 84),(R (R (R Z5048 u78 78) u115 115) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1817 u115 115),Z6110,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7737 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4362 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z5333,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z6586,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126)⟩,⟨⟨Z532,Z4785,Z532,Z532⟩,⟨Z1358,(R (R Z5496 u114 114) u120 120),Z1358,Z1358⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,Z3475⟩,⟨⟨Z657,(R Z4942 u78 78),Z657,Z657⟩,⟨(R u96 Z1584 96),(R Z5799 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2408,(R Z7185 u111 111),Z2408,Z2408⟩,Z3735⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4086 u78 78),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z969 u115 115),(R Z5206 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6298,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2876 u115 115) u120 120),(R (R Z7763 u28 28) u111 111),(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4570 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5375,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u36 36),Z6714,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨Z559,(R Z4857 u124 124),Z559,Z559⟩,⟨Z1385,(R (R Z5579 u115 115) u124 124),Z1385,Z1385⟩,⟨Z2243,Z6920,Z2243,Z2243⟩,Z3547⟩,⟨⟨(R u7 Z725 7),(R Z4968 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1650 96),(R (R Z5826 u114 114) u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7254 u28 28) u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3822,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R (R Z4973 u78 78) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5836 u120 120),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2493,Z7274,Z2493,Z2493⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4098 u78 78) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5229 u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1866 100),Z6334,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7827 u111 111),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4594,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5381,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2069 100),Z6734,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3321⟩,⟨⟨(R Z570 u28 28),(R Z4862 u114 114),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1390,(R Z5715 u124 124),Z1390,Z1390⟩,⟨Z2252,(R Z6995 u28 28),Z2252,Z2252⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z803 96),(R (R Z5015 u78 78) u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1704 65),(R (R Z5867 u115 115) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7449 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4245 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,Z5284,Z1044,Z1044⟩,⟨Z1925,Z6422,Z1925,Z1925⟩,(R u121 Z2962 121)⟩,⟨⟨Z469,(R (R Z4674 u114 114) u115 115),Z469,Z469⟩,⟨(R u57 Z1239 57),(R Z5400 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z6761 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨Z587,(R Z4884 u115 115),Z587,Z587⟩,⟨Z1484,(R Z5758 u120 120),Z1484,Z1484⟩,⟨Z2281,(R Z7079 u111 111),Z2281,Z2281⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R (R Z5034 u78 78) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),Z6014,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2749 117),Z7614,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,(R Z4302 u120 120),Z334,Z334⟩,⟨Z1088,(R Z5312 u124 124),Z1088,Z1088⟩,⟨Z1972,Z6530,Z1972,Z1972⟩,(R u121 Z3056 121)⟩,⟨⟨Z503,(R (R Z4746 u78 78) u115 115),Z503,Z503⟩,⟨(R u30 Z1305 30),Z5466,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2183,(R Z6844 u28 28),Z2183,Z2183⟩,Z3437⟩,⟨⟨Z637,(R Z4928 u78 78),Z637,Z637⟩,⟨Z1568,(R Z5782 u115 115),Z1568,Z1568⟩,⟨(R u126 Z2377 126),(R Z7132 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4057 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R (R Z5056 u78 78) u124 124),Z907,Z907⟩,⟨(R u100 Z1849 100),Z6134,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2825,(R Z7747 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4394,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5339,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z6618 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3231⟩,⟨⟨Z543,(R Z4793 u114 114),Z543,Z543⟩,⟨Z1369,(R Z5508 u124 124),Z1369,Z1369⟩,⟨Z2219,Z6892,Z2219,Z2219⟩,Z3500⟩,⟨⟨(R u30 Z669 30),(R (R Z4947 u78 78) u115 115),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1590,(R (R Z5809 u115 115) u124 124),Z1590,Z1590⟩,⟨Z2418,Z7211,Z2418,Z2418⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z765,(R Z4978 u78 78),Z765,Z765⟩,⟨(R u1 Z1666 1),(R Z5842 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2500,(R Z7291 u111 111),Z2500,Z2500⟩⟩,⟨⟨Z269,(R (R Z4114 u78 78) u124 124),Z269,Z269⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5265 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1894 u53 53),Z6358,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2945 57)⟩,⟨⟨Z436,(R Z4614 u124 124),Z436,Z436⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5385 u115 115),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2083,Z6744,Z2083,Z2083⟩,Z3337⟩,⟨⟨Z574,Z4867,Z574,Z574⟩,⟨(R u96 Z1421 96),(R Z5726 u114 114),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2261,(R Z7024 u111 111),Z2261,Z2261⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5020 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5962,Z1729,Z1729⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7528 u28 28) u111 111),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4258,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5292 u114 114),Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),Z6446,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z481,(R (R Z4722 u120 120) u124 124),Z481,Z481⟩,⟨(R u121 Z1265 121),(R (R Z5405 u114 114) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2138,Z6789,Z2138,Z2138⟩,Z3385⟩,⟨⟨Z593,(R (R Z4892 u114 114) u124 124),Z593,Z593⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5763 u115 115),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,Z7088,Z2295,Z2295⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z871,(R (R Z5039 u78 78) u120 120),Z871,Z871⟩,⟨(R Z1788 u36 36),Z6046,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2757 117),(R Z7648 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4310,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z5321 u114 114),Z1108,Z1108⟩,⟨Z1976,(R Z6546 u28 28),Z1976,Z1976⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z518,Z4768,Z518,Z518⟩,⟨(R Z1336 u94 94),Z5474,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2188,Z6870,Z2188,Z2188⟩,Z3446⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z4932 u78 78) u115 115),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z1574 u32 32),(R Z5790 u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2388 126),(R Z7149 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3719⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4065 u78 78),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z935,Z5198,Z935,Z935⟩,⟨(R u100 Z1853 100),Z6190,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2833,(R Z7753 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z370 71),Z4418,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5367 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z6642 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3246⟩,⟨⟨Z547,Z4798,Z547,Z547⟩,⟨Z1375,(R Z5548 u120 120),Z1375,Z1375⟩,⟨(R Z2236 u111 111),Z6896,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3506⟩,⟨⟨(R u7 Z713 7),(R Z4952 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1637 96),(R Z5816 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2426,(R Z7224 u111 111),Z2426,Z2426⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u32 32),(R (R Z5006 u78 78) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5850 u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u111 111),(R Z7367 u111 111),(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4191,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u84 Z1010 84),Z5270,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1900 117),Z6382,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2949 121)⟩,⟨⟨Z452,(R Z4630 u115 115),Z452,Z452⟩,⟨(R (R Z1208 u20 20) u32 32),Z5390,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u57 Z2095 57),Z6750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352⟩,⟨⟨Z578,(R Z4871 u115 115),Z578,Z578⟩,⟨(R u96 Z1426 96),(R Z5742 u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2268 u36 36),Z7040,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R (R Z5024 u78 78) u115 115),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1738 u36 36),Z5982,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2626,(R Z7588 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z322 71),Z4278,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1067 117),Z5297,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z6482 u111 111),Z1954,Z1954⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z488 u78 78),(R Z4736 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1274 121),(R (R Z5410 u115 115) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6808 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z597,(R (R Z4901 u120 120) u124 124),Z597,Z597⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5769 u115 115),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7103,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3691⟩⟩,⟨⟨⟨Z87,(R Z4026 u114 114),Z87,Z87⟩,⟨(R Z887 u20 20),(R (R (R Z5044 u78 78) u114 114) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1792 100),(R Z6090 u111 111),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7727 u111 111),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4342,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,Z5330,Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R Z6566 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z525,(R Z4778 u114 114),Z525,Z525⟩,⟨Z1341,Z5480,Z1341,Z1341⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,Z3470⟩,⟨⟨Z653,(R Z4937 u78 78),Z653,Z653⟩,⟨(R u96 Z1581 96),Z5795,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2404,(R Z7167 u111 111),Z2404,Z2404⟩,Z3729⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4081 u78 78),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z943,(R Z5202 u114 114),Z943,Z943⟩,⟨(R u100 Z1857 100),(R Z6254 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2849 u53 53),(R Z7759 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4554,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5372,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z6698,Z2044,Z2044⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z553,Z4849,Z553,Z553⟩,⟨Z1379,(R Z5554 u115 115),Z1379,Z1379⟩,⟨(R Z2240 u111 111),Z6901,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R (R Z4960 u78 78) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1641 96),(R Z5821 u124 124),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2461,(R Z7250 u28 28),Z2461,Z2461⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z790 96),(R Z5011 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1698 65),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z7420 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4226,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5275 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u117 Z1911 117),Z6406,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2955 121)⟩,⟨⟨Z460,(R Z4654 u115 115),Z460,Z460⟩,⟨(R u84 Z1220 84),(R Z5395 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),Z6756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3359⟩,⟨⟨Z582,Z4876,Z582,Z582⟩,⟨(R u84 Z1434 84),Z5753,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u100 Z2273 100),(R Z7058 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3899 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z5029 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1749 100),Z5998,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2634 u52 52),(R Z7592 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4287,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5305 u115 115) u124 124),Z1079,Z1079⟩,⟨Z1965,Z6506,Z1965,Z1965⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z492 u78 78),(R Z4742 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5417 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,(R Z6819 u28 28),Z2166,Z2166⟩,Z3425⟩,⟨⟨Z620,(R Z4922 u78 78),Z620,Z620⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5776 u114 114) u120 120),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7124,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4046,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R (R (R Z5049 u78 78) u115 115) u124 124),Z895,Z895⟩,⟨(R u100 Z1845 100),Z6114,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7742 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4366,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R Z5334 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),(R Z6590 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3205 126)⟩,⟨⟨Z535,Z4788,Z535,Z535⟩,⟨(R Z1362 u28 28),(R Z5498 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,Z3489⟩,⟨⟨(R u30 Z658 30),(R Z4943 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u96 Z1585 96),(R Z5800 u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2409,(R Z7192 u28 28),Z2409,Z2409⟩,Z3737⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4093 u78 78),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z997 84),Z5207,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6306,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2888,(R Z7765 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R Z4578 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5376 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u36 36),Z6717,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z561,Z4858,Z561,Z561⟩,⟨Z1386,(R Z5585 u120 120),Z1386,Z1386⟩,⟨Z2245,(R Z6936 u28 28),Z2245,Z2245⟩,Z3550⟩,⟨⟨(R u71 Z733 71),(R Z4969 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1652 96),(R Z5827 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7256 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R (R Z4974 u78 78) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5837 u124 124),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2495,(R Z7275 u111 111),Z2495,Z2495⟩⟩,⟨⟨Z247,(R (R Z4099 u78 78) u114 114),Z247,Z247⟩,⟨(R u84 Z1002 84),(R Z5230 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z6338 u111 111),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7850 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4598 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5382,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z6735,Z2071,Z2071⟩,Z3323⟩,⟨⟨(R Z571 u28 28),(R Z4863 u115 115),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1391,(R Z5722 u120 120),Z1391,Z1391⟩,⟨Z2254,(R Z6996 u28 28),Z2254,Z2254⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z804 96),(R (R Z5016 u78 78) u115 115),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1706,(R (R Z5868 u115 115) u124 124),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7450 u28 28) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4246 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1046 u53 53),(R Z5289 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1928,Z6430,Z1928,Z1928⟩,(R u121 Z2963 121)⟩,⟨⟨Z470,(R (R Z4682 u114 114) u120 120),Z470,Z470⟩,⟨(R u57 Z1244 57),(R Z5401 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z6763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨Z588,(R Z4887 u124 124),Z588,Z588⟩,⟨Z1485,(R Z5759 u124 124),Z1485,Z1485⟩,⟨(R u100 Z2283 100),Z7082,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z5035 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z6018 u111 111),Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z7615 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4303 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1090 30),Z5313,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1973,(R Z6534 u28 28),Z1973,Z1973⟩,(R u121 Z3057 121)⟩,⟨⟨Z512,(R (R Z4748 u78 78) u120 120),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5468 u115 115),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2185,(R (R Z6845 u28 28) u111 111),Z2185,Z2185⟩,Z3439⟩,⟨⟨Z638,(R Z4929 u78 78),Z638,Z638⟩,⟨Z1569,(R (R Z5786 u120 120) u124 124),Z1569,Z1569⟩,⟨(R u126 Z2380 126),(R Z7133 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4058 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u114 114),Z5193,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6150,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2830,(R Z7749 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z367 71),(R Z4398 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z5363,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z6626,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z544,(R Z4794 u115 115),Z544,Z544⟩,⟨Z1370,Z5542,Z1370,Z1370⟩,⟨Z2224,Z6893,Z2224,Z2224⟩,Z3501⟩,⟨⟨Z705,(R (R Z4949 u78 78) u120 120),Z705,Z705⟩,⟨Z1591,(R Z5810 u115 115),Z1591,Z1591⟩,⟨Z2422,(R Z7217 u28 28),Z2422,Z2422⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,(R Z5003 u78 78),Z771,Z771⟩,⟨(R u1 Z1672 1),(R (R Z5844 u115 115) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u111 111),(R Z7322 u28 28),(R Z2501 u111 111),(R Z2501 u111 111)⟩⟩,⟨⟨Z270,(R (R Z4115 u78 78) u124 124),Z270,Z270⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5266 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1895 u53 53),(R Z6362 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u57 Z2946 57)⟩,⟨⟨Z440,Z4618,Z440,Z440⟩,⟨(R Z1205 u20 20),(R Z5387 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),(R Z6745 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339⟩,⟨⟨Z575,Z4868,Z575,Z575⟩,⟨(R u84 Z1422 84),(R Z5730 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2264 u36 36),(R Z7031 u111 111),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),(R Z5021 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1733 u36 36),Z5970,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7561 u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z4259,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1056 117),(R Z5293 u115 115),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6454 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3018⟩,⟨⟨Z482,(R Z4730 u124 124),Z482,Z482⟩,⟨(R u121 Z1268 121),(R (R Z5406 u114 114) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R Z6790 u111 111),Z2140,Z2140⟩,Z3386⟩,⟨⟨Z594,(R Z4893 u114 114),Z594,Z594⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5766 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2310,Z7091,Z2310,Z2310⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,(R (R Z5040 u78 78) u124 124),Z873,Z873⟩,⟨(R Z1789 u36 36),Z6054,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u117 Z2758 117),(R (R Z7649 u28 28) u111 111),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4314,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,(R Z5322 u115 115),Z1112,Z1112⟩,⟨Z1977,(R Z6550 u28 28),Z1977,Z1977⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z519,Z4774,Z519,Z519⟩,⟨(R Z1337 u94 94),(R Z5475 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2189,Z6874,Z2189,Z2189⟩,Z3447⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z4934 u78 78) u120 120),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R Z1577 u32 32),(R Z5791 u115 115),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2391 126),Z7154,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4066 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z938 u20 20),Z5199,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6194 u28 28),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2834,(R Z7754 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z386,(R Z4530 u114 114),Z386,Z386⟩,⟨(R u7 Z1145 7),(R Z5368 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6650,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3255⟩,⟨⟨Z548,Z4816,Z548,Z548⟩,⟨Z1376,(R Z5549 u124 124),Z1376,Z1376⟩,⟨(R Z2237 u111 111),Z6897,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3517⟩,⟨⟨(R u7 Z714 7),(R Z4956 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1638 96),(R Z5817 u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2427,Z7241,Z2427,Z2427⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,(R (R Z5007 u78 78) u115 115),Z780,Z780⟩,⟨(R u65 Z1692 65),(R Z5851 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u111 111),(R Z7392 u111 111),(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4194,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5271 u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u117 Z1903 117),Z6386,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2951 121)⟩,⟨⟨Z453,(R Z4642 u124 124),Z453,Z453⟩,⟨(R u96 Z1210 96),(R Z5391 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2099 57),Z6751,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3353⟩,⟨⟨Z579,(R Z4873 u120 120),Z579,Z579⟩,⟨(R u84 Z1428 84),(R Z5746 u115 115),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2269,(R Z7043 u28 28),Z2269,Z2269⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R (R Z5026 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1739 100),Z5986,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2629,(R Z7589 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z327 71),Z4282,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),(R (R Z5300 u114 114) u120 120),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1957,(R Z6494 u28 28),Z1957,Z1957⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z489 u78 78),(R Z4737 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5411 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6811,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3415⟩,⟨⟨Z598,(R Z4902 u120 120),Z598,Z598⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5771 u120 120),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2330,(R Z7104 u111 111),Z2330,Z2330⟩,Z3692⟩⟩,⟨⟨⟨Z88,(R Z4030 u115 115),Z88,Z88⟩,⟨(R Z888 u20 20),(R (R (R Z5045 u78 78) u114 114) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1793 100),Z6098,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7734 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4350 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z5331,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z6570,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z526,(R Z4782 u124 124),Z526,Z526⟩,⟨Z1352,(R Z5488 u114 114),Z1352,Z1352⟩,⟨Z2200,Z6885,Z2200,Z2200⟩,Z3471⟩,⟨⟨Z654,(R Z4938 u78 78),Z654,Z654⟩,⟨(R u96 Z1582 96),(R Z5796 u114 114),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2406,(R Z7178 u28 28),Z2406,Z2406⟩,Z3732⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4082 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z945 84),(R Z5203 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6282 u111 111),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2851 u53 53),(R (R Z7760 u28 28) u111 111),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4562,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5373,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2050,(R Z6706 u111 111),Z2050,Z2050⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z555,(R Z4853 u114 114),Z555,Z555⟩,⟨Z1381,(R (R Z5575 u114 114) u124 124),Z1381,Z1381⟩,⟨(R Z2241 u111 111),(R Z6907 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3545⟩,⟨⟨(R u7 Z722 7),(R (R Z4961 u78 78) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1642 96),(R (R Z5823 u114 114) u115 115),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2463,(R Z7252 u28 28),Z2463,Z2463⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z794 96),(R Z5012 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1700 65),(R (R Z5861 u114 114) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2516 57),(R Z7445 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4230 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5276,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u117 Z1914 117),(R Z6410 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2956 121)⟩,⟨⟨Z461,(R Z4662 u120 120),Z461,Z461⟩,⟨(R u96 Z1222 96),Z5396,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2119 121),Z6757,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨Z583,(R Z4881 u124 124),Z583,Z583⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5754,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2275,Z7069,Z2275,Z2275⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z5030 u78 78) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1751 100),Z6002,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2635 u52 52),(R Z7593 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4290 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5306 u115 115),Z1082,Z1082⟩,⟨Z1968,Z6514,Z1968,Z1968⟩,(R u57 Z3032 57)⟩,⟨⟨Z493,(R Z4743 u78 78),Z493,Z493⟩,⟨Z1288,(R Z5462 u124 124),Z1288,Z1288⟩,⟨Z2175,(R Z6840 u28 28),Z2175,Z2175⟩,Z3427⟩,⟨⟨Z621,(R Z4923 u78 78),Z621,Z621⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5777 u114 114) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7129 u28 28),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4053 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5050 u78 78) u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1846 100),Z6118,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7743 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4382,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R Z5335 u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z6598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3207 126)⟩,⟨⟨Z538,Z4789,Z538,Z538⟩,⟨(R Z1364 u28 28),(R (R Z5501 u115 115) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z6889,Z2210,Z2210⟩,Z3491⟩,⟨⟨Z663,(R Z4944 u78 78),Z663,Z663⟩,⟨(R u96 Z1586 96),Z5801,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2411,Z7198,Z2411,Z2411⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4094 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R Z5220 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1862 100),(R Z6310 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7767 u28 28) u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4582 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z5377 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2057 100),Z6719,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3317⟩,⟨⟨Z564,Z4859,Z564,Z564⟩,⟨Z1387,Z5708,Z1387,Z1387⟩,⟨Z2246,(R Z6961 u28 28),Z2246,Z2246⟩,Z3563⟩,⟨⟨(R u71 Z736 71),(R Z4970 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5829 u115 115) u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7262 u111 111),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z754 u111 111),(R (R Z4976 u78 78) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1659,(R (R Z5838 u114 114) u115 115),Z1659,Z1659⟩,⟨Z2498,(R Z7284 u111 111),Z2498,Z2498⟩⟩,⟨⟨Z267,(R (R Z4102 u78 78) u115 115),Z267,Z267⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5232 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1876,Z6350,Z1876,Z1876⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z430 65),(R Z4602 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5383,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2074 100),(R Z6738 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3326⟩,⟨⟨(R Z572 u28 28),(R Z4865 u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1392,(R Z5723 u124 124),Z1392,Z1392⟩,⟨Z2255,(R Z6997 u28 28),Z2255,Z2255⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u78 78),(R (R Z5018 u78 78) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨Z2570,(R Z7471 u111 111),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z315 7),(R Z4247 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1049 u53 53),(R Z5290 u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1931,Z6434,Z1931,Z1931⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z476,(R (R Z4686 u114 114) u124 124),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5402,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6764,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z590,Z4888,Z590,Z590⟩,⟨Z1487,Z5760,Z1487,Z1487⟩,⟨(R u100 Z2286 100),Z7084,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R (R Z5036 u78 78) u114 114),Z859,Z859⟩,⟨Z1779,Z6026,Z1779,Z1779⟩,⟨(R u117 Z2752 117),(R Z7627 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5317,Z1103,Z1103⟩,⟨Z1974,(R Z6538 u28 28),Z1974,Z1974⟩,(R u121 Z3060 121)⟩,⟨⟨Z514,(R (R Z4749 u78 78) u124 124),Z514,Z514⟩,⟨Z1322,(R Z5471 u124 124),Z1322,Z1322⟩,⟨Z2186,Z6865,Z2186,Z2186⟩,Z3443⟩,⟨⟨Z641,(R Z4930 u78 78),Z641,Z641⟩,⟨Z1571,(R Z5787 u120 120),Z1571,Z1571⟩,⟨(R u126 Z2382 126),(R (R Z7134 u28 28) u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3716⟩⟩,⟨⟨⟨Z141,(R Z4059 u78 78),Z141,Z141⟩,⟨Z917,Z5194,Z917,Z917⟩,⟨(R u100 Z1851 100),Z6154,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2831,(R Z7750 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z368 71),(R Z4402 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5364,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6630,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z545,(R Z4796 u120 120),Z545,Z545⟩,⟨Z1372,Z5544,Z1372,Z1372⟩,⟨Z2225,Z6894,Z2225,Z2225⟩,Z3503⟩,⟨⟨(R u7 Z707 7),(R (R Z4950 u78 78) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1592,(R (R Z5814 u120 120) u124 124),Z1592,Z1592⟩,⟨Z2423,Z7220,Z2423,Z2423⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z773,(R Z5004 u78 78),Z773,Z773⟩,⟨(R u1 Z1674 1),(R (R Z5845 u115 115) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2502 u111 111),(R Z7358 u28 28),(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨Z289,(R Z4118 u78 78),Z289,Z289⟩,⟨(R u84 Z1007 84),Z5267,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1897 u53 53),Z6370,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2947 57)⟩,⟨⟨Z444,Z4619,Z444,Z444⟩,⟨(R Z1206 u32 32),(R Z5388 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),Z6748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨Z576,Z4869,Z576,Z576⟩,⟨Z1423,Z5737,Z1423,Z1423⟩,⟨(R Z2266 u36 36),Z7038,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z5022 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),Z5974,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7568 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z4270,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1058 117),(R Z5295 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z6462,Z1951,Z1951⟩,(R u57 Z3019 57)⟩,⟨⟨Z486,(R Z4734 u78 78),Z486,Z486⟩,⟨(R u121 Z1270 121),(R Z5407 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z6794,Z2145,Z2145⟩,Z3388⟩,⟨⟨Z595,(R (R Z4896 u115 115) u124 124),Z595,Z595⟩,⟨(R (R Z1497 u94 94) u125 125),Z5767,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7097 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z5041 u78 78),Z882,Z882⟩,⟨(R Z1790 u36 36),Z6058,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2761 117),(R Z7693 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4334,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z5326,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z6554 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z522,Z4775,Z522,Z522⟩,⟨(R Z1339 u94 94),(R Z5476 u115 115),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2194,(R Z6878 u111 111),Z2194,Z2194⟩,Z3449⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4935 u78 78) u124 124),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1579,(R Z5793 u120 120),Z1579,Z1579⟩,⟨(R Z2396 u78 78),(R Z7155 u111 111),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4067 u78 78),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z5200,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1855 100),Z6218,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2842,(R Z7755 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z387,(R Z4534 u115 115),Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5370 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2024 u111 111),(R Z6662 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z550,Z4817,Z550,Z550⟩,⟨Z1377,Z5550,Z1377,Z1377⟩,⟨(R Z2238 u111 111),(R Z6898 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z4957 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1639 96),(R Z5818 u115 115),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2454,Z7244,Z2454,Z2454⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z782 u32 32),(R (R Z5009 u78 78) u120 120),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1694 65),(R Z5852 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2506,(R Z7413 u28 28),Z2506,Z2506⟩⟩,⟨⟨(R Z296 u69 69),Z4214,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5272 u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u117 Z1905 117),(R Z6390 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2952 121)⟩,⟨⟨Z456,Z4646,Z456,Z456⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5392 u115 115),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u121 Z2112 121),(R Z6754 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355⟩,⟨⟨Z580,(R Z4874 u124 124),Z580,Z580⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5750 u120 120) u124 124),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u100 Z2270 100),Z7049,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z5027 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1740 100),(R Z5990 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2630,(R Z7590 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z328 71),Z4285,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,(R (R Z5301 u114 114) u124 124),Z1076,Z1076⟩,⟨Z1959,Z6498,Z1959,Z1959⟩,(R u57 Z3029 57)⟩,⟨⟨Z490,(R Z4740 u78 78),Z490,Z490⟩,⟨(R u121 Z1277 121),(R (R Z5415 u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6815 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422⟩,⟨⟨Z599,(R Z4903 u124 124),Z599,Z599⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5772 u124 124),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2339,(R Z7108 u28 28),Z2339,Z2339⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4038 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5046 u78 78) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1796 100),Z6102,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7736 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4358 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),Z5332,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),Z6574,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3202 126)⟩,⟨⟨Z529,Z4783,Z529,Z529⟩,⟨Z1355,(R Z5492 u124 124),Z1355,Z1355⟩,⟨Z2202,Z6886,Z2202,Z2202⟩,Z3472⟩,⟨⟨(R u30 Z655 30),(R Z4941 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1583 96),(R Z5797 u115 115),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2407,Z7179,Z2407,Z2407⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4083 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z948 84),(R Z5205 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1859 100),Z6294,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u117 Z2865 117),(R Z7762 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4566 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),Z5374,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u36 36),Z6713,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3293 126)⟩,⟨⟨Z557,(R Z4856 u120 120),Z557,Z557⟩,⟨Z1384,(R Z5576 u114 114),Z1384,Z1384⟩,⟨Z2242,Z6913,Z2242,Z2242⟩,Z3546⟩,⟨⟨(R u7 Z723 7),(R Z4965 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1649 96),(R (R Z5825 u114 114) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2472,(R Z7253 u28 28),Z2472,Z2472⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z801 96),(R Z5013 u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1701 65),(R (R Z5862 u114 114) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),(R Z7446 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4234 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5278,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1919 u69 69),Z6414,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2957 121)⟩,⟨⟨Z462,(R Z4666 u124 124),Z462,Z462⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5397 u114 114),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u121 Z2121 121),Z6759,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373⟩,⟨⟨Z584,Z4882,Z584,Z584⟩,⟨Z1447,(R Z5755 u114 114),Z1447,Z1447⟩,⟨(R u100 Z2277 100),(R Z7072 u28 28),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R Z5031 u78 78) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1753 100),Z6006,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2637 u52 52),(R (R Z7594 u28 28) u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4291 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1084 30),(R (R Z5310 u120 120) u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1969,Z6518,Z1969,Z1969⟩,(R u57 Z3033 57)⟩,⟨⟨Z496,(R Z4744 u78 78),Z496,Z496⟩,⟨(R u30 Z1293 30),Z5464,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2177,(R Z6841 u28 28),Z2177,Z2177⟩,Z3428⟩,⟨⟨Z623,(R Z4926 u78 78),Z623,Z623⟩,⟨Z1553,(R Z5778 u114 114),Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R Z7130 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4054 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z5054 u78 78) u120 120) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6126,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7744 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4386,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5337 u120 120),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6602,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z540,Z4790,Z540,Z540⟩,⟨(R Z1365 u28 28),(R Z5502 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2212,Z6890,Z2212,Z2212⟩,Z3495⟩,⟨⟨(R u30 Z664 30),(R Z4945 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1588 96),(R (R Z5805 u114 114) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2412,(R Z7199 u111 111),Z2412,Z2412⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4095 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),Z5221,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6322,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7791 u111 111),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4586,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5379 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2061 100),Z6720,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3318⟩,⟨⟨Z568,Z4860,Z568,Z568⟩,⟨Z1388,(R Z5711 u114 114),Z1388,Z1388⟩,⟨Z2248,Z6987,Z2248,Z2248⟩,Z3564⟩,⟨⟨(R u71 Z739 71),(R Z4971 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5830 u115 115) u124 124),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2479 u64 64),(R Z7269 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30540 ok30540)
