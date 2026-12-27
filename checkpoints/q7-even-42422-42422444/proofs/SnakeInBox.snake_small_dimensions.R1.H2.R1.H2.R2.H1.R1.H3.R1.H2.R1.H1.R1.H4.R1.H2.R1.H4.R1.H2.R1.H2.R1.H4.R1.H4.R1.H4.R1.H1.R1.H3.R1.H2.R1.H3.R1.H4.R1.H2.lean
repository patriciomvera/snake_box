import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s27397 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053944576715079738) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 8265096208204882935862) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 7010501415318493364236) (lf 58829979623499) (lf 58829979623499)) (lf 679987)) (node (node (lf 900799099506311300) (lf 125355869110316) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 9150620994035402981440) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 7969741119849947774998) (lf 14430134467) (lf 14430134467)) (lf 3293455)) (node (node (lf 10134659219) (lf 128658162139236) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 9150611998930776129622) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043093) (lf 765702099828031524) (lf 136903762043093) (lf 136903762043093)) (lf 3227975)) (node (node (lf 10805813389) (lf 1026930672914726952) (lf 10805813389) (lf 10805813389)) (node (lf 15235375299) (lf 6789149491433807593480) (lf 15235375299) (lf 15235375299)) (node (lf 1843417) (lf 8191327257303536304202) (lf 1843417) (lf 1843417)) (lf 3449251))) (node (node (node (lf 1597573) (lf 1117004867103031372) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 7822320309438543102010) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098199620) (lf 7969822179145682452492) (lf 182524098199620) (lf 182524098199620)) (lf 2040055)) (node (node (lf 81000833945388945089052676) (lf 125356808634426) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 9150539933640156676168) (lf 1532083) (lf 1532083)) (node (lf 14564368581) (lf 6125039693076896153626) (lf 14564368581) (lf 14564368581)) (lf 3326235)) (node (node (lf 14295408787) (lf 8265006121918684200988) (lf 14295408787) (lf 14295408787)) (node (lf 104466155454618) (lf 9150639028225121796196) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224209946) (lf 6789167522324991524902) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424597)) (node (node (lf 12819112095) (lf 1117015860944044072) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 8191183105831576469512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772442787) (lf 11543863340))) (node (node (node (lf 1409392645) (lf 1117015862219309152) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 9150593969139103825978) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 6789122476433113088020) (lf 7449731143) (lf 7449731143)) (lf 2015454)) (node (node (lf 1187979) (lf 123158724870216) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 9150611991234194735176) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 7969822186842263846938) (lf 122610110881943) (lf 122610110881943)) (lf 3162411)) (node (node (lf 963870386419851398) (lf 9150620974244193681436) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911309487) (lf 6124985639985762959368) (lf 105015911309487) (lf 105015911309487)) (node (lf 1745101) (lf 7453367402570055188518) (lf 1745101) (lf 1745101)) (lf 3211615)) (node (node (lf 106113677893777) (lf 9150485875051465343020) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 6051198665889813790732) (lf 127008023044291) (lf 127008023044291)) (lf 15504007335) (lf 16644137080))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 7896161332227578953792) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1843405) (lf 7453376399873705295892) (lf 1843405) (lf 1843405)) (lf 3383707)) (node (node (lf 1140957193) (lf 136353669906516) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 8634058127770183745620) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 972865486348222496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440955)) (node (node (lf 8043618171440365453450) (lf 900822184887795752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115624272032) (lf 7305604282303086018568) (lf 106115624272032) (lf 106115624272032)) (node (lf 14967070927) (lf 999906875724562480) (lf 14967070927) (lf 14967070927)) (lf 3457387)) (node (node (lf 11476983971) (lf 9150422830154240180278) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 6125012663782550487052) (lf 14564270279) (lf 14564270279)) (lf 61030076604459) (lf 112159514787880)))) (node (node (node (node (lf 155655) (lf 1008911878976176192) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 9150548930943806783542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 7305658327697637818380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023603)) (node (node (lf 1138699) (lf 109963377180726) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 8043699260418551283784) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 882787994900496406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227925)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 8486511200076538052698) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 7969759141945038684196) (lf 136904298930389) (lf 136904298930389)) (lf 3457353)) (node (node (lf 2214846491) (lf 1026932871938015272) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 765686706665242632) (lf 46734412161093) (lf 46734412161093)) (lf 1859683) (lf 3219847))) (node (node (node (lf 1204363) (lf 1035944469373550603) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 8412616119798322495546) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 5682272796012252938260) (lf 13758980237) (lf 13758980237)) (lf 2023655)) (node (node (lf 112711552868493) (lf 116561118134336) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 9150548940839411433544) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 7305631313796454940698) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178785)) (node (node (lf 954848892909928580) (lf 9150485866255372320796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 5682227753418909384712) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698504347) (lf 882796790993518630) (lf 14698504347) (lf 14698504347)) (lf 3359063)) (node (node (lf 14966579355) (lf 8043600165833586163756) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 7969876220142187741192) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 195719848542244) (lf 12886007872))) (node (node (node (lf 4630683653) (lf 1117019160754192486) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 7527172407557188288576) (lf 129205167055019) (lf 129205167055019)) (node (lf 1827023) (lf 6789149498030877360148) (lf 1827023) (lf 1827023)) (lf 16510599358)) (node (node (lf 1695889) (lf 116561923440716) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 9150539935839179931724) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 6272631663363885400096) (lf 122609976631495) (lf 122609976631495)) (lf 3309867)) (node (node (lf 85231410240267290920763402) (lf 864785690750451752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 7453151213295266594824) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 8191327237512327004198) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 1008911880453079196) (lf 9150539918246993887276) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486466157489772093574) (lf 6789068428839538032652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 127008828350631) (lf 864776899690758172))) (node (node (node (lf 581639) (lf 12885426216) (lf 581639) (lf 581639)) (node (lf 95119165653132) (lf 8634031095177303195712) (lf 95119165653132) (lf 95119165653132)) (node (lf 1646737) (lf 8191327227616722354196) (lf 1646737) (lf 1646737)) (lf 3260681)) (node (node (lf 3288473609) (lf 126458199326806) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 8634085149367948017748) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 7969822190140798730272) (lf 66526426882133) (lf 66526426882133)) (lf 3244351)) (node (node (lf 18143888236557) (lf 900825483422728232) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 6789122469836043321352) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 7969876246530466807864) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309935)) (node (node (lf 15235113123) (lf 9150449851752004452406) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 7231817308207136849932) (lf 119310502125705) (lf 119310502125705)) (lf 15772434634) (lf 125353654517800)))) (node (node (node (node (lf 286739) (lf 954873077803057159) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 9150593966940080570422) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314800843) (lf 7969759128750899150860) (lf 129207314800843) (lf 129207314800843)) (lf 135255098540210)) (node (node (lf 614411) (lf 125356540198966) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 8633995070778330677320) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522516036) (lf 7305739397988488773654) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227927)) (node (node (lf 14161240211) (lf 900805692213231644) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 9150639022727563657306) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117012018962530504) (lf 891802890870849572) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3260747)) (node (node (lf 2080595991) (lf 1026937269984591912) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 828737101985349640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504023779) (lf 85770966892555))) (node (node (node (lf 1597587) (lf 1026940571136852058) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 9150503897146556252218) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679557) (lf 6272586620770541846548) (lf 1679557) (lf 1679557)) (lf 16577781943)) (node (node (lf 7527046286980976582794) (lf 125357211287616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416606357) (lf 8634058121173113978952) (lf 12416606357) (lf 12416606357)) (node (lf 48934106488855) (lf 6272640667264605274138) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 10256777044238822162438) (lf 9150539909450900865052) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11732417495893667069982) (lf 630578717843881992) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 7010591501604692099110) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342681)) (node (node (lf 1318945) (lf 7822284272944942678060) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 7969885227341442498568) (lf 56630687899719) (lf 56630687899719)) (lf 15369789605) (lf 14362402902))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 8265042170506912530496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893214409) (lf 7231889370199221420052) (lf 13893214409) (lf 13893214409)) (lf 3162371)) (node (node (lf 1302663) (lf 128656551526476) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 9150593979034708475980) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 6789149504627947126816) (lf 122609976533143) (lf 122609976533143)) (lf 3211569)) (node (node (lf 102814874558611) (lf 1008900880973791272) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 5903633718300100444168) (lf 1581121) (lf 1581121)) (node (lf 12913153249393488019486) (lf 7453340383171314171946) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3457381)) (node (node (lf 1335331) (lf 9150566939844758159404) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 7453151215494289850380) (lf 40136939708425) (lf 40136939708425)) (lf 2040039) (lf 1008892087498440732))) (node (node (node (lf 1630343) (lf 15033172008) (lf 1630343) (lf 1630343)) (node (lf 11611177100) (lf 9150548936441364922432) (lf 11611177100) (lf 11611177100)) (node (lf 5839167571) (lf 7305604289999667413014) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 1187981) (lf 125358956118106) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 9150621005030519259220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 7969885240535582031904) (lf 53332287332425) (lf 53332287332425)) (lf 3547567)) (node (node (lf 1279039888305635340) (lf 981890277923356712) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 6272631650169745866760) (lf 13356277955) (lf 13356277955)) (node (lf 6510338081) (lf 891813888671662136) (lf 6510338081) (lf 6510338081)) (lf 3391859)) (node (node (lf 10773096719422698307588) (lf 8043681236124437119030) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490495625) (lf 6051252709085342334988) (lf 13490495625) (lf 13490495625)) (lf 129207784521898) (lf 1116987274916986924)))) (node (node (node (node (lf 1106053) (lf 1117002668079775816) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 7379562422871689527354) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 891789696731316236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147447)) (node (node (lf 1663115) (lf 109963645616186) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681310224) (lf 8265096218100487585864) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564368595) (lf 7305793441184017317910) (lf 14564368595) (lf 14564368595)) (lf 3162395)) (node (node (lf 10182981046450943836164) (lf 7379517370382741323804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 8634112177562782056544) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 7969903257133114802212) (lf 52232909840411) (lf 52232909840411)) (lf 3457357)) (node (node (lf 6375596055) (lf 1008926169741606952) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 7231952413996934955016) (lf 125908377215173) (lf 125908377215173)) (lf 15772475619) (lf 10470088732))) (node (node (node (lf 872488965) (lf 1026943869671735392) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 8265105217603160948794) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 7969687075554907602964) (lf 5302214727) (lf 5302214727)) (lf 16712130745)) (node (node (lf 647185) (lf 112163608428616) (lf 647185) (lf 647185)) (node (lf 12349489300) (lf 8634085142770878251080) (lf 12349489300) (lf 12349489300)) (node (lf 122610110882003) (lf 7010528444612839030810) (lf 122610110882003) (lf 122610110882003)) (lf 3260711)) (node (node (lf 118209782145171) (lf 8486511165991677591580) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372719) (lf 5534689829625983565832) (lf 106115691372719) (lf 106115691372719)) (node (lf 1794205) (lf 7969822193439333613606) (lf 1794205) (lf 1794205)) (lf 3473755)) (node (node (lf 10625612834976808796176) (lf 7822320301741961707564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 972852293685411848) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 61029808136231) (lf 15301927012))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 9150485886046581620800) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843407) (lf 7305793440084505690132) (lf 1843407) (lf 1843407)) (lf 3252619)) (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 8265105231896812109908) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 7305676353091263610912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408183)) (node (node (lf 120409073868947) (lf 1116987273641295912) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953509409) (lf 7969669054559328321544) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321431) (lf 909828284765110320) (lf 15101321431) (lf 15101321431)) (lf 3457383)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 5682272791614206427148) (lf 13490512069) (lf 13490512069)) (lf 2040009) (lf 1116978478823964700))) (node (node (node (lf 9740205138888510980100) (lf 100067101294636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 8486511185782886891584) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7231862349700968775702) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 8412724221582542372950) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565960) (lf 6789149506826970382372) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260741)) (node (node (lf 86322065875085) (lf 1116998268757737512) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 7305649318299359805448) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 7305793463174249873470) (lf 15101321377) (lf 15101321377)) (lf 3539315)) (node (node (lf 11611185285) (lf 9150485880549023481910) (lf 11611185285) (lf 11611185285)) (node (lf 14564270217) (lf 7231844329804901122060) (lf 14564270217) (lf 14564270217)) (lf 1648378493358686254) (lf 1026920779927552054))))) (node (node (node (node (node (lf 155653) (lf 1116994971498381370) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 9150539923744552026166) (lf 30239321546787) (lf 30239321546787)) (node (lf 99739700883462732043010058) (lf 7969732107153134878732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1666396739890462770)) (node (node (lf 900799099506311300) (lf 128654404042796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 9150639008433912496192) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 6789167513528898502678) (lf 14430134419) (lf 14430134419)) (lf 3326223)) (node (node (lf 10403094675) (lf 136354743648356) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 9150621006130030886998) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509769) (lf 7010528450110397169700) (lf 123709622509769) (lf 123709622509769)) (lf 3260743)) (node (node (lf 10537312397) (lf 1053952271081603112) (lf 10537312397) (lf 10537312397)) (node (lf 8338874188302428700867) (lf 7231871349203642138632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15101272225) (lf 3473785))) (node (node (node (lf 1204359) (lf 963886877550231636) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 7896107285733515526202) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495237412451287052) (lf 7305793435686459179020) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130791)) (node (node (lf 81000834017446539126980612) (lf 126456320278586) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 8043744296414825070664) (lf 1466531) (lf 1466531)) (node (lf 14564368533) (lf 6272613645666841002010) (lf 14564368533) (lf 14564368533)) (lf 3375389)) (node (node (lf 10537312389) (lf 9150449837458353291292) (lf 10537312389) (lf 10537312389)) (node (lf 102816283967642) (lf 9150639029324633423974) (lf 102816283967642) (lf 102816283967642)) (node (lf 1558295504352788506) (lf 7231889380094826070054) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473749)) (node (node (lf 14966595743) (lf 1117018059967332392) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 828737105609293832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8634112179769926238370) (lf 12214919222))) (node (node (node (lf 2483134469) (lf 1117018061242564708) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 9150611983537613340730) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 7231844334202947633172) (lf 7449862223) (lf 7449862223)) (lf 2015422)) (node (node (lf 1187975) (lf 125357748158536) (lf 1187975) (lf 1187975)) (node (lf 34638441930791) (lf 8634112164368642523208) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 7305793443383040573466) (lf 135804250415303) (lf 135804250415303)) (lf 3195179)) (node (node (lf 7896026205551422750854) (lf 9150638988642703196188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911309471) (lf 6789068426640514777096) (lf 105015911309471) (lf 105015911309471)) (node (lf 1745053) (lf 7969876236634862157862) (lf 1745053) (lf 1745053)) (lf 3277151)) (node (node (lf 123708011454609) (lf 8633995055385167888428) (lf 123708011454609) (lf 123708011454609)) (node (lf 7896134315035445444742) (lf 6124985642184786214924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16577781959) (lf 85770966990876))) (node (node (node (lf 73735) (lf 11543085096) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 8043735284817523802176) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101173905) (lf 7969885233938512265236) (lf 15101173905) (lf 15101173905)) (lf 3178761)) (node (node (lf 2214731789) (lf 119861129461846) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 9150566961834990714964) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 7231952427191074488352) (lf 1777753) (lf 1777753)) (lf 3506491)) (node (node (lf 8043618172539877081226) (lf 1008908577555300392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953518240) (lf 6051252706886319079432) (lf 12953518240) (lf 12953518240)) (node (lf 14967070879) (lf 972886377069330480) (lf 14967070879) (lf 14967070879)) (lf 3162479)) (node (node (lf 12013854883) (lf 7379562420672666271798) (lf 12013854883) (lf 12013854883)) (node (lf 1646791) (lf 6272586616372495335436) (lf 1646791) (lf 1646791)) (lf 1630363545429098538) (lf 119856096297000)))) (node (node (node (node (lf 155659) (lf 1035933474257109003) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 9150566945342316298294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 765688905688498188) (lf 129206375243971) (lf 129206375243971)) (lf 1859795)) (node (node (lf 106507) (lf 116560447045686) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 8265060189303468556360) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 891795194289455126) (lf 1744981) (lf 1744981)) (lf 3277077)) (node (node (lf 12013723795) (lf 774704900767809564) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 9150593986731289870426) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843240136) (lf 765702103988781092) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3162443)) (node (node (lf 2214846487) (lf 1117004865827602472) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 6789167505832317108232) (lf 55530505183301) (lf 55530505183301)) (lf 6913040483) (lf 3416479))) (node (node (node (lf 1335435) (lf 1117009264881107028) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 8486403096093294919738) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980293) (lf 7231799298206673846292) (lf 13758980293) (lf 13758980293)) (lf 2023639)) (node (node (lf 6346382602072256233604) (lf 117660629778496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 8265123239698251857992) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 7969714100451206758426) (lf 1761367) (lf 1761367)) (lf 3211553)) (node (node (lf 1237015) (lf 8633995046589074866204) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 5903588682303826657288) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 891803990382477350) (lf 122610245066955) (lf 122610245066955)) (lf 3408215)) (node (node (lf 12819095703) (lf 9150404810258172526636) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8191237149027105013768) (lf 1630279) (lf 1630279)) (lf 1603336999258325028) (lf 13422878792))) (node (node (node (lf 9463472261) (lf 1117021359777448042) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 7822320312737077985344) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 7231871355800711905300) (lf 13893198023) (lf 13893198023)) (lf 991329)) (node (node (lf 1302667) (lf 119860458373196) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 9150548943038434689100) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 738678303040503840) (lf 122609976631447) (lf 122609976631447)) (lf 3326251)) (node (node (lf 85232590831888008332066826) (lf 900814488306286632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 7969660047360073564168) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034775) (lf 972870983906361386) (lf 53332690034775) (lf 53332690034775)) (lf 3375461)) (node (node (lf 8265006124671624773776) (lf 8265105209906579554348) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486466157489704943750) (lf 7010429357724455305228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 135805189808295) (lf 918820095219302428))) (node (node (node (lf 1122439) (lf 13422362664) (lf 1122439) (lf 1122439)) (node (lf 11611226276) (lf 9150539929242110165056) (lf 11611226276) (lf 11611226276)) (node (lf 1843345) (lf 5903651740395191353366) (lf 1843345) (lf 1843345)) (lf 3293449)) (node (node (lf 3288604689) (lf 128657222615126) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 9150593983432754987092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 7305766425083811184672) (lf 53332287348809) (lf 53332287348809)) (lf 3277119)) (node (node (lf 15944730714125) (lf 918839882200645672) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 7305631303900850290696) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 882806689416904760) (lf 1843297) (lf 1843297)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 7527172402059630149686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 7305604284502109274124) (lf 13490512009) (lf 13490512009)) (lf 15772434602) (lf 128652189450280)))) (node (node (node (node (lf 548883) (lf 981894679258415176) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 9150611981338590085174) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 828739301008605196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543)) (node (node (lf 1155211) (lf 128655075131446) (lf 1155211) (lf 1155211)) (node (lf 26941055115281) (lf 9150503904843137646664) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531272257522515988) (lf 7453313350578433622038) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 1116978477548240924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 8486529217773582450784) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454570696) (lf 972867685371478052) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3293515)) (node (node (lf 4228112411) (lf 1117009263874179112) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 882780298319101960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772459235) (lf 123154362793995))) (node (node (node (lf 1597603) (lf 1035947767908483083) (lf 1597603) (lf 1597603)) (node (lf 31339370061833) (lf 7896161328929044070458) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758931085) (lf 6789095454835348815892) (lf 13758931085) (lf 13758931085)) (lf 16577650871)) (node (node (lf 7527046286980775231620) (lf 126456722931776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12013838485) (lf 9150566955237920948296) (lf 12013838485) (lf 12013838485)) (node (lf 52232641372183) (lf 6789149501329412243482) (lf 52232641372183) (lf 52232641372183)) (lf 3162407)) (node (node (lf 10256777044239291965446) (lf 9150548916650155622428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691405487) (lf 6789032397843495747592) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843419) (lf 7231952430489609371686) (lf 1843419) (lf 1843419)) (lf 3359067)) (node (node (lf 35736342749213) (lf 8265006130714777223212) (lf 35736342749213) (lf 35736342749213)) (node (lf 98530627489893313900199942) (lf 8191246156226359771144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15369543845) (lf 14630871130))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 8412616123096857378880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101190349) (lf 882786895388868628) (lf 15101190349) (lf 15101190349)) (lf 3187075)) (node (node (lf 1433735) (lf 136353133035596) (lf 1433735) (lf 1433735)) (node (lf 101717107957911) (lf 9150611993433217990732) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 7231871362397781671968) (lf 135804653068439) (lf 135804653068439)) (lf 3244337)) (node (node (lf 120407060603027) (lf 1026915279751708712) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356228145) (lf 6789077433839769534472) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913148743045081579550) (lf 7969876238833885413418) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506533)) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 7969660049559096819724) (lf 48933166964745) (lf 48933166964745)) (lf 1892553) (lf 1008892087766876188))) (node (node (node (lf 1122313) (lf 15301640232) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8265123235300205346880) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 7231844335302459260950) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 10805715081) (lf 128657491050586) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 9150639019429028773972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 972865487824945184) (lf 66526963769429) (lf 66526963769429)) (lf 3178821)) (node (node (lf 1279039888305586188) (lf 1008911876090232872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 738665108900970504) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 7969903268128231079992) (lf 6510288929) (lf 6510288929)) (lf 3424627)) (node (node (lf 10773348921001831055364) (lf 8265042165009354391606) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270277) (lf 6125039685380314759180) (lf 14564270277) (lf 14564270277)) (lf 61030076833839) (lf 918834388870463542)))) (node (node (node (node (lf 1138821) (lf 981896878281670732) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 8265006138411358617658) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 972854491231944716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798679)) (node (node (lf 1155085) (lf 116560715481146) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 8412670170690432434248) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 7453367393773962166294) (lf 119311307530437) (lf 119311307530437)) (lf 3195163)) (node (node (lf 1243039678052057092) (lf 9150404801462079504412) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015911276699) (lf 9150621011627589025888) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 8191327236412815376420) (lf 50033349713947) (lf 50033349713947)) (lf 3490125)) (node (node (lf 6375858207) (lf 1117012562409111592) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 7305739390291907379208) (lf 125907840311429) (lf 125907840311429)) (lf 15504007363) (lf 10470121500))) (node (node (node (lf 1409359877) (lf 1035951066443415563) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 9150548933142830039098) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 6051252713483388846100) (lf 6375989323) (lf 6375989323)) (lf 16711884985)) (node (node (lf 253963) (lf 116561655005256) (lf 253963) (lf 253963)) (node (lf 101167016476820) (lf 9150593976835685220424) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311441748167) (lf 7969759136447480545306) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 819742003734659206) (lf 9150593952646429409308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 5682263782215928414216) (lf 12953575607) (lf 12953575607)) (node (lf 1843413) (lf 8191183122324250886182) (lf 1843413) (lf 1843413)) (lf 3490139)) (node (node (lf 10625756950164884652048) (lf 8265042159511796252716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 5534689831825006821388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13208400242012121219110) (lf 15436144742))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 7822338327135587500096) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173961) (lf 7453367392674450538516) (lf 15101173961) (lf 15101173961)) (lf 3318163)) (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 8412679184486756958292) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 7969759139746015428640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522871)) (node (node (lf 6862900449933387776138) (lf 963870381587218472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389089) (lf 5903651732698609958920) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 972878680487821360) (lf 15101321423) (lf 15101321423)) (lf 3359083)) (node (node (lf 11476967587) (lf 8634112148975479734316) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 6789077436038792790028) (lf 119310502125765) (lf 119310502125765)) (lf 136354878750920) (lf 100059182333963))) (node (node (node (lf 79791760605864921497911300) (lf 116559775957036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 8634085138372831739968) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 6789149499130388987926) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 8634085150467459645526) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900403601495457864) (lf 7231871364596804927524) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3342661)) (node (node (lf 10537361557) (lf 918844280247222312) (lf 10537361557) (lf 10537361557)) (node (lf 14161600707) (lf 7969732104954111623176) (lf 14161600707) (lf 14161600707)) (node (lf 15101321433) (lf 8191246189211708604484) (lf 15101321433) (lf 15101321433)) (lf 3252619)) (node (node (lf 15369347237) (lf 8265060179407863906358) (lf 15369347237) (lf 15369347237)) (node (lf 1646729) (lf 7305631306099873546252) (lf 1646729) (lf 1646729)) (lf 13503516619794991923246) (lf 1053942377691824182))))) (node (node (node (node (node (lf 286725) (lf 918839886428602432) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 8265105215404137693238) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 6272640659568023879692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023651)) (node (node (lf 109960357789828) (lf 136350985551916) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 7822338331533634011208) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 7453250300183650320406) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 12013707411) (lf 128658296356966) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 9150639020528540401750) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 7231889378995314442276) (lf 136904298930391) (lf 136904298930391)) (lf 3293511)) (node (node (lf 720662262378037388) (lf 954875276826345512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 7305658325498614562824) (lf 1613893) (lf 1613893)) (lf 1843361) (lf 3506553))) (node (node (node (lf 1335431) (lf 1008922873824018516) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8043681238323460374586) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980293) (lf 7969876222341210996748) (lf 13758980293) (lf 13758980293)) (lf 16712130775)) (node (node (lf 95117487743109) (lf 136351925076026) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466515) (lf 8265105225299742343240) (lf 1466515) (lf 1466515)) (node (lf 119311307415701) (lf 6789122479731647971354) (lf 119311307415701) (lf 119311307415701)) (lf 3490077)) (node (node (lf 14295474325) (lf 7527172387765978988572) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 5460866824533992112136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070923) (lf 7453250308979743342630) (lf 14967070923) (lf 14967070923)) (lf 3490133)) (node (node (lf 10671579287) (lf 1117019159478976552) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 7305766411889671651336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876069) (lf 12214951990))) (node (node (node (lf 4630618117) (lf 1053968765970890854) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 9150620990736868098106) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695947) (lf 7305631310497920057364) (lf 1695947) (lf 1695947)) (lf 16510599358)) (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (node (lf 31339772698647) (lf 9150620998433449492552) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 7969876230037792391194) (lf 119311441649815) (lf 119311441649815)) (lf 3244331)) (node (node (lf 1269787) (lf 819749693805658152) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 7231790284410349322248) (lf 12819325111) (lf 12819325111)) (node (lf 1679517) (lf 8191237165519779430438) (lf 1679517) (lf 1679517)) (lf 3318163)) (node (node (lf 864779649745649808) (lf 7896161321232462676012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486430125394151096454) (lf 6272559594774731063308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577781927) (lf 85771235426332))) (node (node (node (lf 188423) (lf 12214255656) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 8265096213702441074752) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679505) (lf 8191246162823429537812) (lf 1679505) (lf 1679505)) (lf 3211529)) (node (node (lf 3288473613) (lf 123159664394326) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 8412724220483030745172) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 7305739403486046912544) (lf 53332287348821) (lf 53332287348821)) (lf 3522875)) (node (node (lf 1286173) (lf 1053944574500093992) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 6125039683181291503624) (lf 1597507) (lf 1597507)) (node (lf 14967038159) (lf 999917870841004080) (lf 14967038159) (lf 14967038159)) (lf 3260783)) (node (node (lf 15235080355) (lf 7896071254737473241142) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 693631311650439180) (lf 13490512009) (lf 13490512009)) (lf 1630361895557480490) (lf 123154362794024)))) (node (node (node (node (lf 286731) (lf 1053947875249963072) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 8412724203990356328502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314784459) (lf 6789167508031340363788) (lf 129207314784459) (lf 129207314784459)) (lf 1859763)) (node (node (lf 221195) (lf 117659958689846) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 8412634141893413404744) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369477) (lf 972859988790083606) (lf 48933972369477) (lf 48933972369477)) (lf 3162391)) (node (node (lf 14161207443) (lf 819740897712603164) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 9150612001129799385178) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905638600) (lf 828752495148138532) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3195211)) (node (node (lf 4228128799) (lf 963886874261880872) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 7305676339897124077576) (lf 55531042054213) (lf 55531042054213)) (lf 7181475939) (lf 3383707))) (node (node (node (lf 1597579) (lf 1117009265149542484) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 8633977048683239768122) (lf 31339370061861) (lf 31339370061861)) (node (lf 112713566560397) (lf 6051225691885624573972) (lf 112713566560397) (lf 112713566560397)) (lf 2023607)) (node (node (lf 7526974222789667537028) (lf 119859653066816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 8412697192288196706376) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 6272631660065350516762) (lf 52232775721031) (lf 52232775721031)) (lf 3244321)) (node (node (lf 10256632915856606773254) (lf 9150503880653881835548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 6051162634893771505672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 909818389160394790) (lf 122610245066907) (lf 122610245066907)) (lf 3178841)) (node (node (lf 14966579351) (lf 9150422824656682041388) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 882780301137838088) (lf 47834058006599) (lf 47834058006599)) (lf 195719848296484) (lf 13691314252))) (node (node (node (lf 10000343173) (lf 10469310492) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 7896107289032050409536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 7305658332095684329492) (lf 14966972619) (lf 14966972619)) (lf 991297)) (node (node (lf 1433739) (lf 123158993305676) (lf 1433739) (lf 1433739)) (node (lf 93696104730989123407855654) (lf 9150566957436944203852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 7969732118148251156512) (lf 118211661586583) (lf 118211661586583)) (lf 3522861)) (node (node (lf 85232590957989897410068490) (lf 954857684640038952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292319) (lf 8191020976244990836744) (lf 12819292319) (lf 12819292319)) (node (lf 105784551419033653416149022) (lf 7231952432688632627242) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391845)) (node (node (lf 1008911880453079184) (lf 9150548925446248644652) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646665) (lf 7231790286609372577804) (lf 1646665) (lf 1646665)) (lf 1108012517094375590) (lf 954848891969896476))) (node (node (node (lf 1237127) (lf 14227767336) (lf 1237127) (lf 1237127)) (node (lf 11611226252) (lf 8265105220901695832128) (lf 11611226252) (lf 11611226252)) (node (lf 1008919579920498832) (lf 6272586621870053474326) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3326217)) (node (node (lf 9731940489) (lf 136353804124246) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8486529211176512684116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 7969876233336327274528) (lf 66526963769431) (lf 66526963769431)) (lf 3309887)) (node (node (lf 18143888187405) (lf 954868679756480552) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 7969714090555602108424) (lf 5570617411) (lf 5570617411)) (node (lf 6510338137) (lf 7453376419664914595896) (lf 6510338137) (lf 6510338137)) (lf 3482023)) (node (node (lf 1351717) (lf 7822320307239519846454) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 7453178237092054122508) (lf 14564270277) (lf 14564270277)) (lf 15772237994) (lf 136348770959400)))) (node (node (node (node (lf 548899) (lf 1026930675532202056) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 9150620988537844842550) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 855760899175481356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147495)) (node (node (lf 1269899) (lf 136351656640566) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 7896161336625625464904) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531270608053633044) (lf 7969822184643240591382) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293463)) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 8634103170363527299168) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117015867454554312) (lf 7231952429390097743908) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3342667)) (node (node (lf 6375596059) (lf 1008923970718318632) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 891787497708060680) (lf 125907840311491) (lf 125907840311491)) (lf 15369789635) (lf 126452897726475))) (node (node (node (lf 7158066364012550996100) (lf 1053962168901124186) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724719606218145828) (lf 8265096210403906191418) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679501) (lf 7231817312605183361044) (lf 1679501) (lf 1679501)) (lf 2039929)) (node (node (lf 253969) (lf 128655746220096) (lf 253969) (lf 253969)) (node (lf 12416491669) (lf 8412724213885960978504) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038939215151174) (lf 765696602269892634) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211559)) (node (node (lf 84023517546408279781031942) (lf 9150566931048665137180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405471) (lf 7305541231908302716936) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794261) (lf 7305739406784581795878) (lf 1794261) (lf 1794261)) (lf 3391835)) (node (node (lf 53328528777233) (lf 9150449846254446313516) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217785703672605851654) (lf 7969903241739952013320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 125909249589412) (lf 15033491552))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 8486403099391829803072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695949) (lf 891794094777827348) (lf 1695949) (lf 1695949)) (lf 3195139)) (node (node (lf 1695879) (lf 117661971955796) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 9150621000632472748108) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 7305658338692754096160) (lf 135804116066455) (lf 135804116066455)) (lf 3309873)) (node (node (lf 120409073885339) (lf 1035922479140667432) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356228129) (lf 7231799291609604079624) (lf 35738356228129) (lf 35738356228129)) (node (lf 123710025195735) (lf 882806686598234160) (lf 123710025195735) (lf 123710025195735)) (lf 3539301)) (node (node (lf 2885984291) (lf 8634085127377715462188) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 8191020978444014092300) (lf 48933166948361) (lf 48933166948361)) (lf 2040037) (lf 1026906486276390940))) (node (node (node (lf 40134926016521) (lf 15435874344) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 9150566950839874437184) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 7305631311597431685142) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 1187977) (lf 136354072559706) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 8265123247394833252438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 6272640672762163413028) (lf 66526426865737) (lf 66526426865737)) (lf 3195205)) (node (node (lf 88521223397525) (lf 1026926274868150312) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 6789140484234552836104) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 8191327247407931654200) (lf 15101321433) (lf 15101321433)) (lf 3473779)) (node (node (lf 11611185315) (lf 8412616117599299239990) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 6272613637970259607564) (lf 119310502109321) (lf 119310502109321)) (lf 13503516619794991923246) (lf 981884783653765174)))) (node (node (node (node (lf 1204357) (lf 1008918476045942860) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 9150449853951027707962) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 7231952416195958210572) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 42334217805837) (lf 117660227125306) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 8486457146985404858440) (lf 3959873587) (lf 3959873587)) (node (lf 14295916741) (lf 8191246163922941165590) (lf 14295916741) (lf 14295916741)) (lf 3244315)) (node (node (lf 1243039678521843716) (lf 9150422815860589019164) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105015911211163) (lf 9150639026026098540640) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 972867686848200740) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375445)) (node (node (lf 10805829787) (lf 1026943867054456872) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 7453313342881852227592) (lf 125908377182341) (lf 125908377182341)) (lf 15504007331) (lf 1105960))) (node (node (node (lf 2483101701) (lf 1053965467436007520) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 9150566947541339553850) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 6125039689778361270292) (lf 7449731147) (lf 7449731147)) (lf 136905708208312)) (node (node (lf 647199) (lf 117661166649416) (lf 647199) (lf 647199)) (node (lf 11946721428) (lf 8486529204579442917448) (lf 11946721428) (lf 11946721428)) (node (lf 119311441748119) (lf 7231952423892539605018) (lf 119311441748119) (lf 119311441748119)) (lf 3326247)) (node (node (lf 963857191810515078) (lf 8634103132980131954716) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 5903624711100845686792) (lf 12953575599) (lf 12953575599)) (node (lf 1843405) (lf 828753598283710502) (lf 1843405) (lf 1843405)) (lf 3539291)) (node (node (lf 10625756967207516225552) (lf 8412616112101741101100) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023060679) (lf 5682263784414951669772) (lf 127008023060679) (lf 127008023060679)) (lf 13208400238163494748198) (lf 15704612970))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8265060184905422045248) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679561) (lf 7969876226739257507860) (lf 1679561) (lf 1679561)) (lf 3514795)) (node (node (lf 7600842271574581133446) (lf 126458065109076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 9150548947436481200212) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 882793492458635296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359035)) (node (node (lf 8043492070650799079562) (lf 1053942375476805672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953567416) (lf 6272586614173472079880) (lf 12953567416) (lf 12953567416)) (node (lf 15101321375) (lf 891820483057057840) (lf 15101321375) (lf 15101321375)) (lf 3391851)) (node (node (lf 12013838499) (lf 9150620983040286703660) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 7231799293808627335180) (lf 13490512069) (lf 13490512069)) (lf 1925227) (lf 100064886702120))) (node (node (node (lf 9740205152083120300038) (lf 117659287601196) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 9150593972437638709312) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7231871356900223533078) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136297) (lf 9150593984532266614870) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987498056) (lf 7305658340891777351716) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3162439)) (node (node (lf 88521223348365) (lf 954873077803057192) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 6272640657369000624136) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 8191327254005001420868) (lf 123710025179297) (lf 123710025179297)) (lf 3375481)) (node (node (lf 125905692565637) (lf 9150503894947532996662) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 7969714092754625363980) (lf 14564270217) (lf 14564270217)) (lf 974899) (lf 864793392365174842))))) (node (node (node (node (node (lf 548869) (lf 981890281211904064) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 8486466144289054965814) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291233317385855918090) (lf 6789149493632830849036) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023635)) (node (node (lf 109960827576454) (lf 105565330604086) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 7896125307828606435400) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 828744798566744086) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 8412724223781565628506) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043081) (lf 7453250307880231714852) (lf 136903762043081) (lf 136903762043081)) (lf 3342663)) (node (node (lf 1302559) (lf 1008918473160097832) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 7969741112153366380552) (lf 46734143692867) (lf 46734143692867)) (lf 15101272225) (lf 3187075))) (node (node (node (lf 1597575) (lf 1008922874092453972) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 8265042167208377647162) (lf 31339370061863) (lf 31339370061863)) (node (lf 1679563) (lf 8191327223218675843084) (lf 1679563) (lf 1679563)) (lf 16712130743)) (node (node (lf 95118293082253) (lf 109964048269376) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856883) (lf 8412679177889687191624) (lf 12550856883) (lf 12550856883)) (node (lf 14295802005) (lf 7231844337501482516506) (lf 14295802005) (lf 14295802005)) (lf 3522845)) (node (node (lf 14295408773) (lf 8265042150715703230492) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 5534653800828964536328) (lf 1564735) (lf 1564735)) (node (lf 14967070875) (lf 828753594659766310) (lf 14967070875) (lf 14967070875)) (lf 3539285)) (node (node (lf 12819095707) (lf 1117021358502264872) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 7305793433487435923464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 195719848542276) (lf 12483387450))) (node (node (node (lf 2483200005) (lf 1117019159478976523) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 9150639005135377612858) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695943) (lf 7969714097152671875092) (lf 1695943) (lf 1695943)) (lf 1818814)) (node (node (lf 1433745) (lf 136352864600136) (lf 1433745) (lf 1433745)) (node (lf 34638307680295) (lf 9150639012831959007304) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415255) (lf 6125057710773940551712) (lf 135804250415255) (lf 135804250415255)) (lf 3260715)) (node (node (lf 50031738724379) (lf 837764092583575592) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 7305577260705321746440) (lf 12819325103) (lf 12819325103)) (node (lf 1008926177527169180) (lf 7969885243834116915238) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3342687)) (node (node (lf 1008894837821505680) (lf 8265096202707324796972) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486466154191170060422) (lf 666609713886167052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15503777959) (lf 819740903416971292))) (node (node (node (lf 319495) (lf 12482723880) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 8486457142587358347328) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843401) (lf 891794097462362132) (lf 1843401) (lf 1843401)) (lf 3227913)) (node (node (lf 2214731785) (lf 125358687682646) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 8486511196778003169364) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 7453313356075991760928) (lf 48934106603593) (lf 48934106603593)) (lf 3162431)) (node (node (lf 18143888236565) (lf 1116994970222805032) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 720650710391455752) (lf 4765294659) (lf 4765294659)) (node (lf 14967038111) (lf 7305793459875714990136) (lf 14967038111) (lf 14967038111)) (lf 3285391)) (node (node (lf 12013887651) (lf 8265006136212335362102) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 6789095450437302304780) (lf 14564270279) (lf 14564270279)) (lf 129207851638955) (lf 123154631229480)))) (node (node (node (node (lf 548875) (lf 1116998270033264704) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 8634085132875273601078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 7453250294686092181516) (lf 129206509461699) (lf 129206509461699)) (lf 1728691)) (node (node (lf 352267) (lf 123157516910646) (lf 352267) (lf 352267)) (node (lf 35737416622121) (lf 8486421118188385828936) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 7231952421693516349462) (lf 48933972254741) (lf 48933972254741)) (lf 3211543)) (node (node (lf 12013756563) (lf 864776894657396764) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 9150621008329054142554) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570708) (lf 855774093315014692) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244363)) (node (node (lf 6375612447) (lf 1008922871206674472) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 7969759126551875895304) (lf 55531042086981) (lf 55531042086981)) (lf 7181492323) (lf 1105931))) (node (node (node (lf 1335443) (lf 1008926172627337306) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 9150485882748046737466) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980237) (lf 6125012668180596998164) (lf 13758980237) (lf 13758980237)) (lf 16577781975)) (node (node (lf 7527046280383705464964) (lf 123158187999296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606373) (lf 8486484168583169130568) (lf 12416606373) (lf 12416606373)) (node (lf 52232775720983) (lf 738675004505620506) (lf 52232775720983) (lf 52232775720983)) (lf 3277089)) (node (node (lf 10256777031044682629126) (lf 8634031075386093895708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 6272523563778688778248) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 972868784883105830) (lf 122610245001371) (lf 122610245001371)) (lf 3277145)) (node (node (lf 14966841503) (lf 7527136367765052981292) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 7453376393276635529224) (lf 56630151028807) (lf 56630151028807)) (lf 15369789637) (lf 14228185172))) (node (node (node (lf 11074084997) (lf 94568469331996) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 8043681241621995257920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 765693303735009300) (lf 14966972615) (lf 14966972615)) (lf 794689)) (node (node (lf 1695883) (lf 125358016593996) (lf 1695883) (lf 1695883)) (node (lf 93696104703966975552176150) (lf 8412724216084984234060) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068487) (lf 747685502295261216) (lf 135804653068487) (lf 135804653068487)) (lf 3178801)) (node (node (lf 102815008792731) (lf 963864884028997672) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084410014100092207262) (lf 666607519023661064) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913153249393756454942) (lf 7453313361573549899818) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424613)) (node (node (lf 1008911880453062800) (lf 8486484153190006341676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 7305577262904345001996) (lf 48933166964805) (lf 48933166964805)) (lf 1892581) (lf 981870490002604060))) (node (node (node (lf 1368199) (lf 14362001448) (lf 1368199) (lf 1368199)) (node (lf 95119165653132) (lf 8486466149786613104704) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 7231817313704694988822) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 10805715085) (lf 123159932829786) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 9150611997831264501844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 8191237162221244547104) (lf 66526426882121) (lf 66526426882121)) (lf 3350935)) (node (node (lf 1279039888305635348) (lf 963875879145439272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6644359235) (lf 6125057697579801018376) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 7969885253729721565240) (lf 53332690018337) (lf 53332690018337)) (lf 3359091)) (node (node (lf 55528357437477) (lf 7896107283534492270646) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646789) (lf 7969687071156861091852) (lf 1646789) (lf 1646789)) (lf 129207784521898) (lf 864785695783780396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053952273296474184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 9150639002936354357302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 882782497342357516) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147479)) (node (node (lf 1400971) (lf 105565599039546) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 8043735289215570313288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522401300) (lf 828744802190688278) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326231)) (node (node (lf 1243008891726479364) (lf 7084369465202851627036) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1414162721943142426) (lf 9150612004428334268512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 7969876235535350530084) (lf 1794139) (lf 1794139)) (lf 3440973)) (node (node (lf 4228112407) (lf 1117010363385823272) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 972852292208689160) (lf 125908377182403) (lf 125908377182403)) (lf 15369789603) (lf 10469212167))) (node (node (node (lf 1089541) (lf 1117012563684425818) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9150539925943575281722) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7305604288900155785236) (lf 1695823) (lf 1695823)) (lf 1693419988264353848)) (node (node (lf 385041) (lf 136352327729216) (lf 385041) (lf 385041)) (node (lf 12349489316) (lf 8486511190180933402696) (lf 12349489316) (lf 12349489316)) (node (lf 103367511432038939215151126) (lf 6789167515727921758234) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 100615985488019) (lf 8412724189696705167388) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575611) (lf 7969624018563054534664) (lf 12953575611) (lf 12953575611)) (node (lf 1794253) (lf 7453313359374526644262) (lf 1794253) (lf 1794253)) (lf 3440987)) (node (node (lf 53330676293661) (lf 7527172396562072010796) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821732469624815622) (lf 8191327221019652587528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1892455) (lf 15033524320))) (node (node (node (lf 13221601413) (lf 112160655638556) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8633977051981774651456) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 7969822183543728963604) (lf 1695945) (lf 1695945)) (lf 3227907)) (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 9150639015030982262860) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 7969741125347505913888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359031)) (node (node (lf 120409073901723) (lf 1053936877918584872) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 7305586267904576503816) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 891813885987192880) (lf 15101321435) (lf 15101321435)) (lf 3359079)) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061188648968) (lf 666609718046916620) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1876169) (lf 1053928084040663068))) (node (node (node (lf 9740061023700435124228) (lf 16643981352) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 8412724209487914467392) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 6272631657866327261206) (lf 14430150867) (lf 14430150867)) (lf 3293453)) (node (node (lf 1319057) (lf 125359358771296) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 9150566962934502342742) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 747687701318516772) (lf 66526963769417) (lf 66526963769417)) (lf 3227973)) (node (node (lf 88521223397517) (lf 1053947873035026472) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 7231862342004387381256) (lf 15235326147) (lf 15235326147)) (node (lf 1843423) (lf 972878681964478520) (lf 1843423) (lf 1843423)) (lf 3506547)) (node (node (lf 15369281699) (lf 8633977046484216512566) (lf 15369281699) (lf 15369281699)) (node (lf 1777865) (lf 6789122472035066576908) (lf 1777865) (lf 1777865)) (lf 1648378493627121710) (lf 1008906381418037302)))) (node (node (node (node (lf 1335429) (lf 1053954472319729740) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7527172404258653405242) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 7305739392490930634764) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575)) (node (node (lf 80999653353768227677749252) (lf 123157785346106) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 8634031099575349706824) (lf 1499315) (lf 1499315)) (node (lf 14295916693) (lf 6051252716781923729434) (lf 14295916693) (lf 14295916693)) (lf 3277083)) (node (node (lf 10537312403) (lf 7379562406379015110684) (lf 10537312403) (lf 10537312403)) (node (lf 104466155454634) (lf 9150621013826612281444) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224275482) (lf 765703199339659302) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391829)) (node (node (lf 10805829783) (lf 1053965465221333032) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 7969822176946659196936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15772442819) (lf 1138728))) (node (node (node (lf 4630585349) (lf 1117015861950873696) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 8412724206189379584058) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 6272613642368306118676) (lf 6375989319) (lf 6375989319)) (lf 16577716415)) (node (node (lf 81605370723245044590002182) (lf 119860189937736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374612) (lf 8634103157169387765832) (lf 12349374612) (lf 12349374612)) (node (lf 122610110881991) (lf 7453313352777456877594) (lf 122610110881991) (lf 122610110881991)) (lf 3408169)) (node (node (lf 963870385950048390) (lf 9150611967044938924060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575583) (lf 6051198663690790535176) (lf 12953575583) (lf 12953575583)) (node (lf 1843357) (lf 7305793449980110340134) (lf 1843357) (lf 1843357)) (lf 3162463)) (node (node (lf 106113677910173) (lf 8633977040986658373676) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007486173379) (lf 5903624713299868942348) (lf 127007486173379) (lf 127007486173379)) (lf 15504007367) (lf 16644104312))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 9150503900445091135552) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758963857) (lf 882786898207604756) (lf 13758963857) (lf 13758963857)) (lf 3547567)) (node (node (lf 1187857) (lf 128657088397396) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 8412697198885266473044) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 891800691847594016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391803)) (node (node (lf 8043618172539944263818) (lf 1116992771199516712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953567392) (lf 6789095448238279049224) (lf 12953567392) (lf 12953567392)) (node (lf 14967070935) (lf 972885277557686320) (lf 14967070935) (lf 14967070935)) (lf 3441003)) (node (node (lf 15235063971) (lf 7379535399074901999670) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 6051225687487578062860) (lf 110514274869385) (lf 110514274869385)) (lf 61030076801099) (lf 102263909990440))) (node (node (node (lf 79174032212100) (lf 123156845821996) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 9150611986836148224064) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 7305658333195195957270) (lf 14698602707) (lf 14698602707)) (lf 3260687)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023593) (lf 8486529212276024311894) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441764553) (lf 7969741127546529169444) (lf 119311441764553) (lf 119311441764553)) (lf 3211591)) (node (node (lf 10805813397) (lf 981894675969933352) (lf 10805813397) (lf 10805813397)) (node (lf 14161633475) (lf 747672308155727880) (lf 14161633475) (lf 14161633475)) (node (lf 15101321377) (lf 8191327255104513048646) (lf 15101321377) (lf 15101321377)) (lf 3408249)) (node (node (lf 15369281669) (lf 7896161326730020814902) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 6272631652368769122316) (lf 1663051) (lf 1663051)) (lf 811091) (lf 1035930175722176523))))))
set_option maxRecDepth 524288 in
private def p27397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195400b46518ca2005a726c0e700c6393274ac30d032609fc1964e9380c6062407482290076059c7264e1b81fe019470d4e63888e398a280c6250a01375e04b8dd69bb3025c6ec4d9180e23642209c099082502ce04980b2815f024c057421780de085a20ac0990829106604c8418843f01bc10f421b80de086a10cc06f04310876037821c84ab025c12a424d812e0932127c097049d094604b82509b1b025c6c64253812e094a1e2c071078904ee036813a828301b40a0414380da050a043c06b010d02b604980ac8157024c05540b1812602c209fc06d027d04f6036813c810701ac0414d89812a36220aec09502b9056e04a815a82c302540b043c780e20f1a1e4c07107910f0e03883c29b5f0de46d74e2f81ea38ba6cfc0511b3d360e0378d829c9b393403b4e91833e384e0368e129d1f167c01a46678cce1dec36982989c6b03a471a4e8d8a7a071a745c06d033e04ea744c27901d60d5c14a4da58afe3692743c165022d3a162bf81c89d0715f40e443cb80e20f2a73fc2291cfd3a0631d85128ddb1d143764e7f81d21aea38ac6ef0e291a663c386989cfb022c072825f0086027a73dc0fb025939e60ec82008cff01ac0278082817f19fc05f4e15809601ac70a4e5d88920372348c3eb01051a2e3b3868a8cfb018c05f80630cfa1dec3488e5d025939de1ab81b89ceb15f426e4e738dfa198a731c06f07c6398a738c36b1cbd389671280be9cdf1bfc386c7890e19105e04c84168cf3018c05f86790f0e198c03d80050f15389e05f8e27025d106e04c841a9cdb0b2435d4e6b8b721a02734c03901451a0605f86811ccf1d143b485f89ccb02fc33e8e3d00f5398e2e383c88d071a0c05f4e6180c604ba72fc5e10811397616082169cb719e405f4e0184ae0a5a3c5ce0104151dc63c587710c05396671e86d29caf039c11482770d75395632781ba9c230d5c14c46bb80c638c43a286bb041200440028e109c63018c33586951c613896712820c8dd71d9c3754e539c521a72364c7450d911bde3bd86f69ca3040470147078dde1c1a33dc67b017d393e34381169c9b38fc0dc4e1d83b238726f9c10100da37ca725c06301c2027c03c8e499c7a19ca723c4750a96147a11dc08f04751b7e3c586de9c8b018c073818b037204b471486ac8cef1b243a286768cbb197439247358f161cd2721c681017d1c7e3c5871e9bef0d8c0778df68d0f1a1c3c486649c0701b40d58e028d831e1c3604e4180d603d41fd80868d6f1dec35b4e3f8d5a38f63bd86669c6b019c1148e349c77019405f8e2702691b763c686dc9c7303dc2c381cc9c6b00ec03b46718f1219c26fdcdfb052d381e3018e070e951b0e3c486c29c4b389435b46b380ce38d232dc18902d202fc05086790f0e19ba329c0e504be0a5a003c6b30d76194c32d86630e0a001a71bc67d017d001e003807a8e031dec3804e3583ae082a719c36b09660eea32cc06501d208cc05f86790cfa194c32c86630d2238c603b8003025938be0278d9c80ff013403f4e2d813238ae22280dc9c47388c05f4e298ef61a42713c6911c4b1dec33e4e238cfe36dc09646d58cb61b52003c007076937de049817d1bed1a363c3868c9c43019401e80e71c3f01dc6fcc0bf1bf2198a70ec28d00de0b5410b469f8ece1a7a70dc191025938663c386b28d371e2434d46fd8f0e1bf270bc6a90375057e04a815e9c2b03b403f4e13820204ea349c6930ece1ae2708c12d00ee383e34687870cc538360dc81171c171aac704c7890d0d381e3c6876e9bff025c6ff4dad813236b2702c65b0d751d763c5875c9c070b5c09d4e018d7602fc32d86809bff0a2c12843f587ea02120b1c0950212058a6fec2951bf702fc3678df98f0e19e26fbc053015537d6037828d03b2085a6f9c1ab0275021603580849be301bc14681d9043136560288d948db702540b1465f8cbe1b6a280c5010c791e160f181e50c21197632e878482df051c0b744b58c360ec425a4def853e0ae26f6c1dd00691b5e3c686d69bd711cc24947738ee6180a390c7810e411cce31086428cc31984399851c9bd31cec3a486e29bcf124428e8de58e3a378e3c687329bc3147c30187370f021dca6efc4b50e531c743c687289bbb18446edc02f0062168a6ecc28b0499375e144824e9bab139c6e9c4710921374600e80310741373e612825f1abd373619083231b97025c0ed828b049d372619b83209b8f134426481129b8b14f40e481c703420d7226fc37909bd370e04c844b06f2106a6e0c5bf0c2136fe22781ad09a215a2373c7870dcd36f606480d9038d36ee03883c50c5e0f0a040c06b01e602026dcc7031b6f1d9c3494db5878a170e2df85c30c2136ce15082b69b63033c06a803483bb07740ef86109b5f01c422583c29b5b113420d4dab8c7614526d4c06b01ee0fe40404da78c0a182c26d4da58892368e0d185689b4303cc6ce4d9f81e601ac1fa80808e7f1e1c39f41cf820204a20e4c1cf018a07226cec06b07f6020a6cdc6210c79137e04c844b0825136626f860709b115e60d18579038d364e04c83731b2536662238d9780e20f641b883c49b2b01ac07a83f10101364e21284450825364622383e50785363e0ff81f7006936360f0824c8e9b1e2c3a64d8b8802148a6c4c11102b9361e23d847d0069361614e83290621360e0f08289043d) (q (ReplayFast.packedGroup 6 0x20263258808901f203c32788409f3f189431e4bfd82d62ff27cecc57198205ac6104f9b8512078410c4f999c1e04b24c8c057015d26164c88985071625f27cbc44f1b69079e0f381e90c213e5604782751c853e4e0ec82189f2310e41b583bb1cde1022328c06703a619427c7c43d06d616e41dd4f8d8b720ee27c5c09108761d227c4c0e501d62caa7c3c1a7063a056a7c2c5dd049d3e0e0d180dc9f03076c1264f7f80623da46c381289efb01b47be45ab8b1a16aa398c4fd0e6219b27bec07109b13dee25f86409ef314642014f778bc21012756c0491d5917de2f085f69eeb025c14580dc9ee717ac6e1468787aa123c34380789ee303ec07f8bbc8d0f1a1c08c4f6f821e1b6a713c0651c4d3db612d81d704753dae02e80349ed3166c31886109ecf09d40ea825904793d960d2810902853d8e25f8f61889e0f227a9c44b1ea53d7e0d3831d05160d3a7aec31d1bb13d6e31383030c793d662c585a89eaf11c427284929eab040c0ad4f5386f20f121d4c74f0ebd0e7e1cf802107513d4607880ae9e9f18342da45ff8e3e1d342d385ff09213d2e0fd82bc97db0a8415e4847873220ee23b84a890670a7c15d480b848e0c8a39ec7210dc11b962c985e8862b165c2ca803481130c54044857710750c56405873d0dca19043238621062a211a405c089101620ea18ac64d062920a609282bc9017023404885330a7620cc7a28828862b0c5440547ff848e17aa18ac08d011e0c9c18a83370ffd1e5638c873881133d2c3ca8089011a0244045808f0c9e202c32086430a920c9c0d78337067a1ffc18a86e30e76148441985610a4e149406e80f117d93d360ed824e9e971884325884682e306dc0b84f49889211ac06e4f478b1a17927a2c4730a451c1603387050e0238147a1ce37001a082a7a0c091087a1d2279fc09301de037279ec37107b60f0a79dc05701593ce61da8e7300f53cde0d180f71cb936e603284b30ef236e409a4f358d1a19ba799c16d013d3cc613c835706593cbe2cc85e89ac709e41ab8e430dda0cb26aecf2f1ac60f546ae4f2f87a20f4c6af4f2d809602b2795c1a50212056a794c52d1b113c9e31586429e4b043c150815a9e47069409d4f21832e0b240964f1f8b6614d41d34f1d820606740ba815a9d9b0dc42688ecc9e370fe40434f198b7217ea747c5a11d1d3c5e2d186109e2b18b43204f1386fa0dec3084f11886a06040564f0f888e0f12786c3fb010d3c2e3b187370a393c2615083229e0f0a7c15b4f05889e0f2a781c02902753c062bf81cc9dff18ac2ac86449dfb01e477dce4901413be60d6813a9def00746ce4e178d1a385a77ac01b1b393bce1408e369de3036c2364eef8a2e0532776c1af069d3bae07e81169dd30c340c981489dcf04a408282b69dcb0d9c1d94ee3895604f2770c6b31dbf1af476ec6ef0be93b6e09e803107853b660dd80a10ce21aaa76bc37507493b5622784d107913b4e2c985ee9da31a243394ecf80a63afa766c44f07853b2e34c814a9ce338f43448e291ce201e2764c03900ed19de075816d008219da763c64f037119de12d86769d8b18ec1844ec3888e0f0a72ace5503713b06223846c9d7f03c40c18ebd886a02b275dc03307453ae62d882009d6f07741004eb5825e1a343424eb3896604d2758c7491c2d3abe37286029d5b123c08c4e53825e394c0a54eab89820502734c1a106b639a2727ce350076393a754cea302753a9e31586409d4b0dc41ee83a49d47042c15c4ea18b660e9274fc0f51b393a7607f81890ce619bc33a8e290d321abc096814903720b0474dc30b06a20d3a74cc65f0c053a5e0788433015d39ee1b883a48cef027c33b823c9ce30464273812e9cd30714730c53f0399397e04f86731cb738f403b437781ee071a1bac37706ea184272bc0771c1e386a725c62b0ab21902719c04d1b3938961f5867e9c4303dc23642f38cce01da175c2eb0c120bca33ec06f0cf9384622185f88f17019c3c54dc580ce389232dc0e30cb536d60388db4800f01a4003478d831638823c4c2791c211e1e0488e5e8f030244738477b8886154a3bcc43b1c651dde0458e4a8ee715146e2476d831639ea348c0710d211dae0c58e608ed3062c72b4767811639a203dc06300f501de031807680f3018c03c407d80c601f20a4c08d0291082603382088147022c051423d811e08f20a5c08d02950536046814c876f01a41db43b580d20ed204fc08b013d10160488404876701a41d943bb80d20eea1dcc0690771083e033820e8417019c105420d80ce083209ac065026904be032812e82630194098413380ca04ca096c0650259100e0488402880f024420340a18116028211fc08f047d1026048840880ff01b403f47638f021dca3a7c7810e9d005e3bd80168d131dec34447498f0e396a328c7870ca11c2e3c387628de31e1c38546e58de21b92366c6f10d991a9e37886a68e771d2439d47258e921c9238dc7490e351a963a486a48ec31db43b047598eda1d6238cc76d0e311c263b687088ea31db43a846578f1a195a3adc78d0eb51d5e3c687568ddf1bbc3b547478dde1d1a398c6ef0e611bee37786fa8e8b1d143b447438ece1d0a397c7670e5d1abe3b386ae8cab1e2432a46f58f121bd2358c7890d61180e3bc86028eeb1ddc301476f8eea180a32bc76f0c05005e32b80168cab) (ReplayFast.packedGroup 6 0x313e038806b173608a46ab4c41970608cc69442eb80de01b419d82ea987f367400f8216986706347984c3184ee1c12614c2770f15001e003820a983b0694262813c982b0d9c1e783b2981b0a1410547c580961f121fac05107e9302e0108027005a00cc6c384a8980336c41e24bff8b8e3e4a5fac42d17b30dcc2094b7d8c5a190a5aec27b01ca38da296c52d0db521263c28216908710142fa87450e2520f628c814c90730d6c18f43818702184241ac52f09bd20be13e820e905b064407f81671ca51f160768082852702442f081d705263b7c1054293852608f476e86ca85270a4c3e285f4904f1d8439c481f853a051c6f0481d8c52190240cc4770ff718cc30847f7809a02123f6c38d0fc716342d347d78c5a0cec32247d383423dd238dc58b0b4e108438d87528f9f0a9409082bc8f6735ac5d183d11ae11e9e5c08d3307a234d23d2cd211a6e178469e47a18126025c0fd826e8a131f54283c7a70f4a141c3d0853f0f36177c3f1853f1e061ecc0a38d9b0052006c28481290b061f5a3d9c5330f651e86283853f0f4a1e842ef87f10fb214f478180cd0132024c04b802b012a208404e87cf0472212c2998837028e207410f85990be11f3e0498097012a2f8c0a38533106d141e3d080990126025c28387f10f9e14d441b854110423eac42582390802303c04e85430fb11f3e3d085070f9e1e942ef845d0fa51f8631486428fa71fc40668099012e00ac2f6884b0472085c060801b012e1fb404187d30b9e21241028d211a3e08cc5be47d38fda206441687f1005a006c04b802b10860e943e947cf9e06177c3d087a50a0e1f843f185d70fda208441687f1005a006c0158843074e08041c781ef0ff5141e2ef80cf01821fdc3e785071037151423647fb9a2a31e41628cfa8f9f177c3fb85430f9d1fde2ef80cb0182071c1b147d7812a024c40e8fb51f460b143eb8c288feb18843f9c5490c81141e2838f9e8fcf15a432047e3819a00ac10b47e1819e1f76060846c8fa708041c681ef1a091f3e310863d0bb214323e5c5091b351f1e2828f9e8f431e843258bf50f961f1c3fb87cf0a661fd23e7c1470126025c04a8fab0ff608e45f1809d0a7a1fca3e5cf030bbe1e8432587cb17ea1f3c29d87d28f9f14d45fa85411f561f743e7883504721f8a3eec097012a206c3f0881f047232da3e7c0cd012600ac04a809d042e20723e5c5df0f42192c5fa8099012e1f9c299853d0fba08e441387cf0f9610047d08d4e904f08e404b80950fc6206c65b87e185fa1f823f1c0990126025c04e8c0f181a100417e87e28fbb1e843258bf50fce14f429987dc903b2f9c5ec82c517c11f763ee8fab10691f762ef8fab103e1f7417e87ea8fcf177c3e9881d0a6e20bc0a387e71f5620f23f3c097012a08e43f38cb6903b177c3f387d3103a02744138099012600b400d8097012a30345f3823916ba3b4c41c83a7071e30725fac53f0f6d2f961c788458eea20c639284908ff31c943ba47e9988230cc0b48bc88fbb0264049802d003602545f38cbf083e32f423383a08bbf177c3d087d58126025c13645df8bbe1e9a3e2c7451c851ef661d81691781177e18387c11e06024c04b80951a061ef42ef87d50f8a1f745fa8d250a6a15043f187e1028e02745f147dd8f8a006c1ad8da10fba051c42287e28fab026404b8ed3019a00ac10b80cb0182024c3ea82b50fd230c41ad81c70fba14cc29e8b5d10361fe404e8c0b165e08a460247f98132025c3e38c850f9d1f563fc80cd0056085c060801b012e33d468082290faa2dc23fcc0cd0056085c04b87e90ff22df41178d1e8ff3025c61f47e981823bd23eac5d70105177e3de8f03060e1f0468180cd0056085c12b80c10036025c04a82010bbe1fa43ea87f917ca36744228831028e3ee22efc2570056006c10085df0f3d2f9604b8095195a2ffc1ad8c768bbf025c04c85ed019a00ac10b80c1003602540f78cad1a0e33d46858b5d0bbe16a43aa86cd04c208a46ce8b70908b032c06085350a6634940e38bf48faf05b463547bd84720c1c3e08d03019a00ac10b82570132006c04b87bd18022f946578201056a3b4c3fd87eb0fae3ed410285cf1089300668182391f562d7641a85331f4d1ef611c825701960304049835b0f7a0c3460a8c01056a354441a8533038d1ef612b8be5195e0ad46a887bc8fbb03340158217012e02546368cb1196a32e45ae82c90fb930fe112822117111f7611487dc9817024c04b8c0b02d6313a60ac25d04b2305240dc7cb028e206a618cbf50f352f96049809504ba09645f24c019802096c6874bf5812e30c45fa816902d630fa5facc310126025c5e2816717e92ffe049809717fe05a46644835906a1f5a681c53f1a05354604c801b012e00ac76985ef0402183415e4d038c961eda63bcd0318ee0b2467a4d258052006c0944c85847210046a88c85059234927ddc58d047210042f24caf8126025c04a8bdf195a096c6574fb996ba08946584fb788ea362a781c0cb1e053ed60498095194230bc0b68be09f671d442d34ca383de3d62618c093012e02545f18ca302da30c27d8c58d0b5120d60a38834997708e465d4faf813202547d6c47f0abe14c27d5c0991f53025c2f64fa78c9620f27d2c6df0db13e8e0498095194a2f9c0b68c328fcf0bf43f34fa185fa1f12420c64b0fa5))) (q (q (ReplayFast.packedGroup 6 0x1bc5c28b9504ee0b2409a86950dda0cc2415c06b00e2208c5d8853f01a2030c2c381c6904701ac03883cd01a2030c01380191046122c278848f174e0e844158e8d00d601c403684e301a2008c60f87b10f6a2d8426c855502b920ae1e688230916009c00c807100d6123c6838ba6904701ac038882310562cd4061801917663af260fc06b00e22dac0b387989767150c3d7482b80d601c40368b5701f620ac5b081911d6a2eca415c04100d601c40368b5701f601bc5c280d10046057436d816502321a14344868d0ce63c840978ba5016a0c7404f8b8d04b62e52411c4e300e201b429a882309b2155463b8825904a13dc4154bb3808205ac08c4bab8d121a725a7c027003214ec5a74b4582da3b625a1c04101c62e8a421c8430b0201ac038806d16ae2ec425785771765210e0358071173612ac0358071079a34047408bb08f272d146158793079a035406187e588da18ec76847938f262eac3f2807100de01b4035806100322d0c5cd8b8116a62e6421f819909660d9c3d98b910b720eec38388431d7e2cca421c08b04ee03943414793968a0f34038806f10861e4c69a8c4d0c7636123c9cb450b02210c5a283cd0f26307c0388c311ada3112618c0d5018611b40688cbe983f210c1e68071199233923c9c0d501860f342368c31007e210c5a287e500e201840d880e7031e314462780771ae2307c3318443050a1e4c3a44c51831e039c06a80c308da01c40308d6d1af6319c62a8443045201dc3318f8b0e9231840458c509b0b008c00c84a30252359e29f851498b3097c0514c3180e22eac4218d67168a31641e68d6d18572d141e684611b09196e13b865a908736841e887e5087e2eac5a283cd00e201bc03580611856066425988431a661ecc6aa85b901d208a46188b4090870f345a283d11b4211844218d6d8c7635b2647c54d0e8e1a5a615c06d191e30ac31d84611ad936865a283cd1b0b03540618d7f8b0211b26bdc06f00e2313413b8c5498c708e46c24bab879a009c00c8b45094210c41d04b4787a60f3c5cc4b45879a009c0118019175614f429f853b07422d140948c628cbb19742484b4580460064094807100d62d145a383d518b12d161e983cf16892eae3f285491efa0f3406a80c308da10c45d58d0118c701c40358b4b18c60f4462e4bab879a03540618da108d92d06074822904ee1d247138663000601da59fc3cd1a011f961e687e516722cf45a08b3f07a20f4c5d585771af931a60eb878a98cb09f43594b3f96822ce43f28b3d0aee0f340388d7f07aa2cfc6bd4bab804e00642538b4f8a7a0e825a0cb390fca2cf42bb8b408da31ac43684b4d8d6e082a5a4c22118512d061e6807100d62edc5d983cf17562cfe01380190862129c1d04b3d8b022ce259dc64d0f512ce675087b48fcb01c459c8c650aee3a8459c806b00e22d1c0378c4d0fca315259ccb3907a20f3459d88428fcb08a43f24b3b96720f4c2bb858118d12ce60358b4d16722cf463b850516960f3c5a08b3b16892cf659c806b169a3a840358b4f079e2d145a087b5167701ac1e68061004e00642aa853b0afe364c65883a1167a2d2459f841d0866343c0488439164a394c59d4b4f80d62d2c2ba806b1dbe2d2a59cc06b169a0f3459c8c771a02144c5a54b3980d601b459c8f030af62d2a5a0c06b00de2d041428b4e9e6318dc32b877c9e0712c43d84ef58e061c046db8e37001604ba76fc3cd01aa030c76ec46d1da3150428a4ea18ad6353a692cc771a49394e021865a9b4315046d04de18c16181426e4da1804600646364d6d8946145267dc2831cd933d667a8225045e34ba67accff18bf08a46894c5b886211b2629c62f19f531462148bce9897034406181cc90870354061846d00de10c46258c5f18a603a41148843084e316a421c06f189616e4142844100da30ac06a80c308da107406980d100c2008c012809106d6210c2ee85e118a2093c12b8dfb19ea06442a2815d186932465df818b1775307e20e807100de01b403083d1007e34d46488ce51aae0a14073818b00ee198c332866b1e8219c436a8d6d053210a40db80a1183d32c601380191d4132a66578cb0986330c400783ba989f01c40378c4f1a692e8e0b68ba297d72fac654816b17f52fae0b6816717d535ae29b8d0e9aa310342f44d4f98ee34ae32587be9a4b13dc3df4d1f86b6073224dc49b0a1534561b584029a1f0344011854502b932de037806b170e01845dc8cb7050a1a025adc62b19f52cae5948b3d164a05a459d4b2996522cac0b58b5a965305b40b38b289747028476881188e530a145d144b588e21ca425a4d0d802a001479c4d0b8b16169a683c545074134161838d9a98d7189c1818c6a99fb33f41178d2a9a0708841128b96996f01c40358bb90b722ec263bccb7060e31da680c7b50f5613ac3d84cfb80e201b423b84dc997b1e7465e87a28d27083c349813499eb0354061853708d9332606180d50ee611b265bccb70f6932fe2a281c6997b08143dd4cb9866e0d7a65bc64f0f511ca6394849098ef176406a80c318ee15042364cb58f761eac1d887b0996301bc0358b811a4e08bc67c4caf845208946864cad84521e72642c1fb18f33d3c15b4c778c420354061846d0e6631dc3b9836298ef034c0688023003231ac1a782a1057231b62a2812898d701bc036829f05e1) (ReplayFast.packedGroup 6 0x14dc6878431084e31f45ee8c6f1936022c21c865b1911080e1e680d5018611b208dc581079a0354061846d0f260094036806b02362c9c0b685810a8a0e1a08dc58116ad034e0b68202804b046c1e68135023600941e680d501861f943c983d70f1e02ac1e880d3023603ec1e6806f00c215ac2bd87990316039c1038d45075a099c2aa42078ad61e4c1eb80ab07a2046c27180fb087e12cc59d87b10a761a5c28287af0e8e1efc2a6820710491e66037806119de334c0cc843f09662d0466e470982ee02b21ebc11b004a1e4c1e683d71b560344061806b004600642a185410a6a071c3cc815d015a2ca21ebc11b004a0f5c31d87be87af046c1e6863507ae14ec28843d78236138c41287830e1214ec3d783d7071214f43d648258c6e18643268eff0f460cec3d447cd8ab22072069c11b004a18ec06987ba8f8711cc24847bb9a561ed23d9c04116891db60e98b488e5307b42d6470b8a2e15a2359c52f02b919760c580eb1c4d19561608f5e8aab062c07d85551c521ab40dd816d182d099e2b5818b01ce030c00c86b30aaa38a435681bb02ca099a2aacb3b1ac10eb60c580e701f638d411482770cc638f43468e190ed60ec41d68f42840f11cc32e411b81562ce43c980fb040e15542bb811a8ca305b40b38bee82370f3405583d307a235f459a86b301561e4c01d83d3079a01bc6a48c271b023594045836b1c6a198c33286511c12046c68d45558a9212cc7be87b0875f2cfc1e68027003219545ad83a0840f1e4c10380ab096215541d746558a8231dc41284f109ea20fa2aac07100da1ec426c857f0e150ebe25883cd00e201b43d884d90e1614ec2aa83af004e006435986551a1e0e82385cd250f69195608a806b165206143cc43af8f620f3c08a806f00d620ec5c187af09ea1efc2e887bb0b722eb2103c79301f602ac1e6806b040e2db40c58655075e0eb421c87bb0f6204bc5da8c530d1e2cd43d7867117520e2402487ad105610a459b465580d6081c3c78b6d031601ac5cb80eb196d081e05583cd186201ac2bf8f7d0caa2eda069c3cd169d009610387cd004a1a543a280ab00d601bc5c080710e521ecc22085b90bf10096035820701561f345a38b9f079a035406180d30b0e11b40358207086a2ccc213802481a701ac10380ab0f9a2d1c5cf879300da2d4c07d83cd16d2062c09784ab0e1631dc2894025815601ac1038b9d0872024420e87930f9a2e64024836700da2d4c07d806f1702018401287291ad62e445af80e5032219ea012c06f00d62e040698061004a1c343388b61080a2e2c2ee824f04ae028c0728b908e1701ac036820716a602ac78187b1173e12cc2bd8ba08d6703540618433169e11b2103c20700ea1e72103c793040e02ac1e8806f0d6634cc71a8d548d671e4c01d820700ee0f340138019195216cc21883a2840f1acc10386650ce2198c3858793007602ac1e983cd01aa034c061806f00da00943e1876d18f632545ed858708da10742128c970146324c64384410b7209ec2fa85e104ae17741278c828edb0f3405583d301aa030c3b6858718b51db605583cd199215fc7be8d750cab12cc3d842078cc61a343328793007602ac1e983cd00de01b4030878f167a33a464a8d39166a1db40c580fb1ae610e41b582070ca92cee0cc84b3025d081e10387488d6702ac1e8806f1a6619ac36a86630e163864069807100d600943d98d55088216e413d8229052e1acc2fa82571f0a353259ac0270032208e2128d930fa314d41d047cd879a03540618027003210c4236853b0741046e658848b02351f0e06180191e21080e12f809e8157080c055479196761efa09ac0d501a2030c2c3813484070f3406a80d10186161409accbf08d902ae038820319be1e4c038806d040631d407d806f19aa04d406880231c6a09dc33186c10d1a3c84675879102ca02ac5fd8beb1f0e056c66c830b1ed902ae3c98135040601c43c8816500de335471a866b0daa09dc11480e90186006470080aa8f2301c40368c7501f601bc7278cd4870f353c3e842038406062c0368071031e32740c48c710aee0f3406a80c31ad611b2101c1350f26039c01d83cd01aa034406180710046208c236841d166a2d5c2a085450a6e10c40ae8beb0f221f345b58387040619cc4158c1904521f0a101c0e7007601c403680611c7a01dc71a8c8b1c5203ec3b68203002d2dae06980d100e201b46118c99198620ac07d8e9d0ce635e47148f2096af035406183cd086a11b259ac0d501860f34236813500e21e4c0378b35086a302259ac06d00e201bc63f80fb01aa030c236841d01ce00ec0b6882b174619cc2458e291ce21dac6a384ab18ee142a421c2251a21208e29f879901a2059401180710f26208c5f5853302b9208e0b280c30032099e29e80ac826b01c403587931086208c5d8858100d601c40368b570f262e6c421813516d6062c07d812f0d2a1b5434783cd00d601c45b580d5018611b42a282670082012459a8433174d099e20e867100d601c40368b5701f601bc5c2806110562cd42198ba70852099c5d78b8d06d22d82133c0c3003202ac12b806f00e201ac5c2826716f22e54110827701d60a5a415c16d1055099e061801904ce02aa5b0c08f03ae1952415c0e3014104d6038806b00da2d5c07d882b18960d44035807100da2d5c1ad8ba5032e)) (q (ReplayFast.packedGroup 6 0xea40aa8dcd19fa29a61848db287530ea438dc3370e650ea61d4871b14c72ecc47b471b87522ecc32788b08a430e3c53143a98a8614e42a2871b11f60a842ec88ef11b2233446084010fda0ea4290874a94c70e3454547958f2a108238dc5430e35296e330874a915b187c768471b8a721c6c2a2864f116a193c2ec8c97115a11cc3278f031932292238dc64f0a8a296c5348bdb14c610042ec85d10e352f6e327851717b53c8e05f87430a993c865398a6714b93c7e0f682b68bc716342f14c9b8d9a1d5264bc4f1114d16ee10285ba983f11342b4445188a2307a606c3470e65125624a8c0d0fc52f6e29c88ac8a43326c2904a6788020e3c3e18bdb0e4605143b08c9706451c6e525871b14cd3c461ba83a29e0713c441849db8b16276a290cde30a4116b61c787c3181a16b275fc11509c6124a5d9c2a11766351419b8155029e3afa5d9c5d5054215142a18bb302f6361418482b89dbf319c3268a5c9da311c44224ebf9d6a2ce40ed817b0579382e70588ba9c6b38d44604af588de11c46278af49d7b03642364eb5866e2ce474e824e9767175c5d94ea18902363a74ec0db1d1b3c9c744c5690c8d3a062408c4e9cff113420b4e5f89021842729c445082d393e70486fe9c6b139c4724e0b89d62352700cde31b4137960ff82bc8a4310043fa85209a8b0cdc6a24dd7889a10525d9c32306420a2c5d94db988e6147a6d5c40117b536862398d8a97672ecc1278d8d803e00cc1d04d85868a2df26c0c3950b6935f627984f5118135d66ba8a649af72c2c2398aea9af312545754d7589ee292a6b8c8fd118e13c44704b9b804a1eaa56ccad9173635ac4704ad995b235d46b84ad995b22bac2778a989aeb13a427a8aa49ae32aec2738afc9adb105c2268c889ad713b427b88bc9acb11dc6274cd399fa05446694d61918213bc4724cd399fa334c0a7813c9a9f03242b44d4993a2391c4e64d45864218246954c279b86105c61384e098c331846874d2b866e190a692c6170c322812669c2a7068a18b466982f49a37036c2b44d118232382c0dd4d0f866e1912686c3730829341e0e0835e9a0305146c54cfd854e0d141904cef854e0d1418f43ad8c520eb2675c97919bf193c4d04cdd961633663278a7499ab16743084cd3840e0c7a664c32306420a2c1274cc380b60e8a65fc64f127532de31786108d7f0a9c1a0831e846b1afc11a4cb195ca271c651898e97672ecc1274caf88ea2712656c64f15d532ae153832490630e343f688310ea5322e2398af788e22bda53bcb170c9e29fa38cc64b0c9a29da211c7190ec216ac64584229953085c2e64bb38b2e2eca64ec05d0749326e0a28237064517fe1c785fe99330e3c643cc870e46124264bc2371e8d125e24b8752992b0e3c3f14c93871e169a646c63105e1322e12e8f46991318843204c878ea21f8a641c05501650e061bf8380990317442ec8abc98ff13a42798af884c702741314c758b6a175c1d04c7380aa02b2638cc6f0c9619344904c2381e202b224bc725092d2e96611864b174931be49d864f1245319e52f864f15a131863048dc898b3111420a4c55871e374a629c2a71ed131461bc844b08292bee2748afa989f18ac3084c4d836e23da625c62f0b9930c66f4831698572e8c5d34c2781b204ea611ca830c9e2c7260fc45f01b93076240803498330d1460bc62d0c9130363928752981318a42e64bfd8c16181426b4bfb85de2fbe0d2810902b92f762418610875316341d487ec97b711cc7a28de509210ea61d485e4976f1d8c3af85e49767076c2da4baf871a37520fec39b03fa16d25d6c19d01b92e9e575864d14c92e963268a7a9747193c3258a6a974307841448254973b18843224b9b89e213cc2728aa8971b13c427288bc971713b446a41cb833a072a5b5c4c31ef52d8602e8f1e81a703ac06947b381c61eca5aec08b16b91c6e1c5871a96bf039c0dd4b5b833236e233bc2750ced2d5e13b8e7e8087010c62c4b55845632ba41ec19510792d4e2208f8c96a30104799478981d61e223c3c43d0f0d1e0621c87808ef7066c3bd477980d21de23bbc0390eed20be0f1882e969f06a4359482b808220aa5a4c19f02792d1e0848c1c968b03a47c44b3f82123c8a59ec0ef1e211d9e070876696730a8418f452d835214b259ac1a91e512cce1448d8c965316e40034b27889e12fc79e497b863a0d7a421c1d9042d20fe19d8b7c8d7f1d3435f482f85a2086a412c1d904351f9630782f08f63383c03c47af85420c823ccc0f101611e4e12c8e88800f3434003478f83ae20ba3a3c62b08fe157c26b45ab871e16aa328c65117fa32aa35ac63309a20bc2358c38f071a25ea101c039040514b6088852c8cb70fe43e2455581da3cb2282c04d039d0f5e0ed8200875f06a47aa43ad8c220dd41c3c59d0069099e1b88ec2840f07846eb420381c2397a0f9ccfd0452210a0e9c0f31e3504d6073807682373c541a740d58b3e102c2f440ab815629942748a7c815713942768a6a80db074c10481f30d621ad2030c5b918190096036806100de009405580d507a632046568c8c81ab01b403583cd16b20f3c5aa8b4f075d0186036806b004a02ac1e6858100c2035409a8b5081ab0f3406a80c308da0f341e8806d026a10c463940618b0200940558793023600ec1e8820316ae1074036806f00c2) (ReplayFast.packedGroup 6 0x310a617cc4502d230da5fbcc2f02d230f25f3cbf702ce2f9a824c2b506c540f601e903ca08f08a435c50458072027a821c0ff025d2f662268bd8a083079c6ec4e599cb20a5281fc5c10c2140f61178076a0770f64133503986d610e41da5037807201e24f7c6190c2e27ba686c4451a1940ce00e903286270a741895035835a0502819c03107453c6e07a8f1aa063078414482169fa304247e8502f88960de41e5502d853e0c0402c82b8a0571c141da9029801e00543c55027888617ea09fc101027d40960d58140a04718ac320855f20431134209501f8c1e182426d4d259a4a221280ec48309b9406e1808dee8d470c047834171853a05c419486a30dba0c4a80cc05d1a2537a66f4851e9c57067404a80f71c55405e0bc815c9ccb018c73250158f0a086a809c5c71b2d40467e68dd8a01f00ec07e816701ce052c7eb8078a01b10fc60a500b812e0a2406e500988720dac1d9500787b23b32802c0fd0312052a77ec3d5083e3bf20f4c251049a07a42f44b5f8ade063c5af500382122d3a343c03b0d0d3ace0cc8eb2a0030fe407a857b1e593ffe0788445085202b401084129ffb164c2f54ffb81d201ea7fcc6df06213fde23f855f09c13fd669a84b31a753fce14e832905993fc60f6823704d53fbe29285e881a701040694b57858a2d5a021c0e500852d460718b509fdb04045a44f7f80663dfa708c2871c21388e0328e229ac706346b14ef580ca3bd27f5c18b19891ae635c86691fd301dc002820a9fcf013c6f64fe58a7e02aa7f1c05b1ba204a27f0c04d01053f7e02d83a08ab7156c3204fdd8c863f6e19f833d01b93d162f58b330b990aa61548f4481db03b40574fd98c1a18141774fd78d3619927e4c44508d93f0615586da9d27165c7494f8984da0954778c0c71de1397e3198e5e9a9707fc7c44a6185fa221a130c23904c113d653084e909ea29325eec62f17b930462da805b1821344e04c8fc8983706bc1904c119f8231d2601cc031a96306c12e8d129807300c12c825f1821300e601825b1a113f5611c83109fa701440424ebd818a3af27e8c1a502793f3e0ed82529f9b0a8415c4fcb834e1b6a7e4c37300693f1e1b98fc5888a104a7becf7d144e13d451a4f7d89e63df27e1c4190b2a3f061b985b49d27007c0198c7495cf263c1028ae6998b03ec0974c5d99da350c5d48d5f18ba3a4c6624fbf84d60d7c7dec28b04a93ee62f0823c86ff0dfc2094fb585e20bb40d5813c9d431fec7a28ea09ab72e7c6ad82291a713e9e14682189f47113c1e247fb853e1fea7d0c30d10cd2bde2318af715c53e266c78f331f113e3631882a90c213e2608f82b89f0b00ec03c4e4781f6062c7134d6b86e23cca5bac6e504a52d567238b7516aa33e26b0cd6b1ac13df627b8a209ef70bc47b6c10d0c213d163198bdc9e87047c01a4f3d86120ada799c2a3054a00d2154c2a91e653a5e02b8e9685a70b4c3084edf81b20f12723cedf1c8d3cce15580349e5b11242364f29917613cc4604293850a0a4a5a0c06716813c8615f82bd053e0c22781c7cf057a0a8c01a4edf845e08845c04ed1824a0afa471c8e3116d3ad6319848305561842705c60f05d935d66ba8a5914d613c453e4d759aea13d42798a50971b2e347054e479a4e2d545c84e0180b60e8414f83749b9f22dc6bdc89505f221da432c2fb05fe21926bcc105020e18426a4c1cd030935162a28539082534ae08584dc814f029c13648e3915213a445548d791ae13a447148eb91be13a44754d1d9a3a238246ac4f511a9349643d84e910f9298652584ef14c1347646384e711d9346626e8ef909ad080e12f82029a03342468c85e11a39334e19b831e995f1dfc31b4bb3871e2eca64dcdcf1a2d325e2388c8684cb326c1324c2785ee0ada5edc4711931053e1a4814f06412ece1c68a9297470e3c5d14ba7868e190a5d1c38d15112b762398cae88c711cc23a8adc88a7118c22980dc904f209c6c54af589da239a56dc4e1077a1452531c4ed15b5271673f8c268b3718bc30883878b360e1a390c033040102ae2a180aa8b5713b427989c48adb1524211c3ff0a390ea6240859b196d05161c784970b5502ae0558a630c9602ac5d983a9120502ae055814502ab0cdc79341458846051429c815505420ea45d2864d0b1a15145398edf08e60e3c24a85a7022a1d2c15e8de31a023732211c0ab0c5634ac0aa83a9174d0516055862b0c860cdc0aa83a9163a163457585391616275c2a28edf08020e3c2b681451e8a1cdc39c874f084515b61508d7b163a0c8c6e68237057a179408a875f0e4235e20aac0ab02aa18ac695864b0ad929ee378866e94cf38043a547958c9e26d22b6c2a10a720ea45d2864f19ba15142398a5f14ce10041c7856d0f2a14720aac0ab0c560ea46958ba2815702ac6698a7b192e34945ed8d45029e055419b82a116723ad40ed81e911ca36cc15e82f7022a18dc3bf871f15e9325e53d83a911f92bd6249847315e92f6e46c8a7b8752192c53d864b11c129ee0558d45029e05440aa8145066e0ea41508b391d6a00cc0ed8489057a079c08a862911da3d5c391871d0ea2378c6a48e471336328c58740ab87520a845ed8c970a8a2e9c055864d11f902ae53d8a6d01563c82472c4e911c9325e5ed82a107522e8c325864f0a8a29d45388a8314be02ac5334bdb8542)))) (q (q (ReplayFast.packedGroup 6 0x39c5ff878d1cae00f45e04681818a035c61f407580ea0ee60628f0c81ff11045eb407581ae2c9403a8f93217901d65928063030e16dc2e38bd7179e110403a8bbb035606940cf8bcb177a2efc143808d01ce1a0203acbd70b8e2f3c2208b25077201d45ea81af034603fa1dccb2501ae42fa07fc0ff177d01d65e784b317ae16dc0c382c102661a5c38383b9077601d400780132187388c7d0c27b178d0c961928fa0a1831104221843d179e2f545e883e11e890ee625983b88f1b0b048188bc50502023c06b821703b22f0400f821d018a3674592878d0882171c5e750bf908642f207fcb2501fe42f65e0822f178d42ee0078bc5077616dc7cd40ff964a039c5e580d703b2210c5ff8f93179e18c45eb8287088203fc5de90b98352192285bd03d178119f6818808f178903fe07f808d030e035c33e50b58582085a7cac5b705122f145e38bd700ca09cc7ca50b38dde17e27cace671f291a4e0cb806505921a4c71b8e3b0d6e00441074693801600343494c29811e075c3b68c29178208a433f8b24a1632f5c2208443087a2f3c5ea8bd12096157c6e14293887a0a4a857c26904b208bc4a550ad86ae1d243548e430dda0b0416c8c331d2a2eec1858bbd1c4641cc07c909ea157062c0c690a997760b945e54f6d82163db274dc13b177508ee13a82591cb23a6c11d4143895612cc0a150a78bba0952852c0110415428e1e9857b17a54286185909f82ca056a84ec18d04f21d2284dc08f04fe38da84cc3791b21425e1198bc69ed70dd47b5509580de40f403b8bc1006e076401f803506ea2f32849c353032e2f2416c8bbaa12306b409e414382862eea847c0f31e19020600e80808bef17847b386cb0dde17da846c843178131a60478c68a1173d7c5de5089844208a45e08e2f1649421e2dc84410e021adc1da801500c134362128d0ca10b10945e64dfb84ee019c3c58e431bf607440eb874504ae2f142fa8f5d1bb2177418c8cc8a107066c0c98bd50a5e2ef2736ce6d177542061178bc0a0ff06ac0a0813b098200745e983d31d3e2c92734d07f177e3a2c0848bbd03262f2c07b8e68a0ff062459f8bbc9e5316e41b38441077539d673a84e09afb037422486409ae335c47948d7d09ee236283ec2b71bde41ee02c8128a0f32f9c83bc8fd20af193c45b4be78c96415a53bc71914ed1e563ca89d68fd32f9c3f4507590a61934430507381ce06e2838c64b10c139861c78471092932de2218748993f192c4ce4c3b80ba0e9a61cca530c9a2b022fbc2810bed055e0ab87ae985f389c77a8c2d80260eca18fc323034e0c7a607c5851c412fce0d4852702bd2fc607884351e592f8e30682b1055e0a8c152838300be00d2406c87110d206dc4264809821e056a403c48f079e22ea215c42b0a4a2f623f7c477196d1f263e487ee900b11c427484928ffb193440447c98f92203440388050ffa200611c80990126025c04a809d181e2f8c2008147100119463288c3884df024c04b826e8f7b1ef46164beb97e2327c0b58c3a9663024c04a8185019603047304b2f82d62fca596cbeb185d0976597825d165a0964598425d84b609745b94f0982d206ea5c4c4a507492dc604b80951e112cbe5978b7104be2e2266ac62919a925ee4bd826c9da7025c04c8ed29d4f157c753424b9b663f3402c824a93cf192c4f34e498c9e28423b3ce490ecd41be1a580dca0db192c438506b81f6066409750698a5e368a739c6fd0e59381e73990088b4f381c2d350678ce220aa832c66300ed418e39784fb89f2192c27d506188663cea82fc197198941762b28640a0b7193c58d50599422414e32789e88497091c12582008b7718742dd4c6183460674630502382062d3a7eac1af0ad121262e6884905be18427c4c28d1bea085c0f182b69e8b12fc6d74849851a212275dc01f1d751c5e02980b2884310842e788f70ba623041c5838d119a150446c442190e2174447e84210b3223ec2ce87e1103a173c47b87b70f6a414c3f1874b0ea21b743c1871710fe174c7a2888f0c3218dc3268d61115e159419e83371fb60954078826c9e8b174447e87e10676415a394c28d05aa2122210c4210ba223f2210c42110fe1f8440e81af0b9e23dc31487b50ba621c439488fb1e5e17ac8278f750c9a22bc19b8f4506f236bc23290228e5307bc7d8874b0dba1c5e193864d115e20fc19b888f113e0a747ea44218ba623042e788f720b223341c585d10fc2207479680f11f1223ec79783ff08421c5c138874f0e513e2679680f111fa177432688af066e09c40fa8f88a0b31ed43db85d111fa1f8482c84651fb6415a82cc4491039415e32688aea0ab0a8c15b42a9855200d2829c2fd05fe223c41f88aea0a318ac2b38644a09f11347974c1b8352306a368c47f06fd0b36102829d059907c6074827503aa00f412c822f052a1b440f84e59a07a08bc72c4d1181f6062c688504d8a6614fc0ae40ed809603b24e1c41f04ba270a7a8c0551ea1296e239858d071e169c2008a5a9bbf374c2388ddea09716642f54be7a0962f9c0b58ca4a09705b45f34be182da059c5f04e0b8c0e382a7f9c28d042d2ca62208b28994f12c47f54c3d8c3a08147f94bf9888e0f2219cd03506722df25f4cbe902d6059c5fc4be997d205b46534c2f985e2f3a5fbcbf7178530e65e98c3902d2311a61bcc3502d2) (q (ReplayFast.packedGroup 6 0xc403a80b5032a06240c98bd5177e2f2c847828d17ae2c945e38bc3045208fc5e78b2907a62f4c26083391c7108fe26885f4836b00a40118075047e03740da820f81ee2efa0dac20f179e2f5c01881b508862f541aac4d11ff506d60848bbd0312154c0da8bd117ae0db4014802300ea08fc06e80df218a2f0c033808d1f4203e4018802f017e390c34f874518d217ec5e285dd06a9154e1078bcf047e00c42db845187c60f12107c1b517a22f5c014802300ea08fc06e80df218a2f0c0338109177a02347d080310b72110407b8bbf0312390c3a282cb041d06d65eb836d0052008c03a823f01ba037c0da8bcb218a2f0c0338109177a02347d080f9005e10f42a98bcf0b7203dc5df8189017e390c2288c690d3e1d145ea8bc5107a429c2fd4553847e043408580310aa617d62e183ca8aa72f5c21e8029004601d411f80dd01be43145e1806702122ef4046810b1f4212ac6e38bd5032a14642a7c553017d11460468dc520560b0483f436f87c636d21b6d0c51e1908fe8628bc31dea0b1c11f8bc5086e43145e18109177a3e842238449179e2f5c5ea85b9032a31a2163c2c70f1a2c92163d08f177e03ac5e3423f82122ef411f8195058d08fe222823e859717742fa423f82122ef40468fa1086e43145e18067017e1a7c07c802f17a208fc12a830b107a0b1e2248bd4847f2f445eb8437011a3e8403386830e2a390c3a285dd0dca08fc28c8bd5089e3c645e7423f886e00c400e8409080e0dac1b4841d179e2f341ee83a2841f106c29b8414836b04245de8193064e43145e1810b1f4203e40118029005e01d45eb820f01be03742238449088a2f3c5ea8bd10b7214640da87650e22409c3c085dd218e2f120dac44917aa11145e8851901721a7c3a1814b0a9e05942b581b51b7a2efa107cbd702122ef40c990c51786019c0468fa1047e18c472180bf1c6e38143a187010d8612ac2288bcf0b723ca45a983bb179a0f3400a836f06da083c16182cb058e3f4c5e48657164a1df41e9863717a618ec4834451895604245de8031004600a403a84d117aa1dec28b851917a23c3c22884de8d8704245de808d1f42064c8628bc300ce18c472187451c0a00c43618bd50d8e16e47fd8bce8d8f0c9c8628bc3021604247d0802f00ea409c2ee90c7178a1e3c16081408d8718c40188f05179e40d48628bc30b7204245de808d1f42064c1608ef51b8918c608581090886110421e8bd5179e2f446e3902e847f01d411f862f0c62050211fcbd702122ef40c98327218a2f0c033808d021a042c7d080f9006200bc3088599218e2f140eb830d0d8608fc2f08bd10d8e02fc34f814d0a2e36b432446c7821604240188023005201d421b8443088210545ea8bcf08a2371c76146c3811a3e8407c86c70d861a7c33d814d088210f428b8bcf1b862f42863c32104a943160848bbd011a04340858fa1218e0b0417482e505b218445e58bc9032643345e78069219216645eb90c5174211045e2830d219e390c3768e9506a62f1a867cba1178a0074011802900ea037c06e8d9d088a2c945e890970bc22592866d0c7021604341748611005e172410c45cb8b92172c30850a78616429a865c075028218bc81f4fa19f422f5a864c02f0431431e0178216a18b0aac08482e50641430e32090c18c0a17a22a9c7430aa542fe03a813ca16f04f45dd4ffb87c63b0a7b8cf93216d39360c580f900063dc484f8e4c9f7308a47fd4f0d97863bd68448bc69ddf00fc1b38441079e16dc1da87070cda2f1c0748078987f039c03c47b185023ee2367cf9b17850ee677a83b28507171c5e141ab9b2e2f3203ac07507722c9203ac0751786019c0c38283179606840d581a7035e2efc5dd8bbd1ee22f54073808d0d9e1ec45e78cb7187e36dc3b584ab04ce2f1c5e682770452395e01f8e1e987f0a0c5e581af17aa069c0d08bbf01ce32dc5de808d00ea2f0c0338187187e02fa65bc44317ad30fe03a8bc304ee2f1a3d8c2831796069c5de808d035e2f540d58bbb00ea2f0c0c3843f09662d045e346cf879a0fbc1f18bcd179e00fc3d88b3a85072f1c61f8bbb033e2efc07381a5177a02340d68bd500ea2f0c114807517860a0c03381870f122f5c65b86ce987f01d45e18c3f1c2308a45e34c3f80ea2f0c0c38cfb0f1b03a45e3468183ce09521aac25508360c2c777432581d603a45df908f16490786074903c81a303a41a982791cb20cb412b8259178a0c2c599407580ea07840d581ad033e2f2c5df80d1164a0c9434040d181a207840cf8bbf01ce06ac5e5807501ae01dc33586d506aa085c81881d9178a2f043c98bc686ab07840cf8bbf035a06ac5e58075064b0b645e483550fae21a2068c1e101ae0344065803d007e2f045e681d90432085c31882e3026e3daa0f0c07517762f5c1dc83250f1a0782192cbbb00ea061c06b8b2503c2039c72b8bd3187e04cc6db866900fa01dc1e9803d179e078e5ff8bc083c32efc0d08bcb03462f540ce8bbd01ae078410c82170b6e0b045eb8e1b0d2a1d1470841e1977e06845e5819d177a01d40f181e1064a2f1272bcbd7164a039c03a818721821e3472b80010006430a72bc0750f1a039c0c38e5700ee002c7cc4e5780c601d40c380e70f1a395c70f8bbd050e069c5e54c3f964a01d406b8bd3095e12c45ea8bcf0352068c5de8bbf17ae) (ReplayFast.packedGroup 6 0x11045e9827b064a0f4c0988bc5011e06f45e19089165106f65e983d31c3a20945e582d9177612c40cb8c2e826309ec19281311f3642245e1415387a60f545e78d99179905262c985b482630f4c59486ce821b04f409d84bd098e0b4a085c43d0dfa4024255806901222f1c0118075064a1d240cb90b680c3063c7c5402382622f3c07f8bd7178e04c45e7810d178616e40a48bd50216087c0a9806117763e840118029211208340c58f37177d042e0a9810d178604c45e7806117763e8408582c717ae16e43498bcb05162f1c5e2908918ca1af43838f8f1e522f446c98bcc82172f5c163810b177a05245ea852f17a2145c0a9810d178604c45e7806117763e842dc86931f222f2c2f0828b1789054e1638131179e01845dd84b117a612ac0a48bd502162ef40118029037a062c0cb8bbf17963cdc2be80c701b6368c19e8153039506f619c81bd17ad0ce60308bbb021a2f0c0988bcf00ca3e8434186ef050617e45eb41bd82622f3c0868bc30b7205245ea810b177a00c4047809101122f145e8844d0a5e106c2f38c08821b04340308bbb06722f1c192828d1796065c7ca410d82922f5419c8289178a2f5c0478fa1178e0c940308bbb00ca0a345e581970d061c541b687490d52036c07c802f00ea0d545df8357021a065c25585690ad606f21b6c10b177a04c45e785170a5e1e045e8435586720a245e2808f1f422f1c1928061177601941468bcb032e1a0c38a8bd701b605245ea810b177a04c45e78355095612c45e9857d065e368c5e885170f010d5619c8bc7064a01845dd828d1796065c1448bc5011e3e8407c802f02190ce60858bbd022200c400e8023005200bc10b82190b823e32197c44d20d1087e011802900ea037c72e4149805e0cbc5e18339051a42d41978bc306720a340308bbb033204c45e784b302162ef4088810f1f4203e40178eb30d2e1c1c0a48e3b011e02440078bc517a20eec18e85b71742087c2f382e70c21052601781490b6e086219ccbcb02622f3c07c806117760ce475986970e0e38a41978bc3033212cc0328fa1058e38ec84d90ba86730cbc5e18bc7064a0b040308bbb033200bc10d8f95042d0cbe5e38bd7064a01845dd819902622f3c2598fa1065b16e4844820c85970834141c5b917ad083638290290775042e5eb82c700c22eec0858bc302622f3c22081911f4202340328e6a829304c45e78061177603e4011802900ea037c06e8449088a2f545ad8bd082170b1c0a48283005e0b2c144828d178a2f2c5e3810b04190b2e0a490c8853311242bd8568850704c40ebc0ff179d05260988bcf005e052414682c7042e0b0407f8061177606440468fa101f2388a0a4c2c7178e01845dd85b717962f5c2e081d700ca04c45e7844103223e840468e430e8a08345e2814906160b2c5d0414982622f3c0308bbb011a064407c8fa11c7612c45e984b317aa019472186ed0cf61a6c6b1832d02922efc1a881651d0508360988bcf00c22eec046819101f23e8471d84b117a612cc5ea80651c861bb433d869b1dd20c3474a81651ac60d447418bbe83af04c45e78bd7088201845dd8191011a01947d080f9006200bc1608bc7064a085c818867b1c86036c5e2869b0e8a0c340a685170bd6106c5e885e10bf504c61978b25041a16dc09882c100c22eec7d0803106722f0c16482c517962f2414180b50332062c0c88bd5177e2ef4227835b021e04447af8bc5178e075c114820b1c32198c1aa807c85070ce45e18bc71f420c94141820d0b6e0cbc592822918d22f140308bbb02620b245e582c117ae37ec14c808d06a2422a14cc3251bf60a640068b4d0da50ce62e3820c865f0fac00e808485070a0c19c8bca85070a0c592820d02620b040308bbb00620b245e19031065d0ce61418b25086e0834018802300ea03d47ba832fa1623642141c283041a171c7088bc285070cbc05c80bd086e08342db806117763e8407c803100fa0f341e184ab025e36dc35c8282865f00c421b80f9017a01845dd86630d1a04bc25583e3078508fe5e58f751789083601881b5888e1142098c447003a0f8c0988085164904c65e3832500620f8c1e285b707863e840988db7208e0a0a098c061177603e42558130835708345eb90b30d79043671d810b8582086a030cbd7178e06d406d810d021600c40178061178606ac5e785cb079604e410d41ab82122ef40da806117860a345e58289178a0c3419c8325011a3e840d58b2500c6110405f86eb047e2f241a9832e847f042c086802f05b2432c10d41ab836a031c77b4061a1120c9419c81b501b604245de808d006208fc5ea844300c22c940d58bcf06da16dc1f583c486db06ac5e78325018e1db47128bc083570c942dc876d1c5e2f02030c33900ce04245de808d1f4238dc3808e431c0a01d40d58bcf0b7201846e2801505820eec255814083570ce40848bbd011a3e840da80db021a042c01881ab06ab0f346da41ab8cf239942db803f035508fe018823f08820d545e7423f80ce0c9419c81b502122ef4046810d02163e840188e430daa381411f8bcb06da2c948478789177d0db619c806702122ef40468fa11c6e06d406d803100ea0db45e785b9210e37141e982c11d562f4a1b6c4d107960f0c2db83cd0cf108fe06d828b178a075c030823f179d0ce60da80db02122ef4086810b1f42))) (q (q (ReplayFast.packedGroup 6 0x425433186e701a2078a012c43f0dfa001c06f8e41164a018c1dd800f01ee08343a44007800e2f3c7208b25178e01ec5e18229064a06c42db8d99179a00fc0128e5b0e1d00960988007179e111c0d885b7078a0d945fc810b17a22f5c03a80710356050c7ba8bc50bc20094202841d1d8206f45ea818f0b0a2efa0dec4d10afe32420d8c10b17a22f5c0038bcf088e01d403881310356050c7ba8bc50bc201ec5e18025178e09dc7208b2504523b820d5c10b17a202440038bcf088e00940388bc700f62f0c13b8e41164a08a41928075036231a40d5823e83632f1c03d8bc304ee0c940858bd1012239045928063004a001c5e782290b6e366472b8bcc835700945e3807b178609dc7208b2504520c9401180751b8a0b0417441439796065c0cd8bbb17aa1f8476a4131800e0842085c007179e042c0038bcf0b6e0f8c03d8007179e2f1c0988bcb06f2111c0128bc304ee0c946d78dbb09561a4c5dd84d10c9104c60038bcf06f2111c01280711c822c945e3807b178608a419280751eea2f141f18ffb1ea616dc1698c6518522f3470c803f0cc63ee41ea8bd3098a3d145dd819917a900960038bcf004a2f5c21e8bd102170f8c7a9402580ea001c5e7807117ae10f45e88437178e01ec5e18277064a39045928229004a06f45e58f75216202261f18dae804b001c5e7802300ea04f42688cb717a9001e0118075000e02f40124007804601d409882c11d360224098810b179639045928bc700f62f0c114827705060c9400380750332062c1628bd5177e2f248518d1e826301ec5e182831c822c945e3822904ee06aa044c02300ea00960128ee3026210e421f8bd101122f52098cbc700f62f0c13b8325065a2f5a044c4491c822c9404483cd07a2428c842846c81132f1c03d8bc304ee39045928229064a2ca45eb402597ae02242db8e41164a2f1c03d8bc317762d5c13b8229064a01d45948441065a009463484b3178a2f542248f750fc102265e3807b178609dc7208b2504520c940318bd70b721104044878b0e920014832410d8a4e0572085c197177601ec5e182c105860b9a03dc14305122f145eb8bc7064a3904592810d079a06c45e0807b04662f241f183f707de2f3c5e98bcd1dde04c203dc3cd05122f14047828d17962f5c13983251c822c941f183ef179e2f342208367007e01ec73286630336064c0c686fd02162f545de8bbf07662f442bf84ab065d08461f18bce836300f4117807b0cd61b5413a410d82860a245e2808f051a2f2c5eb8273178e3904592810d179e171c7318f0f1ea60df45e885f1087a17840d888250582397c41782e317922eec0cb865883632f147208b25178209a411782d0821b050c1448bc5011e0a345e58bd704e62f1c1928e41164a018c22081b1021a2f446868373084a364c2ee8ffd0746420c02e8e4317821b247b3410d82860a245e28bd7036204342208bc7042217dc5e042118b6620942ed81b5853e0c0c15c41b19c822c945e683d1021a050c1448bc5178e06c441290af178106c67208b25179a0f4401f810d02862f5c2208289178a023c1468bcb04e6036c5e381b1177e06d4117823317822f24098863b0b0e3b720dac3251c822c947329093107e25a2086c14317ae11041448bc5011e0a345e58273019a01bc5e383251c822c942db85c50b82085410881b517a20b4c5e6803f06ce0f440868f3885a7412c68641b597ae11045e2808f1c822c941ff85e106d617c4086895d13060f445e681b5178209a4168c25912ad06d61928e41164a018c011805d0b663dac0da820105422f2412b896506a60cac6fe410d8b6e11041928e41164a018c0118075045e08cc5e08bc9036a2f341e88eef076a2f4c380810d1c6e065c5dd41b5855e3daa0a1c06f178e0c947208b2500c601d47168bd1012206d45e7814308720dac117823317822f245eb8f931c3a210c16c82d105b609ec2db85c117962eec30881971c6e1c041da83bb0ef20f341e983d109562f545e98bcd214618ec24d41b580de01d422380dd005a171c0da414380de01d41ff814317aa112480580dd178a2f5c2f085ed0fd5050e5e3802300ea2f5c169827b06d610e404883251c822c94031802300ea38dc72187010dda0c343bc83bb1776050c16c82e505822f245e5835306610c3613d83251c822c940318f410cc616dc7b842d38396066474d427584ea0b4a174c2c91d350b9e7348bc885bf1e1410c42d384b20a5a163c27b1c6d09fe163815a843f008c85f404f809e0212106c18f177d072e0cc819b215106c65e3827f046e023c85580e7058201bc031802300ea072c11781b1178242b40ec8437041a0b7c03c821f179a017416942df886e01bc0118037007e2f34169cd1320262f4421c8bce841b0d5c331820d0dce0b1e1858c32843f0f341e883d5196e2f3c5e98bd50b8e3d8a106c02300ea198c33486e70d5e3a54839909f1779072e85582c1178e0c940118075041a2f2c1ab821f03960b1c16c82db05a22eec84a8e4d1f310b1e5e3820d03622f2a10fcbcb178a02545de8cab061a1f7a106d0ab064a008c17282d505ce0b7c5dd8bc906b208343cf9094841b0b0403a86630d1a04b41a28e4c839742ac160832500460c2c1538c330dd21bb471e8e31212a0ba45dd41b1978e2f241ac823303620c9c1b08868837b2eec0cb8e6c8263) (ReplayFast.packedGroup 6 0x418226ac02d1efd01ae0358fe689a303ec73842ab85563dea149c33d1d39019e033829286570cac68e44cd90ca35ea263c447061912f66478cc489370f6476040ef81de1c2203bc52f00ed114602c8dec8837038c78443eb8322410a1e5c25b208904360d4810302f604321dbc3e1076b137c2998ec086fb181c3f243598b1613a41ac436d83820d8a166c61d05990d862b0864086b30d646e942a78c5a33f4153834517f50d667d9872286ab18bc26e43538ac6430a19cc0dd0ac2430a198c62d1f690cbe2cc859d04a90cb60fd8f2086570cac27788d4865722ec27488bc864b2e3471a88d8861b161c71042e980b62e22173c4dd0202346216fc2ef05e20a3416f42e5843a0a3439942d18cbe0b42171c307056e182431e42db853e3a8216cc29d0ee10b4e2608fd085a3162c30d8602858f01c46b54003887a000a144c289058e2622165cf1307850b2600f802f02510b1e4c2828907122602162c123023e0e1a161c05b1dad0a263588984850703bc058427f887e15bc25683b31ce613e213cc6290c8902e637f8665076602e403c4275827e3944828813a84d30f8c7604267887615bc2a6426587aa2d7c71f8c3e847f03f4343423b88763de210fc0c7069d08560838c1c84230c540fd85b4841f040c0ae420d80a6308a105c103033a0572104c0ef03c7014c05641d7840a30120e5c1fb002b00547a782bc837b121c2428d8e81ab00cc06a8252836318a431085da835710342f64197832e06ac5b38225199d06ae117822116c9065e6658b630452331a0a9c31d0a59050e017801d040104ce13285a8826306bc3f040bb824602ea096cf330579042e3078de481ff40b435140d18c9a29ca061c237062102ee0fc8bec80fb1114214841680f702642268f82807b00f447e88e109ca23b203bc1a9183d01d61538fc0807b00f447288d8807b13cc5c540378c0e183c177402381ae086200ac397073a129c781400d89d23152005c1f9024e0af2003c103202d001607582c680070da47bb40019f42001c00180f70001000e5e38e41164a08a40028bc280030004720800d17a22efc07f8bcf002a2eec592800b1786000c331868d1c320f8c6d78f53095616dc852876a801b10f45eb4003977e002c5e18015177639045928007178e000407f8bcf01be01dc01b83e300062f346cc82670b6e12ac8238db70ed5002e0058007018e42347208b25178e002c00380df018e01d481e86630cd61b0436a8023178a1e4c0068bca8047002c00080ff179e171c6c14005978e00047208b25000a4202005c0010582002c5e180151776001c7208b2501ee2efc3b48bc680170b0407f8bcf017a00545dd800701be3904592800517822f1c81e86630d1a04cc2558e62800b001c0638bff03ad00067208b25001600045e1800500460b5484b8bc8804739045928df52179001605d8004801b075411d4005801600045e18005002a2eec00380df1c822c940318e1f000600f47118bc1058201ea002c02300ea023c048808d178a2f445de831d0a521b6a000cef5000e037c5e3800d06a2199c77a800701be3904592807701760004002400d9dea002c00a8bbb000e003403e80048177001c00a8bbb00fb062c1074005978e3bd400a8bbb000e037c0648e41164a018c3a48e371c3e2d0433186b7000a12ac03e820b079a0ec42db83c9179d003600a8bbb000e037c7208b25011e023405d8bc5177a195435d400b978e002c7208b25001a08bc11480c3178207645e1400d800e037c7208b25002a2eec5e58197001a33ec5e1400d80163904592800d007a2f0403dc1d9000e031c10b400d802a2eec5e581971c822c94031800701be003470f40379c822c9401f807a801b002c5e580151776001c063808f000200345e280371782076c061807b0cc6386406888431785034616482088187001c0638e41164a08a410b8bc280f7001c06f8e4100ee2c9201bc00b002a2eec5e58e41164a08bc01b8bc305921f6a01bc67d0017002c5e540258afa0cba005cbc7004a02345de800b058200545dd8197000e3904592802300ea03dc5df8357025a391434a81650dda09fa012c2c1002a2eec0cb800701be390459280630e9238dc3548e29002a2eec0cb800701be39045928063004601d407b8bbf178e386c1ab8d63177a42848394015843e39045928bc700f62f0c1148015179e131426684d517a60094331800701be030c0608e41164a008c03e903d00ee054c5e08037078237b2012c73f043e00545e784d117aa13145e984ab000e03dc5df818f0ade32dc2a84015978e01ec5e182771c822c94114821f0956034433186fd1c320094141820b002a0eda012c0d10cc62f1c03d8bc304ee087c2558e41164a0f4c5e98283098200945ea40d19c822c945e3807b178608a410f84ab000e037c0688bd509822f4c1e9807c81a309dc7208b250452001c21f80d1031e083a068c00701be0b2a03dcbc7043e001c06f80c11c822c940118075027618cc16c82e3179208cc03d8663212901ee03d8bcf178e01d4011813b05ca2f2c13c82e3043e18cc25580d10b6e1704012861109962f52068c6e700ea008c09d82d917920b945e58007018e3e4c5e08e41164a0b0400380d12156083a03dce41164a2f1c03a802302760b645e4823305ca2f2c171821f0c660b0400380df018e03042688bd50396)) (q (ReplayFast.packedGroup 6 0x4ac2608a95096e1cac3a68f1f1eb113d627a861b0dc72a5472583118c9e2a62187c0c3061e0c44248873b0dc6174455746e38622124439d8ab10dc611c45518a4f1912156435c46e3871e1d444f886e319311cee1c789170e761d7e2e88ac28e7711cc3a8873b13ed1246512891714590c461c7862112ba190c6448327035e15b411b828b069e1d7c3ba874b0ea61b7439283111eb6180427184908eeb324c2c4895b0bd11d7e5128a2b0e77342c3a987250f861b8e2718f5a861f174400c8a2914a62ab423988150c422af41878abf0802163c3998c89035e15243278ab51c96156c553861b1e160a74235906f13e90c3e55e8a53155a32242b682371f360c3c30d8aa71c96108e3278ab4861f32242a486210c8606bc1938a2908e60c3c3af84f50622162437185e90e76108a3afc54908e60a6c7ad830309c60bc409584c1154e12dc395871f092604546f7456d8bda1ed42f5430f864e28a44fa834f053a0a2c27a85890bd5030e1878a891526287c5428a8d08e615b45248613018620743f0895d107e15241938a9113d6163430c8f0b0bc716343b186e1102e178a061c61308e62a345498a8f0b1618540618a910ec61dd432b85e30dc21c943be875f0c82190c2a483271e16205e2f083108ebf18243158a8709d2201431b811505ee0ae2309c29d107e27aa2f1c7630cae1d7c3a585e31f6208dc11c81ed04d626da061ca93151e1854546858b08e620fc4f5829d0ec61b840618549103e249429f864b1515030e41f89eb053a191c32083270c0a030c2f5456d8c9a2a4a27ac7631e161b841ff8311046e17b2187c56d061e230c2ed8629103a1f8441f833d09ea184c5588a9715662e8c4f8858d053a186432585a7155611c43e68aa28c2720742a4883f0c262a7c55089ed0802163414e86191e1611d454a87cd0edd184e30980190fc20cf419f881d0c52243c40b864b1e922ae227ac5991e5e413c26f84f50825184e563858d08e60e3c3f1890f0e96184c3168657053a27e23b7c64b15311d462c5829d0c3a169a27ac03319510c3e1878ab30c9a293a187c56d187224344b28473071e0c3c52c8a57190e35d472584f4861f11cc1c789690802163452d87e30a921d2c3a886411bc61d6c3098da10bca0c3c3b749698c9a2b1a486c90d12cb2a843268a4a921b24344aec6290b323cbc3f084df11ca2122486cc39071e243452c8a5506b229343258e4b14a124361c7864f0c9a2aec5628e4b1a161d4c392832b0f8515b65148a21144a28bc1c784730ada28b4200895d1456207448685491bcd25761c78359144618ac487456d944211cc48687c30e3a378c3258a271c96288c1ac8a2b103a15b4797495b853e2394308495180320db47ee49178fea296a487c7f314b524365108f7d09d2392c51148e58c0e0dfc32048d589be2122446cac10c962ad2445c64b144d21965508bb315811f1e0db88c08f7f006474747bb88220ce23dcc0770bd11ed62cf90208f5b190c1af86051aa238823d5c3370c8d1e8e2af84da8f3b00640918f428f23040409e42eb9eda04f2038c1fb04e1009e09482bc80331e7400c85d90f7e1e443da82f705d60bf43d14019803231dc013406f82fe0d8a013c7bb00331eac3da886500321efc17e879c80330b0417b807100de009c00c87c70a7a17541d187b90f5a0e2c2e88cb5197a34fa432c7b505ee1e4417587a28f6b2e6c43287bf0c96119c3da48658bb22e6a423c2a119a5210e28b814a907b02bc0c2482f816a01e23d4ce0f07d51e463c88c6b0bb21ea43d1879d05f22e6a404c22716e51fae1178b868fcb0d3482847df9fb63c9a3edc3450c8516ae2d589cb09d2271a3decb15047228fa3c7c78f0f791e4e04a8bac8f1f2fac0b6816717bd098636682608a57061405586da877313d453884e714d5003e617800f07710dfe295844d06fd1e363ab85bc8f1718cc26e8de10c1e0aa672f82a885f71e2c17d8a7105fa25ba17dc2fb05f2265a3c5c95b14120bfc4f247898c22121e243848500691e063c08789122e0bf4491478985f20bfc48d4781921a244c17d890e8ccf182c333477b89d213cc4ca477981b2104a3b6c2d516f91dae1d88b2c8ed315447eb81348ecb091c1364743895e0faa18dc1a706362022391d09105e91a1e3438da68e2311fc26d47098c0a17aa382c9510c962562377c88b112a13a444646ed830a14e47e54135807604d2375cd61118d1ba62e58e6f201104ce14881ef02651b9e1c78497192515c6827856882df051c0b785711b711b3e0a386588d931964363cfa50be904460b0815f17de044401880d9078a1382361c1a902bd1af63278a408d77193c47e46b98c9e2aaa358c64d14351a56194837c8d271834305813902251a1e7d18de086fb051c239837c8cfb19f4356437d9bd20c4a146c4df06fe137201bc037051a0df2341c05d0b663a9233ece2907d519e60708ec88ccf044c1c3465986520c4a32ac8091bba056a324c60d0b9918c6304860f0d01043e08781608837062420d45fb8312403a13ac10104e9099601f82648bef0c1c59845f585f230f22f8c1a31e010a4e06b82928b9710e468a44c787c2131a085c127021517162bb8bf08afb038481b4553895a40322a8c1672009153627f8846841305f4104420b87f21fda0bac175041514b6315905c82c706940b144ef81e2) (ReplayFast.packedGroup 6 0x1842462c45708d20372460ca6315c90d0e4c684ed131d0d061a0834301b9135601084d4917f0a7c17a8fd10f5d22f609388bc8f1741f416481390f1522f60908034911b13a446d480b82020bc2155c2ab1f690546240859a8187040c09440bb854202ec405815101851e4e14e85fd8472148a006c793111a17f4006853b0a820c1c45cc363113336f4607488d8a860032445cbef05e922267898db48f27003429d8793114d0c3e18786428f8720743e187e0904f18843218c89035e0d3c40bc28b0ad91ee679386430c8e182430287b9064120562a58475103d17f62fe88c690270d7c79387f59b4a191a2fec7f50bf91fe611c8bb68fbf051c23a87de8feb14ec0064523880211d40a38c310a450b2e22782ca8ae3207409885708fbf209c7dd430f861e15b23e9c1471b151f0e0d78d1b069d1eee2b280dc8abb157432247ad9f96414436d471b9dbe384a10ec2eb05e90036006821d0e361eb23dac2c905791eb6006821d066e1f842ed47758a5a1dd20dfc539066e0d7c0df8e8d0892191a3d5c5570f55087610e88ba8267162c04e8132843b229c10e87938c9e230200cc0190f251e2e00c878a8f1300643c444878032121a333c0190ccd0aa600c82a888a3006422841cb8032072a096c019025906f600c81bc84230064108407b803201ea10ac01904290e1e00c83868b3700642cd42c580320b1200ac01900291dd600c87de8edf0064716475f80323daa3a8c01920311d3e00c8d7c862b006418a474780322f8a35cc0191fb51a0600c8e2a8cab00646a542db80320b6a309c0191e65114e00c84528ac7006478143ad80320eb2298c0190fa5135600c84d48a4300647ba451f80323cfa25bc0191e6d103600c8d8e81bb006406e4035803200d2153c0191b0d087645388c3001a103429f853d073e392c45e86210ab62e9c18982a10596174429e8c890aae087418182a6843b08740a088b9071e222443588c505f208146998c7d1a7e18ec2588d42881b229c32688c686270a841a48c1b17390c162cf8e8082570e3c45c40c38f7e1ffa006c0c3001a04ac753830486230c1c1b143058a660c4a095c12b1496030c29983108257030c75380c30a66230c095800d0a3e12dc061812b001a1ae446185330a6e0e7c2e8840d060a147a206c0190a6e14cc31083610c8632242b185270a4a10342f685e91eea162471080f1096e13943278a49123e0e3c5f486e6860b1394238864f060a292228fc5370ba2103225bc64f149910365528a8b0a422adc2388d0b0ea21d4c4f987251eb6138c62a433988e2139464c400d801a14dc06141ab80323eac20681ab03d20d4c1218465067107a620681ab1aa207a4302851c801b030c0068aa10a661dba006c0c3096e1ae4340851f001a11fc315855f0c8a207419f86550a62314428a8746801b147c34084b702562b64446800d15262aa45ed8ac6801b192c5458aa5157211c400686170b1a184c38e829d0cad1a0635c84b7073e030c7d58ea70d0214cc56c850b111a1d3c3cc87750c962a4c43289c10ebe24a23baca8b0a42249c4dd875f813a30923a7cea71c4211b407887ad06c609c470e873d8362176c39dcf2f0b3236bc2e647399ff21dfa35cc53901851a0600c80db019203643dd451f8a66030a25bc0c30a6612da248c2d720490c4e2868d04860b326452b41d38bfe32ba095c0c30a6e04ac1828a2114520e7c50f838f12c20c1c6cd883f06ba17444ef8a2b040a0d8c7c48d2903a634cc1198b82860b030c50c85330e7504ae0618a2f0a66222a061c8bb1132030c39c812b118620fc183835d064e22fc2e888c508e6162c1898147060a2222189c54510a90c1614e861d062504ae45d868109221ce439e83050d72229c3a7814708e604ac38e8de30fea147a3a7c64f124d0c162e886b908e60c143a78a5513c6247c2c5861d0fea207a3a7c74f0c9e2ada3a7c4730b161d7c0a3874f053a18743b0ceaf0cb11d7e4888919053a187474c85f48eaf051c36446b98d72293a3a7c64f13e51cf650c873b8c9e289a39cc4910e5717f446346e38c12183415186431bb217aa340c5450185184e41f89f28bfb192c46045e38b1e1fe22ddc2550a3b0a2c32144b7896e29643278aba896f19343258a50892314f406143138ec61b8418944238e7a0c4a130c2611f610c162118a5282573d6c75f81b48187030c09585fd09222a445448a1f150a2a3425b830513d512de239851d0c2612dc30e8733064e178a248c8bb018604ac2fe8d6d073e1b8c182801909221cac558858d0c4225fc409838f13e217445578751040a342c23784710e96405455187571a8214b43ef85bb018e17843408d228e570e3c48b872b13ee0c16182833b06b91cae23987510ebd1b8e5568a29157e11cc2008c81096e20fc4fa44b78b1e12da2fec6211f56190c644833f067a13d42a38449060e2542095c12b1171179665181ef0522098613087548a3b174454744f580323d22187c28b03d22394820412b81860c3c54b8a9b02562a7c52584f508ea2a546448559062113d627a85d1153913d62c6840112fa32242a4851d0e6e1ce43a7876119463ec42f28ff1137112de14e861d0fea3c2a095ca2114962a5c310895d0c86322454e81af0ada0a2c7cd834f025611d4371412b8b1632242a486210c860c9c27a829b0bfa3d6c18184e305e2))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c18383350d46003439087b504a6176c2db835f1fe61244288832b06a20af40138ecf00ce2abe02d83a48e430cd41388aaf155216143904aaf866a1ed465c8fbe866b013c19a4aad9d86111c1e485cf004d27be4f781d2866b0cd4556835b01ee15e2556c33515570d740d08aa98b0a0dda2bcc5790c8d160e2c1850c8e4310d475e433586be0cdc1af904906c60c1c2ef85110656387424883351b960d44390802100ba01540ff85db001a16dc033cec3046623cc1798b6d172e2d645c78bb9176a062c0334721a0920d8c18385df0a220cac1af8e1d066a0d443908aa90a7a02cc42b81a70a66057a554d04906c60c1c2ef851106560d7c70e8491066a1c841a88aa70e562aa42e78bf911e60bcc5b68b9717522d6459b8b4b168a01240c5816d01f63832554c363060e14441958aa72092177c157835f1c3a0cd43908dcb06a2080401381d11d8608cc47982f316da2e5c59b8b8f152619dc5a5433586be07d40fc8aa9066607e40fd835f066a0d44553891f12f60e7c42b4aa99f7a09b4553c43518452a6e2138fc8951f300c38242f39aba09dc1798039151d240602c81dd0c2211442ca82008e4316cc3904233884e3162113cd5b0466089c1158b9684672e1c1198d2e91e72a6c5c342f381d208a417948d19aae35541e88b908b5b237c48088f30b5a2342552c94315e6291c1be8b108e431c841d24aa39bea0d72550c031004204a254fc2a117da332402d80c290af194462e885510b20e2442b4a9d9aba08a454dcd4307a2351a369c0c701ae071a35bc0e904ee0a543698e3d0d6e3fa254bc233046208ac67b4a95807600e40004a93971e2ee42f08bb49523016c02e82be951f00fc61245df86022dc42ef44eb91fa13ac4764a8b903a190c19f8a8a8ac70c042b18bed0bbd2a363fb804f057d2a2e2278a898a6a15a2543c60d07052a1645e82b894b3262c200899a8fdb29646b44497871a125c3f64a6f84722722532c93f1486284c1be8b0c8bc73d5c238861f053a178a531c2b7057201640e745c98b920bc252ccb9f07a235ba51acc8503f628d415f4a1f8b823e9a4d9c58b0dcd185630a861714dd262652e838f14c9238e2858d388f4711fc31587a283fb3d6458c412d83f60af4096860d1b0104b60fd87a1057a04b430681fc900b201457c48b58b22287a455c58d0e9a1dc47d8829b1e3d0ab615682450eb30c8c18f820e8b7b1d642de8be71c96238a3c1c8a909e622ba3acc53b17cd0e660fd8399042116f62de864d116918c63188c848b7b16f432688868c63262415b46198a2a34622dec64d136618c430c8a590c6e1e0c3ac8be710d2229c2e788b30b1e08142de83b11c9622aa50dca1b054236cc7e68cc903fe030a1cbc3970c25296631a84cd14c526ce2eb86309363081469b46318c62193445849af9bea40c459c46318c9a18c430c8a630c6e1dfc3a68fb10c9626c44d98461135d26ce30c8a630c6e1dfc3a68fb10c9614ec4d8c9b303de25ca318c64d1362186431a830914c618dc3bf874d1f6207b479082b71b6609c40298ee70c6215040564631818e18c413549b18c9a186431a830914c618dc52c877f0e9a3ec40f68ed10a8a26be54281ef1362074c4d74a8592da074c4b54a6385fa21a252cc6350c3218dc3bf874d1f6207b47908a57830609c2473cddb189d20f647381288f7718244f841418ace1eea09fc1411eca04fc062819f107908463e782110b6a18340054a5590ba31344584a4d81c22932492c591124902ee5b880ba879703841e545f181ee17c2529c0631c3d1d1e307874694a30a7c83e4a4f83b64042526c0451df9134601d84d084cf063c1334a4b81d64272474c8e9120d29260748e58850b0a1459441cb8f42072a108c7a10421195632a89ec946b016c7734a33913613a444e4a2f95b6369a1e0c62f0c1a0f043094a2d86ea0e9e02d83a694570e341c588c8921f18a44874a2980163c42513c471053a3cc2487c387121d0f061e085cc944b11d416c44f789ee1082511c349183609e22b2cf270aca1ae2510caf511ed287e3148788943707dc3da43bd88ee13fc31783bd13e20b9c15c4a059a5618424ffcb350c211ef64ff87bd140127fe27984ed13fd238e31a864d11c51ef62748a04814b07e405282708a471ef4291436d86da1dd250ccbf717c22cbc6504a078b1e10043fc48c198fe23024fbc34920a127d60ed87b4937718544dd47d388e61f4a013c03300620084100802693e700c42408d1893e3183c1528d1893db0adc15f81230c2527ae3ce82bc93cf1e7430982b893cb0c247e649e3828e36aa4efc2b70572050c83d49cb81ae093c4e547b585461ed24e5c3351671271e32689e68ff30a743fc49bb8c2e186450349958c962c62494c92904d526361ce8397006926261cb82a3117926160788c72930719344344981890610324bfc05b025125f6080909092df12a429d851292d3193432589b2917f18b41a28cef1f3622fa4b2cd790251258616b864486970d2c5be495b8a723caa3bdc1031b990b7616e813705d50d0e3bd834292a328cc2768a34925331cc136490b9806242a493c40d0b2a0b6a492c5950d0d247e232845501b9239e6ed8d788abb18b41a6855c911b223447348e991ba13a4474491980660084100491195fe2c4c7ab8aec921f0a9c308490d869a0d2c46248e588f2) (q (ReplayFast.packedGroup 6 0x1c402f86eb01e209a2038c2bd0bbe0f02037c1bf057a0a8c1528bed060e0c0403381c11ae2097403786d31b7a3a2c013901f0c92068c28f8071049a2a3a037c307037e0af40e08d7106be182430787290c9201ba12ecd7104ba22641af425d873e1824307835106b60c6c3948c5d0c920a220e0c30100ce06fc15e860913e20a8c152860d0c1e2fb42ef83070a6a12a40b084df002a0b1c1b88027001a015c13885e904a607041af8dbd0fc20f120e0c35b1c06407c7d181c10c9213dc13b825d110909de11288608383070427b88768383194448541bf91320c1c0e08515024e1f3c03384770562177c0df41c186be3944183830100ce0d440e08d710f6a3f8c013864905e6014c059825704ee0b8c14442779752350c6af8d1704ee2922179c3071ae23f8c728806706a208cc171c9250b6908ce32485db051216dc5d48d431abe326c35b41c1824e1f3c03384770562177c18381bf8b36176c253856280cf019c00f804f0fee021404387c517da00740e080a78dda0d7a037d06d10ed019e03780a70baa019c09f801e814f007c2a1851080df019c00f80a700dd04fe2a18545073d029e183863d0baa18242a282b9024a0e7a037c067003e150c29c85450a7e36341cf806f03f609ac7e381bf05261b9412a406f803e150c0338545073e16cc00f82e3003e150c0338545073e16cc00f854300ce15141cf883f1b1a173c17b832b0a7e14e42d7821b1d2e364c0df86490bd22dd4601823280cf007c2a1853f0a1a029c2e78bf9003e029c0bf81fb107e13ac0ff81f700ce279c2d885450a7201bc15c860f0c120e0c1ae8a4f0bd639fc320406f803e01bc033c01f014e17540bf81fb107e07fc0fb85cf0a8a0ad409f82f317f2019a179c53f0e55019e2e788250baa14fc2a18ad90a8a14e47a881bf00ce0d6c3fa406791e60d441af86ed05e637640188b8f166e2e5c7fe825b00cd05fe2a285431d2631e42da85df0c1a16544f540a7814e05fc00f8545066a37bc15c8aa30c12183431e85db0b2e17341b183bf181d0cd6053806f003d029e00f85450a7e0c1c2ed817f056a14e419a849d03ea07e42c280a71a0e0d7c2368b3d01b6095413640a78a7e15147de80a71e5a20722c2c53f037d12762a2853f1d7a14e40a18f510a560eb61ad87e0866b15c42ed417f803e05fc171c06f057d05fe00f85430a7e0c940bf82bd0c1a18243078bed05c6176c29f85450a723af47b783351092085c6838a9a866b14fc2a2854306a2171c134864903820a2462e42178c1a182430785df0e8e21240c0835e82ff0b8c00f818304e205fc08a85db0a8614fc19285450a720d7c2b880ab1ca600346ff8c03042e19242e3822e842f25344a9849712ad044e2488112804f1fac3698216803f0cd42ef8307004e007c15a849d0759160e2a083a2893b07dc2d981ff0b050eb619a801f055e177c18380270b0a01742ed8541093a40cc1d64585866a0c1c2ed8335003e0ad401383070a76144c25486070c16161230bc65110c1165e7fd85cc8b0b1f845458e1d1811158e2cb8584803f185c19a80270e42007c01984a70ac51c8630b80270f9e0cd42ef898d066a0c1c2ed80270a82185c180853b094e0af4304860d20761bae75e85cd15521faa30bc6170dd6165e2cb85b48dd7185c00f8027066a00cc2b182a3060e127c66a85da8c2f0cd418380270bbe16142ed86170f9e1c8428986eb09511c8629d80268dd7049c158890e8b0b16d430685950b0908be601822f17522e3c5498bb5166e270c5bd422f9aba08bc6808882844b1e3c1128a188c2f183c23d8585917a0af22c1c2a712dd13ae5b8850686ef2dc42844237846e1baa19ac0270a760d8c1ae81a106ed0a0e3098a84846f35842754027804e08dc3e2804f0fee021c3da8271057a2fb4063860d049a17aa11bc027046e0a0c5554237804e160c3da836306be0c9c183851106561a8c3f5864905ee0cd411b8585057a2fb414d886f10ee219c30b87390c6d16167678271066e37622c1c0270b061c84141c30701ee16141418a9b0dca176a390caab0b07009c1b183070a220ad4195835f1c3a0d4419a81db0e7a07ec0ff85b30dca3d74553842710ad0cd68258ffd0bb50a0e54d8f2e804f0cd401387c504e21ed454687f7010e0c1c15e8bed018a03cc288832b1e4a094c5584027866a1ed4390802705060a846d98bed199220e40ba824f0f561b4a141c0270e420cd43da86a304a6160c171832b128a19241958863180610d41414945842e035c55445838b06009a3f5cff306bd19263248d0318be2dea324cd2f0fd633fa199c05b12c908ce19989570b1e2552013c35f066e009c19a86a30f6a0d7c7f9836309220c1c288832b0e42094c4a285b50c9218342ca82bd04663b3c601894b137e33d4549494589de10c46018fe3057a0c6c328884e8c93173c5fc851106561a8c1a885b511e618342ca82bd1d9e300c033433392b2253c4a38945129a26ec513406780ce21e41028862804f0cd435187b506be3fcc1b18491060e144419585df05ee1c841a885db0b6e19241508bed153e33244e58333004e3b3c18e891f1806019c46389b7137a27bc4dc464986c60d7c183851106561c8419a87b504a619247fd8aad00420ac418d8aa715631944601884e8c930d8c18385db066a1a8c3da835f1fe62ac430486489563) (ReplayFast.packedGroup 6 0x1dfc3a6871b0b5a23c464a88ca8e372b847d88ade8e230c24384c5d700291bb64d48205139d13ae275890285270ae41848015057a07b417b853b052615042eb86b70dd71aec11746cf8c7a275a35dca210c9623ec7d8874b0eb6227c43f88cd1f7623ba35bc1fd045d18f657e8a4116162c7449d87df15a107f64dd86370efe192c3a687350c7a3ec40fe463d959e2be458a8b07147e24dc0a38fb685270af415c83090a760a4c2a08709061d0a4e1498f80881f11742ed437d83ee164c7fe863d081e0df231ec38306ed18be575838f15a1055e1a481568c0f100467345fd947622b44f045ef995a29aa2e3c5c714fd173649889331eae24ea0e0ca7f0b8e0702211c9ab135a24544da89c1139227344e883291baa051c211451d8a3a102a163c2c710c9165e2cb8a448817102c32145c9948a250458786cf1429171e521832914250c6e18d8b208b372b4c5908a43127e284c58689d90f262c022cbc94116062c3c56a85fd13b916565818af109ca2c6a0b8cad3148624fc5098b17161a276404e81708ac718b417790910c89149642587d910061fc44108801106d147e35d84dc89ef0b2412744838906239a000cbe9186e0002275c895114a0a7427544f398ce0e3c61544eb912a234c48388ed11c21874274c58b08e22f9226ec9b5124627a452f8a71143a29d43c98a828943416c54044219df2108224ecfff0bd1125e6ec864288cb120c26584219c0619120d3c15f034e42e220ccdd905160d3c0198778881f103c2f4440b9dda19021e0c6090bd214cc5ec8640877f0e9431a864b0c9a2e946158a7714ba163437343ad83e21e6a1d2c64d0f050d6631a864b0c9a30ac53b8a6d13120d6453c439d822a2e94615849714ed0e5e2f585ed0c0a0e2e29286408707118422a837d0bd618143218fd50c810df67c08dd901ae3a221bbc30f1f8a430208dd0210826191c06c811a86db254427484f314710d8e3158ea7061f0c3c320431f8c9623da127ccc9049e083a142cb6d19c233cc66b8cf119da2d141e88284849f035c127831e825722ec09588c286a32a845574335873a0e5a18dca4304722762144cb690512338a188caf314de28da183c6070c0a0e0a180c60f150d05c60a38170858f0b1c5778389071a2b4a163c38b071a2b22144c3d119c903fe3e388a681ab0a8430980d501fd08ce59f8df3064108be484886111da23d4452890311a61f7c44241c3942224ec1be8b0a8383299457740ff8c1a184c20585ee802b0054033c0f5010d009e78984dc802b20fc013801500ce03fc3ea836c82a327b40fa81f913cd03fe2758027002a0db40334027804e00540338151203603fc1b18633053e14ec5288a63090639d40e082de82a3009c00a806706ee0d8c0e1877480bf0b244b28a631fb2287c1784027804e017c00a831108ca1dca013c05f002a019c01386a3203603fc11781fb0faa15042ed863303820542117c067004e03fc80d805f002a18cc14f85410466298c117896484670a7c4ef402780be0ddc013422f8a2a24920bfc17f0fd108ae1598f1283830a7c4b28a630b9105fe595822b1431054614f85150f15029e32589fa80bf22e400ac05f0a8a005202fc0150a7e017c0a885b300be054400a85df060e0c0403385431ba214540bf8bed057a18244f88371058e015c0538e8b203e3e8c0338307002a05442a185150602177c02f817f057a37445f6860913e20b1c02b83ad014d05fe2a18dd102460ac47ef83151d01017e00a81510bbe019c0bf82af00bd054600a813f060e00540a885431acd054600a853f002a177c183830100ce0704683835f1d823cb45fe84d91d1600bc00e82a502a2176a10bcf6f030907061ad831b1d7a005418380670bb614e479781c10b8e09a42df80f1042e0abc15a8bdd030a1bb44bd852a842f00542a183071ae20d4411941c19e5e0d6c00a830100ce085c0e082b51bea312c6f08bfd167e17140c241c1802a150c1838d7106a20af47678271015637fc00681c1045e0a2218dc015060e0c0403384450da2176c29c862f0826137c0188d1885cf27140188418844b0894595427794b2269a0dfc62f1b820b9a02fc5b1189e3a044c0401580be019c2ef801508d61dd200ac899002a0abc03381bf0b6209dc2a3847f189d0b8e102885e84ef00540df85b1055e359403341bf837e005415a82af060e0c0403383510bb618bc1af82e30a2a35c418d81f503f209da18dc39f1bea050c48c8e031906215c0d3815d08fe1c447cb8d1885c7019c18385db0c5e005415785df05c640cc75d875e85c7019c00a83070bb606fc15a82af0a6a1fbc2df8ebd05c6007402a815d001a07c4179d07108410b8e23b85db0c5e07741af820104ef2a9c13683371f7907c65968b2b07a22fa400081f102d230d20dfc1bf00ce3a9c2a3415197ba054401a425d9ea61b920dfc06708ee005415781bf0b26313a0f8cc4307a231120dfc01500ce0abc03883070bb501c62cc87ee802b005429e80150b0206fc00a830100ce173c03885b50a763f8c15e86091b3227c20e0cba91abe345c0f88d52837f019c18385db0f9a0052038c60b0c1a18142ca8925057a1c6c173406f80620e9200ac01500bf177c013c06708ca1dd200ac307037e177c0378515002a009c183806f09421452013c307037e0af418082a3004e183430480670bb6))) (q (q (ReplayFast.packedGroup 6 0x5bc06a817102e605fe01e84ea82e714d40b9817182de03540bf81710a6a00f40f489bb03a61ae418f417f82e205bc06a817f0e721cd20ebc2fd10f105fe06a816f02e205fc04e829b03ae1cac4dd81fd83d2115a0ebc64b159e2be449b89d3160e28fc2918b1482ff26ec0f4870482e705c406a822e82df1c84099c0d5081e04cc0b885bd20ed04ce06a853302e216f42cd84dd0b2e0c5c25b829103de098409940d58e120274152816f02e60abc0ff853d01aa150429b81610705035676980d482e70a94151860d0c1216d41cd83950c2636c4065853d0a6e1f9a0b7c09d0c1e182480a816f02e6320c0b885bd02fe0acc15785d715b2142c6e781fc82ff0a9430485350bae1494729840d066a0c047b0864082e705bc04e86e302e605fc08a82b10822147a0bfc309057d05ce2de860d0b6a0cd429a852482df0274152853302c205bc15782b3190605c42de859709ba0b8c29d84cd0bae118c19585111f3905c6371809c82df0274299860d02de16f4292859709ba175c17185b5066a0e5c231416f8c1a0f040a440a79da60cd40a4409d86b605bc00a809d0a82175c4ef409d82de0d6c0bf82b71bee01640f68aa308320454149870912320f5c10083a703be17ac05383110686075c0b88fb10ea61d5435287250d9a1734131831b0ae63d5c0b989cd013a2b2a18dcafd1cc22b42188c36d03ae0ddc7d887530eaa1c9436685cd04c6051424984711595098e4e4831104c62b220ebc31b15a624fc58f8a1313b202740eb437795e62c8c4d98ad686db262c4d18993028a269a053c9bb014e0d0c46087bd0b560db417e829d0c960ddc2c68fb104721d2c6908d4d0cae123457340a79376192c1be84e505fa029c5078a01028a2832272c64b0c6e1dfc3a6871f0e8e115c7d889d486fb261c4cf898f028a26721bbcafb15d10a4e0b7835b02fe0adc02c801508320a4c2eb820103be17ac29a822f06b605bc15b801502fe01642eb8419052608040ef85eb0a6a07b435d816f08320d6c15b80150bae14d41bb81e98c9621c417e888e82e32c1458e84e515e505be0b8837d083205bc83b85bd03d20d621bec17102de10641ad817f022a0df428f85370821147e2de8a7d13d22a045388a1d14d6178c54144118b7a1c4438d85bd0e2e1c4465f84110522319c04e8c12882316f43ca437d83d210420b8c53502df10640b7840f02e105be2d6841902fe045428f837d0b7a175c56c8cdd185637ac38e87271bc61a9c35b8a7d124605bc50e44b78b7a285c54184b712850df6367837d0bbf10940a4451f8832147a2d6c4190a82147e01985bd0a3d106620c835b0a76277a20cc70908310ae615c893085c70b8c4da44198a7a0d6c0bf8717083214cc2de8dcf11a613742cb88851ca624241488d59182610042d6441982fe164c29986cf0bd6106432390210a762a821adc7290612177c1ad80148e7b1cf439547479222192c4028cb08d731cac22bc6370efe1d340f78ca31f6226521adc35b08ae11a435c835e8e7b07bc6518fb112091ce635d8a2103de13b643f84ed10f91c16382873590e213b4437472b8c9621fa382c6370efe1d743828c9f0c96267c4c389631f762662099ca45123a28c40998a1c8e530c24390c467002916b649a809d15990e0e2eb8ad90a163f3c41283830b5a1e042de871b14ea26d450e8a83028e32ea38dc2f91c9116b62de85ad1a7227a41028a80870707dc1c185bd134e25e44d2899712be25644b389930b1e186c14e8c6319163aba2cbc59712b1146e28d89788ddf086c81881e50bd50d0e1a189a1132e13944c941d38c9626744c381d3131d1b3e2f685e90c0a1472208cffd0dca1b3c20886ee8d93284458d86c914811c462de8cea8ddf031c369c5d708d91b3e7c08e9304991b1e2728aca8d6f16f42d6469584c21af20b8c0330b7a13740b8864f0d9d00ce18786050bd617a420c8647089a40842b4803301ae09322d6c5ad197e1af43278b0b14221d5c58d45ad933626844cb854b0a35165e4cd89a71226265c4af89670f26262a25bc4b7148d146e4cd89931226257c34a8966872f3a4c7e1821b072d118e49a892d126624744a0891b1286118c200861b0e550e5e18b829105720e5c28d829d096e318c36385968a3727e44fe8a091416285c1c484e713c512de588875716450e5e52289e1147a28c45238205080234b218bc95905c726ac4ee89ad122a1d5c4e842b995c6280c57889930eae28da0bfc17f057107f60e48c211a72315c674880d02da0b8c428417f83fa0af429b8c830a6a05fc1848533007a143c18b8709028607b417b84b7072e24b449f894312662f6c49844b786b619445f9815b067e191a1adc35b0da612dc3234397937618dc3bf874d072e3ec43258936872f1ca449743178a660e5c149cf81067a1b4c1af417f812a00ac00d80930182032c284821b038a3674184879f02fe1e6a0fec2b9057a0bdc1848015052607f43888317007a11741bbc91903da0ddc35b4317923214f41bb822e83fb0c2400a82f70e22246418b803d08ba07b41bb81fc862f26ec0f6853d06ee16b469286ef111a23a446b8a3311d60a742c68f5904721d2c36e875b0cae0c5c28d8f468b5b26ec31b877f0e9a1c6c39084730b5a3ec446788ff1122220450388a08e57163c3fc4729927a074c495472191be3ec446d471b8c6e) (ReplayFast.packedGroup 6 0x16415a85bd19d60a843ac90310a1e00f474f822682df30ac5d2849514ed0546068854102e6007c06885410542043427b80d1084e1b9206ac01f0612092a068c01f05422dc406880d5021a1d641568241028e207451184f50a8d051e1508b7100160484487413394d2007a086c9e5003d034600f82a106123f343ac80d51b6609040fd8b710bb60344086834911890436190810d0c8903466d981fb0bb60a847e68759048e394c5b884670a8e034425383e3060d035600f82a1061236cc7e6875903b6093c02c83d70dca41e429d8aa11f8902760ee8f1680d707d40fc82af0f1100ce5758b17163a2bf43178c96803f007c29c80d5003e15140998033103a1f843e1852d0ace0d3c063806a806700cc00f85bd0a8a027409983090a86373c0d588b702fe14b420b8cdf174a319c66e864f080228444d88b1a826714fc00f409d803e0c242a18545006616f429f85cf0356175c6b88515151a027419681fb14ad02761848227013900ce00f80330c561514793840b102e1902019c309003e150c2a28fab12ba14fc377850f007a00cc0a882390b3e3cf42f481fb070206c41fd8227130613aa053c2ff14c101ae2e9846c803f007c75380a700d6007c05387cd03821f8440e8567069e0a2c82585bd064e152431581331856051c0e140a7814e1424053801503a6007a053c01f0c56029c2de8e4b02de22940a3c5bd1b9e0c240d3814683d327d42dd40a7803e18ac2058f27014e0a2c7fe840e838307a429a81c083d33eac28485bd0f81070600f853b038220743f0856700d60c241a783bd018e150479641d7934229f458e81ef05221a520e0c01f038200540e9c4690ee907062a0801f0a76072418484770c56069c05385bd05ce373c0b781470381072e0f385ba83832874518891d147a291c0db8606828f31bc0e481d7194a051c66c40a78c560c3c20581c11e4d02764d2895f12ce269c4c9899b04ee256430e858f08e61fe200fc01f013a20743f081af0382029c1a741c1818e0a2c494843504d905c629e86290b32207479785330fc20dfc46a409d803e01ac04e412d844e0abc324409d813a007c314851d2096173c0968c2b0ba616f453b8ad9001a0e345d287e30b1a20c43a5860108e21b742fe8a09139a318c538412d8fc22074314851d209616f42e783270a92155c0e0851b025a174c57b800d02e2072c0f782911f6209843a98a3b146e1c945d741cb93920e34211417194d60ee4418412d954a224a04ec01f00d6007c3f0881d035e0d3c06d853b151101ae2e98014803f029c00f809d00d6072c09685bd20b104b6035809d003e072c2de81d30a6e05bc096890302660a740b8412d80d6027400f81cb0b7a074c29b816f025a0454327851e83a716f40b981d305360ca42e38a6b14be29f453883391505074e51d8a471486290451b83391461072e2de81d30a7a14cc1298af703d212dc0b981cb0402278448d89fd1416051c5338c94840316340e9820105060a74131876315021b842e44283871e16345228a3b147a08146858c9914b61d2c256878c84c70a742c782d90ec61b6439b85f514ea1f4c4914201946224b456a8a5f0eae2b320f4c5bd134e26944af8967122625e44cd858f053a051c3b04173861228d200fc0a700d614d429d8173003e07a40e5c201148506ae10d882520a905ce04e85bd014f142400a80a708d215e41af401f8f42072c1cc81fb003e0c24318409d80d602740b985331f5606ac1318283064e029c149813320b20a6e0e9829d14ee0a6c2f782a505720e3c2ca858b1a161d2c36b82cd0546169a15cc6c715a10a960e9829d053617bc63384f30bfe1b64250829d0b160b3442282a388e20bea14dc9a5132e264c1a184e913150a4e0358fab02e60a0c053809d0356098c2998358814f029c00a42838c86191c3028fee84c707ec2c986e50bae304400f82391e9505ce0b9809d00d6151c20781fb0bbe1b92129c2b914d508e630686090816090c2f5417382e607f623385da82e701ac0fd814904d6090c0b983ef002905ce0b98609081505ce0fd8f3c82e305cc66e81fd03a605c20b9c1d312be05cc4cd4201961a268c49f8b1f14261d5c53f416f82de290204ec5350139034600582b703ea0a0a04ec06b013a14ec068890301aa07a6099816f20a605bc0e9829d19ba05cc0f481fd924624cc4a0847505a217d20f4c1d302de33740b8c64f150205c453841d7836e22da0b9c9a5132e244c0b8c58b102905be53e8b0b134224ec0a386c882671af450e40d18266035429d89c702de192c17e89bb02e21ac414e80d10c9a29e44908a6d0b16081423a8603103e197c25782ce82e30bf431b877f0efa1b7c36b86b102e205cc53c8a6d0b1628920b9c6590bea051c49c417194e617d4584416f8c9619344b9413380d6027429d8a7701ab00542848813014f0cf419f88c4813b0e640fd801f0612029c15b406b813a0354099850702de05c437185410a6e05cc03541d383a6282430d8a1483a7187430f8b0280d70a8c129860f0c124054152850f007a240c4848877110a07bc0e982af123201ac11341d399fe342411c8a45040a27820b9c09d01aa05bc0b886e3137615043078609202a0a6c287803d02e641b418f81fd03ae26ec69c86370dda1dfc56e87711156276a0b9c03d13760bdc31b877f0e9a41b439e831e82e3)) (q (ReplayFast.packedGroup 6 0x25e1268dd9012e0bd2053c5930666052204bc0d70f2101b63e4864d0a4900f6015802d0b4500ce00f809719de007c80d862d053e029c30581570066046c6f782bd0a7a07240df85410a6e00f409b81a700da0d2c3168f9305ea0d3406a80a90e9d046e019801f0c5a0d2c29e811b0066029c0b081bd01a224640a18537091106f62a0803282c3007c053860b00660d2c316829f0a8205847c982ab0a6e04dc0de81bf8c5a0bac0d682d7182d06f61a5862d05ea0d3448f4161814e182c04b8033003e055c29e85410bae406c41985b5070a3f4c08982d5182e15245f38d71120e231c47084b511d904de014802d091100ce053860b003e18b414f80331bde01b63f082d500d7207460485d3059500ce053860b003e18b414f80331bde0af403681370a8e1f54035413783ea07e43ea82a680db007c14f80331e9607f2019c01f203605fc0368137014e182c04b85eb007a0d6482b8032826f01b40bf801f2036055c053860b012e18b414f847908fa0d2c2f580d103da320c7c982ab05ee1bac0b081c90ca204dc637410b89da2212036c17f003e406c053806d021606f40d5c7fd0f81042e00f834b02fe029c305829f0c5a01b447284852036055c04b8e9318ea16d410c805102250356328907480db05fc2a3801f203605fc0ab80a7012e11ec23e8ffd0bae08dc0368133081901b608585d7010a169400f901b05820354324806c82ff15dc78a801e82af029c0ab84990a1d055e00f862d02ad00de305829f055600dc10c4155845e04de4b4864b0c9a1c6430a845712e5030e1a6813705e9029e00f80c3014e18b429e834b023720743f0834d0a6e033a053c0c3014e103a089c03d039219244068155199a336c12c8ce08187030c00f829f0c5a184480d811b01a2044c0bf81c9007a20743f081ab1bde07e42488bf30cce024c0d8c6510f3506ae00f811b0fc20d3405380c301a2044c0bf803d20360724641814302b61944179417f823615dc40e4159803605c2089c29f1ed233546f785350a7612a402e8112819f053c2b480cf0e9d046e053801f053e18b404b815901a2046c2a38173013a00b42ed890d0c8505ce1c585ec8237007c31680d103ba030c053829f0c22025c80d853509520dd408d85a282b3029c00f829f0c5a184404b901b0a6615740688159013a00b41a5855b02e311ac06e4159803e046e1a5811a8187007c31680c30a1e055e2ba864082ab25243268958829f03146a740d5803e1db441940c38a76007c316829f01a2077429a8def0186002c06a8f69022718b440e864302260d346d8856881ab029c06a411b8b3e046c2f640c38a6a034429d8513014e174c00f862d12320a7c061809c80db07244068c47199a335c0368cda828f3e9c321406d84fa011c03641338ffa1492053c01f053e18b430885b10579025e00f8d85003e0a7c15e81db0c5a16ec053801f053e0af40fc81db012e04cc243814702e215c20a3c0a70486007c14f8f4b012e18b40a2c643069a0542099c0a70486007c14f82bd03f23d2c6f780970c5a184419785e70f7e04cc1a98150826718b4089c643034e044a06ac3f70bb5029e00f862d053e029c45f834519fa3f4417a82070b3227fc13c40a79666007c316829f014e182c06881db1f02376406b821c81a3007c80d8f208187007c316840f061d029e316904116f9007e00f80c305420514053817b0645029e09980c3003e2dc405382410c5605140918245042a0a84119879d1e26138408f81250ab218640a788c48187029c315801f0542035423f855f1a1e030c191815905422dc41848b3f1b663f342708f1308a1030e00f80a70c5603542af8d0f08fe030c0688245048e0a843088b71061236cc7e681fb0466138478988bd145e027206ac01f0542051c42380d4828f051400f80c30482091412380d1014e18ac1508b71046627dc296820f01ba37240528309042a36cc0fd81550ba6051c28a81be82ab20f404e84a3004d051600f8fcd028a029a061c0a70c56007c1508b710266211c19183091b663f3402c87590206030c23c89008267029c315801f026605160aa830882670a845b88db31f9a01640ed821507ae184448085930ef504366c48bef09b503563ac89e481a3392c053c01f014e161400f80a7066e0d7c6308aa881771cd443b40b383e62e141108b94814f02ec29c80bb0a6e0354086801f016616f405382a106123f3406886290ba628b456c850b058e373c6b440d1803e029c05d80d10bb5043629980ba81ab14d405d40d182ae2dc446283470f5e149c32340b3803e02ec0ab80a7026626bc5b885330f720d1c0a886290ba61cea053c01f017604cc0fd80a70a6a0c2450d40a7817614dc00f82a116e202ec0998ffd03fe07dc29a8533116a07ec4d780b30f721b9418e902f13ca0ad4287803d01a2373c053898281a3072469c8ce9184235dc6b78cc102d216e442f40bb803e0a840688f3d03da03540868173017616f42a285431ca60c24287803d1b9e35cc7e6817f022a234c484814511c105fe5698b0d08022c8205dc0bb003d05ce08680d5003e034405582a1029e2dc43dc8571068e054646285da821b14fc06840d5803e0a840688f3d03f6151429f85431fca1b942eb85b309be2b6428589e5056a2a345f38dcf0fda231a068c10d003e034429e854102a20a843ac80d514d2) (ReplayFast.packedGroup 6 0x32c0354071803e00b400585390c5a0a7c29f834b1f26249c0a4806d869a033c3204037856a07dc0fd862d053e249c4808331004600da035c0930182073429540378f2200da019c01f0c5a1f6c016801f0c5a00cc1a58144806718b40fd81f7092e3ff2016c01f00160a7c15e802d02f633f2016c00b003e0a7c15e8a570016007c14f82bd022a20a4351817f005a151403580330a72006c615847319b900ce0058545003e0a7c15e8123023e20a4351862d0066203c18a406b803e002c2a2817f053e0af408a88290d4601ac0368589074a192c38c8c2b0c9a1b9c52e406d803e0a7c316861108de002c2a2802d00d605fc15e811510521a8c32587190c9a26240b7406b803e18b4005854502fe0a7c15e8123023e20a435180330ffa0c52019c5d71c0216d2016c00b003e18b42a28539061d006e53b84f302dd002e00f862d053e00cc005834519fa33bc3f08c171f36157c445400b8066007c316829f0036002c3f082d500d601b415b81f9005a17044b2406d8036007c019800b107e2ccc825806b0f9a0a7c2e085d3103235c404b406b803e006c00587e105aa37ba016c5c11031002e019801f053e006c1d4800b005a07d40fc87cd103a174c03582b5191a04e453180350a820304796406b801600b40fd80330036174c006804f103a2fcc00f805f0abe20fc3e681c903f207d414f83a90c5a01ac049806d1ae214540d8406d812607242a08a290b7e0eb2016c00b0066007c00d862d107e1f943e6881d0392157c02f85d302be182c2c8804f1d6e015402c805d005a35c428a8be70c2d00b600681c910762dac0f88c708017002c016801f00360a7c03685d3184e007c019881d00be182c3e687e1053e00346b885150fee0d440388e510b863782038c6b50fd901b6005801f003600cc41987cd103a1f8416b85d30a2a017c2df8de080bf1fec2648c4a8017007c00d8033053e20642ce805f00161f3c137890e80bf007c35180330a76006c14f88190b3a01c41d480d1117a3ebc2a08132805b173c00dc01f003600b46f88b7c805b007c016801b06961ed410c402d803600cc00f862d053e20640f28146803700cc00f862d053e00b41a5801b056a0bc453188190a82077c054825500be0834136405f83be016475c401b805a01b41648aa100be007c019862d053e035441e85a300361fec05d815881ab00b4036801f006603542eb84610a2a3c1c550862d023616d43438e511e4d0356016806d1542017c019801f0fca3d54296841502ae3eb42a340a7901a0a12036c05f0066007c3168477039609ac02f801f00660a7c40c806d007a029c05dc90d0bb5029e793803280db007c35180330a76017c29a802d024e048414f88190a82035202fc01f00660d2c3f2802d0c5a0a7c1828fab00be029c0a8405f853e20642d088bc805b00cc00f829f2036017c03682bd03f207d408587e50696044c05d854702aa00b448f4155835601aa089cea70a2a11742a3406b806a01ac154410b80da007c14f8f4b1bde00cc3168eff0ab20b5c296815509b23c4c23383c480db017c00f901b01a2042c036815702262f9c48188b70c9e075c44241598c5a382c23282f48227007c01980bb02ae406c1a58f8103da18b42f6864107fe15245f38903120e05647ac406d8066007c3f2810b0176057c068901b00be01b406081c51c961f04049884102261942085c01f069603447c081ed0066017c316829f021624640aa8161013a12e432041618066007c80d862d06c614dc2f685eb0c820ffc2c4854917ce240c2d48159985633743a584730cc1042e02f810b02af392c01941558a06176a089c5d71ae1042e2eb8514817718b42af87a312c237ba036c29f124e01ac16d405f8066007c316829f103214d423b805f1e960af40ef806b00da20ec1ba87510ebe3ea404e406d89fe176a035c62d0d2604e40af834d05e9017e01984770a6a007c14f88190c5a1f940af869301a2017c48c809d0a820d8a02fc52d0a76007c2a0854d0fba249a019c01f0c5a00cc14f88bf068a33f47e882f518322cd481f40338066007c316829f00d6016415a805f056a01641a5862d053e04847da85631f2607641a68535103a13546d8853b0ad101ae00f834b00660a7c03682c900d6086408587e0812f173c2e9839d001901ae036801f069618b414f80bb012e01ac2cc832f022600cc00f86a30a1e174c0aa41459f56051204bc09700663b3c138411383d209aa04bc0bb006601b4164801f0c5a0a7c04b811308ba007c351850f02aa00ca089c01f053e18b4019806d0592025c05d815702b200cc287801f0d4618b441e804d022505660b9830e82af01b405d801f053e18b401982c9012e1a8c28785d702ab1fdc089411b8b5e0cca05dc01f0c5a156c1a5855d00da00cc0ac8129005205c2036c541003e0a7c05d87e10216007c05d87e1053e00cc31680a90a6a049c09086a300d60e1c0ab806c817700cc00f862d069602ec10c849f0f09042e16a82b68177007c14f862d006602a429a81210d4614ec0a48157023608dc05d810b0bae1ce453b90570c79046e00f862d00660a7c05481211f6a05240ab853b05ee14d4351811b02a9055e135849f03ce3ef20a4c62d0e46305a08dc01f053e18b40548535024e0484351849f094e184410880d582660c52054c12702423eac3df849f0c21)))) (q (q (ReplayFast.packedGroup 6 0x15f45c04043813a34cc693827b01ea2e0403180f1180e00e404580f719a2037c1ea8c3f0cc6010c69d8443031e1d22021c0df01ea03c460380f719a202746998b8100720f5461f80430cd21abc33286711c7a018c69380c9018e028c6598169031229341e580a1013e06e45ae8d371a42107412b835708820dfc7c08d311a6a0c641bc836e814719943388663013a34cc693827b01ea2e0403180f1180e00e404580f719a2037c0698a4b0e9234c40c58c7b0212028c20f8d370a5e400c0b181650796043618e8d208147028c050825b02ca3e1c69040d381be03d40788c0701ee334404e8d330086199433880c9018a031c0608441087a34d469b8379106a14bc20e845308be20ac0a78f531b76312426485bf1af21142021c66b0daa19943388e3d1a4e09ec5c08063012e33e406980431cfa097c624841f02ca05a414a8d37196606cc0818b5d169e110c69d409d9a4e09ec07a8b8100c603c46038039011603dc66880df013a34d4220810d1a720f4c61f86630cca19ac52587490ce21b54698818f0312062c69d8cb318f6045467c8e7d04be06cc04b8294822b04240608ef91fa218cc17081150ebd043604e8d350882349c13d80f51702018c0788c07011603dc66880df07da052433d867102a2017401c85b3021a246412b80a316a2107462484a5026505460458b810072025c529414981ee33440c78189031634ec0a3ccb305a631ea089c4c118f504361d182e9083a20ac624409d9a4e09ec07a8b8101e2301c01c808b01ee334406f80c901820f641b8903b1b7612ac0868b27098a12ec69d8c7b0886063c529865d012e03e40ee809c821b40ec25583d901920dc46dd8d991a4e09ec07a8b8101e2301c01c808b01ee33440868ecd18f6044c21e8d37084a364c0958517196620b42e78cc31891044e0c584ab06e2037c0608a530cba025c07c81130139043607a8b8101ee334469c84ab1a4e09ec03180f1180e022c06f80c51a7615bc221818f1d623c8c0b281690a2e0434659414591b206dc42c413b8c4232247768642827308d4651413781ce3ac2099c5b3073d04ae2979020811f023c77941278606033a092c0b30019048e2d2800c82432a5403c411f80d2024421c8e3681ab013c06a4097812e2d52055c0ab04a1019e033811b8bb2002a033c00b0baa0f5c08f853f00b200740ed8067049a036c40d4067836a15147e685d11d823cb475e80670276046a08fc3d700b206d402a80c701ee3d347c081850496174418e8f2700cd046e31d84d8822b132c26981dc8227133c26481dc821f031c062834e8217175400640f38d1a1bf4259843f185a2cea06bc1a103462e72068c5d9019f005418485d100cd029e4b6897512d625dc48b897080cf005418480670a8a14fc29c80a680cf0054184863b00ce14d400a83090a8214ec079406780ce0abc06880150612033c02e86391dad033e033804f104a034400a80d703920c940068bf911e6033c4068a55153a2ea45d88bb9071a16e446e40cf99da33c41e88b6c814f033c644406780ce00541848541014e14d4079c0cf0c721902053c53b00cf005418480670a8a029c31c85390c82033e0a78f2c814f14fc033c067014e005418480d70a1a0c9400a81c917da1ed415e821b0c1203cc5fc8537021e04b421a80ce81e7151c1b08ebd08da087c39940a781a200543fb835115420b241e3821b01ae0724192850d1d9e192405340d7802a0c2431c85770c8103563fb8e15010e2fb415e80c501e614e410b406f803a01ba068c0150baa0c22067c86b10de21d43b5884c819721a432788708187193c44740bb9a6a10fc69d40b38baa002a011c29f0c4e008c6f7812101763c1a000c0010ca20f3c596409d80ba00d2011c29f013a37bc01181f51e0d027614f80b3013a0aec0a180bb9f6a37c47c982ef01ae04f2059c29f1e0e37bc091811f1cf23ed2054c4f111510276164802380463e9c4058fb480470bbc17680230f21025e04b8a9710122dba04bc22d044608c45bf4071871a0ec430d87f31bbd01b6515812a80d70a7c3dd405f8626002a01ecc0d001500de0f980b316f100ce3b38678805b18ac502401f8c6a002a00dc1990979002e0058539003605fc00f883f0355006e00d800b003e0a7c01683a9103a00cc162879d0426017a019c01b005a207429687e1003e0a7c1d4800b0a8605fc6f782d705aa017c2e9860b0a2a36d41aa402d803e05fc00d862d06961f8440e834d019d006e00f801b068a3c9c45f401b80161514019802d003e002c316803d003607d42dd818304d9006e01e800b024a007c316829f006e00b41a58f93056a0bb419d8123022a00cc29f8eb708de0efc00d4037803e00b401e82b50016047c29f8037003e0304316829f005a0d2c7c98fb50a5a1b4a01ec01f005a0d2c7c9829f00da00f4014809702a100f600f800b005a01ac316803303ea07e42a1853900da406c29f834b1f260a7c2ed80710fca1eb401e860b0552024c0608d48807b184401e88c480e318b40a480710c2204dc4864071807a2432035c00b0a8614e4036801f203600b4019853f069618b414f8919013a12243f2806b02a101b600f802d00e201b42d88eb4812f18b4061406d8016007c316802d0a7e01c429c8def06963e4c14f85b105ba01b417a4071801614e401681fb003e406c019853f00e2) (q (ReplayFast.packedGroup 6 0x34d403f8d33007233440268b81007e007c02d404d809a1a4207ac06f000e0ebc29d8059825201646d94045807e30fa021c0070a76010c003814d1a7201fc69983cf08b60492021c14d1a7201fc69983cf00de00e40f18c07008634dc20f804518f614145c08a4d0afa055c33184ab095a1bc47f68d3b0b9633440d680f4808b010c69b803900de078c603807f1a66053469c83cf096205440b04043807201bc0f18c070756053469c80070ad6010c63d84b102b202ec2bf8cd1008a408c65940458cfa106a021c14d1a7201fc69983cf00de001c2828b810afa198c37e85531a7615fc0d6900319a2010c0224159829a34e403f8d33079e001c2b584b11dca1c0c3978101803e13f203fc0070a66056469a807f02010566003853d094e0dc41ee8fde80ff00e40b0806f00724184603814d1a72001c0ab84ad00fd053e2be8c070a7a078a0a6c581000d04be6ca8b8082473484081c3cb1a4d04066c98d36818b34f413d8d26808b32cc2718045000e15ac1ea800f149a15f420e8d370cd21114357841b19a215fc7488fed0c661b4429984df09ad01fe2bb8d3a80df14fc003402986ce0f3c1d984411a79003e2be80e11df5001e003816500520f340078c0707f62e04693877704ae097c12d8cf900ce3482007c183000f001c01c800f0852078a007c03902c2301c0628d3300520f342be86630dfa0fdc1f18d391a6a34f4220806f1829001e014816f0072001c03f8b81018a34cc69b836900520f341f18d350872003c603857d083e054433184ab095a1bc469d8403089206b4385400f9a6e00a41f18d35087203146998039000e01fc5c0803f00c602441e68093001e05940be817919a232cc0738c3f04ca06243318d3b0e9211240d680ff84e60372007c053001e073c003cd37018a34cc01483cd007231ec1fb83e307f634e469a8b81096200fc07f81512012301c381870703c636dc336841d07d630fc3748cb319a2145c0ce800681ff0314699803f00520f340b28a4d180e05f40bc8cd119661ea461f40c587de00a2009c6fd0d1a0ecc009812e80df12ac0b4402f97020134091402980de003c017850d095600a469980391fc22e0401f80c51a6a053c33186fd1dca402421b8d37084e11b2062c50d1fc2111c43580c50566025a037c06f19a200e47f080290f4e1dcc760406f80723f840378029001e040407f87a70ba22a8478740ff8202005407f8854820300bc1058b8101ce060c0148d33005e082c5c0803f02ca00e460380c9014219cc71e857d0f4e151476040c98072107420f8ebd1de21dbc69b406f805e003c28a402f9a72003c6b88f9f005d016e2b78731187d00be69c800f064900ae20e8ec0805300ac0078029064a34e2015c029001e1432014c00f005200ac1cf85d50a2900ae015800f00b631b2016c0c90bb500a625580291a6a34e40168b8100de00ba06dc1cf18f501be2198425180e055c69b402f805234d41e9800f00723f7c1b98d3702ae4024603870304123cec3578cd102ca2d7c7968d3a805b016c01c8082805700a40078107020201bc015802f124a00b2017c02b001e01bc28a86250b5e35e2015c00f005234d402d802b0a1a34e2015c039024a0f4c0ac402980b6003c73d8371074210740818cb3005225fc01780f9020a040463d802b0b222f746bc862315b2238a015c19106e23d4c1e383c51f46097469b84ab01b610dc69d83eb0a321a3c34d870d029a101c18582550f4900a6007805b06e239ec0b8802b0052173c6004171801e016c73d83710ca9040e007805b1cf6025408183710caa25fa0b4c4ad096234ec4be8c7a82c338cc5c0400f807215042538d33001e3b042368f2d02c214b4644851282c334d469c83cf0249003e25381691a6e05841fb85350a82122c0074161879a34cc1b4848b09563b3c6038045083e0e4437986fb0dfa19b4804857d1a6a0f945c0400f9a720f3469b83fb07c62e0469a8161087234ec2248da50ad225f4668818718f6039c69384b11a7a09ec00741698a8200e4222846d02d205be1fb8d3882d3150401c844508da129c29a841309be00c469a8169095612c42568c7b212234ea0b4cecf180e34d41e68d3307f62e0469e857d0882198c37e8c1482c30dac256827f02ae33441048c0682b3020c5c0403399f22e04693809704be00ca0abc3d302a105561e984b102a3381c2be414f80f205260748d26824700e46ce41159a720ff4043c039010d010e0b68043189103d60b48517041e32ca06fc123072503262d98096818b0f9c26184bb1111030671e857c814705b470b8fea813b3f4c699404382ca05a465981030d6500e669e80f5170203c4603803901be027402187a700f2010c69a8441018234ec693827b01ea2e0403180f1180e022c07b8cd101be198c0518749031232ca021c0431a72030469d809d1a66349c13d80f1180e032406284bf07c23d8c1e182991b5e16dc1b285171a6e10f420f840301a7399c38940c19a4e09ec07a8b8100c603c46038039011603dc66880df0886063c33d87490ce21aa452980c1189205b45a882910371030607b8cd1031e03c4603808b01ea2e0422180df1a4e09ec0218d39013a018c5ae8e3d07ee034c3d381510182016408a8c7b029212ac25d84c30cba077407c822b006905267fd8bf906f60acc2e14115819203142628eda81a7) (ReplayFast.packedGroup 6 0x1542098dd7170233e428b85dd00c60f542fd8cd100f609cc1218d2103aa08f4362801706ce061469a4005885634cc0148c07007202b40b2800503023342002c007189234e40188cb301fa3ab43448005035a016a018c529007200a460380311a7610a42228d39000e31247ff8bf509be104c0bb8d331a6a0d94668848f079e09fa018c4290a5e06a4095807d006200842cf86db0ffe02ba014cd39000e312401c804100523344071816d013e34ec222806f196614bc0d48d930ede34cc247807f18f603ec6888b430ad6107403b862b051901fe297844501ea058c20b82490ad901be0148cd1013e34ec0038c4902da34e407e818900b606b400286891d5a01fc69986ab1b261a6c42140058d5a0012014cd39000e31240148b8101c2021c69a83d30afa0264659816b047e041c0378d32813300a45c08d39010e34d41e9857d0cd21cbc1ff81931a76001c624852f1b26369469984ab091e13ea043c3ff0052064c69d8039170234e40438cb3013215fc03b85650be1021e1bc80e1000e31240b5823f02d2053469940298052020e1f280868053039469a8d3907f6014463d84b1000e31241e7819b0051014669c8007189200e40cf8083003a014409e8d331076201a0cdc48f20c61c0a04fc3ff0326001c62480411a7200e4071818f02da15bc76c81bb083a027c3568d330e02154c69a83e50769064e5c080e10111060e0c184de830b00e41f184290769060e299846c82ff3854603417d80720edc2148059180d05ee1f083e5011334dc0038c49170200ec01c84450112109c23683cd00f2198c37e83ef007234e4699855304d234d20bcc3d502eb123c45d40899702025c2b58d39000e312401d8d3307aa123c03c86630cd21bf4397855309f234d4255808881d3001c624803b088a111c69b8d3507a612b47038078812f2e040ba8cf90072118469380971a7a03a413d81e10cd61b543298297180e095c4c8417587de00e42d9845902e710c4236853b073d05c61b987d109bd05a60038c49008215f4007841d09be04ac28b8107196504c67b1844f026215a20b0c3db1b5d056e0038c49095613148358c7a82b32e0467c8d27012e080a0abc3f30956001c6248157029a3d142628d3b18f606646628db70cd215f41fa8b8082af11140a7c425009a0c34668414d879a10947a984df0a6a173c1cf4107800e31240b580fd0cc6199434c8671020e052a094c007189232cc0b58b8101c234cc11f8d39088a048e1fb830c820f001c624816b007206540c98d3b1a621134298812281eb15145f7407380723b047968ff4807f001c624842901b6301c33986750ce2022c0718e290d5e01cc659803f168e426463d84ab1fd501ce0718007189205b40c48ec7083500fe0038c49007e06a42978299095613047f58c7a807f34d40348007189200e469d80bb031e00fc33d8cc504e631ec0d2876e809b34d4222803901ea01cc5c083f9200211b469d804d020b301c080c53f0aa901ce07a8d35088a001c624803900e6039c08086630cd21bf4357810502ca05b460380ad1ffe13bc3cc80210a5e34cc3d384151a7602ec1b380f3076631ec25581a51e563d943b782470d7d04162228039020a0fdc23641058ad615ec0dd818f1a7504060738007189200ec039813500f21e9c1b98d9316c2025a07ac007189232cc07e8167031203d45c0803b01ce040435686ab1c7a1a6c03c814b00de1e9a080c0f51702039c0038c49196606240b38e5481eb111401c83f91afd01fe0038c4902ce03f469c807f1d5a2e04072c09f1a65036e0038c49083a10a44158c06800b349c0038c4901fa062434e814b0a2e00e43b78d3d01d6014c0dd8d310516036c69c80051a6a0de41f08dc31ee6166478740058312023403484410009036e2b58d931a66001c62480fd088a016c756856f0d0a34ec37e85691b7e12ac69a84411829027e1b9805107e2208a03fc0071892016c0738b5f047e34ec69990071b2634d428b83d30bf5016e0c48007189203f463d805b1702039c268823f0d3a34cc0a5806f8a2e364a02dc00718f6312407e8d951a663ab4342868d194e0fac69a84ab2131014e0758e76809b11142b58099000e312401c8041009a33442c3819d003209cc02980b5033606646988c7b051604246908d2704b6016c04f816502b60d04745405b9a4234e4339866f0e021b042a98d3306e6364c68684250a6a17747fe8f67187633e2029cd390116014c02cc0e51a4d014e256843f00d238dc79187010a2e154c6c98d32809b022c21f8069000e312401c818f01c605b475881bb04e61ab43b78e29034a31ec2598cc48087154c7278eac807f12ac2598fd118f500be1f48eda800f001c01f853b005e31ec03f8d33029a34e4037850517020f54026403f808634d4223802f18f601fc699814d1a7201bc003856b0cd21cbc01f8053078612ac29d850517020f54080405380de001c29d8021005e036a01fc04307c634d2017c0431a6a00bc0188105020e111c1b7402f80fe34cc0a68d39007200bc1e683d51fc22e02017c03f196601640178cd100fe34cc03780070ad600e402286690d5e106c603805303c615040944059800e01642bf8d3a80b300fc659814d1a7200e43a18db70cd20584026c06f000e00e40a7403f80de00fc0ba8f1d0a6a016201fc0f51a76053469c84af0086))) (q (q (ReplayFast.packedGroup 6 0xa40168c7b00623fac7148db70d5a19a402a80b7037236545c0805b02690156001802d18f600c40038c4901f6001469b843b012219746934031895612cc02a402d80620f3401480051a6e000c21d818f0122001c6248d951702018c01d80e700de32cc04a81a500fa34e403b807b1a6a145c1b58bef02c601fc5298137023e152c38083bb0b6e00b42ea813e80ff34f41438281021a34c203ec0e700c6001469b80030876063c04880390ade03a407f813680f700c46ca8b8101ce018c0028d37000610ec0c7809100ee34d403d83b1018a390c3a285f91a7901ee06280051a6e36545c080e700c6000c21d818f0122153a03bc4c5207501be5c080e7000e31240318029000a34dc001843b031e024428c87690aa21a7c34c80bf0d5206e402dc28f1a4d015681d8d34806300a402a8cb3012a00c40d2812f000a34dc001843b031e001c624803900c600ec07380790cc619a437e86f100c21abc13981bb01ba111c69e8d3506d6402481c854b0be61022018c003000e312463d8d95170200ec07380790cc61a34079803080ab000c0028d37000e312428c85fb025d00c67f58d35095640ea014c007189205940b684ef180d000e0028d37000610f469e4019800e312469c848f000a34dc63d80fb0f8a00260298c06800734f40018d31031a001469b8091000e312414380091a6600a4603804101c60064097806300a900660038c490052301c0b680e3001234cc0018d31050e063400c8d391a76001469b8091079a00c45c0806307a638dc69a84d11d9a31ea018c3cd00120272014c0091a66006469c803100b600a45c0405b80720f4c69a84ef086614fc24d4031800634c4143818d000a34dc0488007189200c45c080630076039c02acdf9187d00c60048d331a7600e4224843307e215dc2364009800634c4143818d003234e40028d370122001c624848f00222e040188065001201a463d8d3500a6301c0148055083a15542a183e5102101560028d3706d2001c624804907221bcc37c86f10d16100c08c851702ca059c5f78cb280a7107c5a14031800a34dc04880191a72000c698818d050e00445c08007189200c40148c0701c6107c022d0670cf500c60028d370122006469c80031a6206341438011170200c4071817e8063001469b8091031a0a1c0088b8106d2001c624848f009238dc7a086f70d520e4420e841f180e15540b280531a4d004603183d501ce37e40224003803234e469d80051a6e001c6248039035e11242908d21002234cc024848f06d2000c5c0806307aa039c02286630cca38f437886f50722107c60380931a7a023c3c381890316145c6598c7b02c604241a08ef8800734f40088d3b035e00e42248521000a34dc69085e11a66001c62480391a4e0fec7178cf903aa3d9c33b86cb180e1c54001841d020211b2008c12f1a7606bc01c84490a42348400c8d39000a34dc04880071892039c00883d31a6a34f481d9007050212ac7238c7a8023001c624803b1a7606bc01c84490a42348461f86650ce20044603816d020500463328e090cc61b040038c49007606bc01c84490a4234840028d371d2e13bc12b81651a7a1ec4008811680530f343e2401980aa34ec1fb80051a6e006469a843900d202440038c49007211242bd846d083a016c3d380311a4e34f4075827b005219ea02dcd3b08920fdc2bd803918b501561fb8124809b038c0738c07007f1f145c040318312062c0a340298ce220ac012c7c5180d006601c84bf089e15ec1f0846d0a6e04c2007c5d10a150016002800f07c200c47a28d3a801f0094603801919a2001c624816d005234cc0248005009a107401f8b810f4e003a018c01919a2063c0128c07000e312422280e3000a00e41f08055095613140ad8c7b0d1e028c338856b01b611b2012c42f003233440028039088a01341f081828033001400c8c07088a10a40914019800a3c6c01284ab0136022c0028007189200e45c080e1006205ac659805b089612fc26280191a7631ec13980fb0332389c2218d3c80b72e0425580291a6600140038c491a6a1e9c09086630dfa1a3477280bd017633140894031970203840038c49005234cc02480050b0e00c43d3800f07ee0322018c025000e31240148d330092001426384bf083a34ec0508f3502b5009601480051e3600941e68daf0f4d00960038005005231240128cb302d63c6c5c08d330092003c20e8128804b022c0028007189200c463d80fb004a34ec0cc868104e6015469a80bb096601647134055800a0ffc6d7817d02f5010e59d84b30d2e1c1c772403182122d22014c0050052301c0ab8161088a0fb40a74029800a0fcc02b8039085a02b41b98543074100160148c0700aa012c02180051a6610b41ef8170800b016c0b2804306f2112c0188cb3000a34ec0ca8007189203f40148c071a723ab434286990296145c214841280b700a46038055009600e402d40438052301c02a804b0072010c02dc4290159010e0028d3b1a7234d402a8007189200c465980fd02ca010c0724055800a34ec1ff8b8102920222002c005005210bc6034005889a001c6248031196603f40148c071a7200e42158d33000a02c405780ed02ca00845c08ead047e104c34280b50a2e3b2a002c007189210ac6998049089a00c465980fd011a00a46038d390072095c00280210096) (ReplayFast.packedGroup 6 0x460038c490076004c0b28011000a34dc69a836b000633440a880b9180e38240bb8eeb1965004e0048013000633440cf80071d51004e0018cd1002615fc01c8009033e1f5c0e2401380063344004819f0072071a008c4ab0006334400480071d462d22004cd3518f6004400484b1022900260088009000e312463d80051a6e34d40018cd100324024009868f0e1a19c42e58517002e34ec28c8cb3003605940bb8c0700820164050401b800633440ce83cd0102057200bcd35000a34dc1b5843918f6002400c80130d1e1c342028e0920120f340088007189203ec01c87a50cfe33e4023801b1d0e005a00dc00319a200e41ae84490a61005e0018e8519a1004e0028d371a6a31ec004801920120f341b584390022001c62480fb00d2000c66880910072331459d83eb20be061c69d8cb31a6219fc67c804700261014387801703a207546908531063a3d742b0815f030209c2009c0050bba004a00cc007189203ec0028d3706d610e437f87030e1a36dc2028b3b07d6417c2ee8d3b196634c4009c7a502a60c7431f81ca802331ec69a80051a6e001c6248b810076004400c8013201100660088019000e31245c0800918f603ec0028d371a6a0dac21c8091079a34f400d8d3b03322cec34786970e1a1c1c20283bb0be600760a48e268037000c66880390862006a008c0191702002463d80051a6e34d421c800319a212ac25984b11a7634e400883b11b4a145c06285cb01a634f2008cd35000633440028d371b4a004428b84330b96301c060870e8033001c6248b810076002463d80fb000a34dc69a836b0872000c6688d330f4e010c00c8d3b095612c469c8da50a2e172c38786f7072616941fb800c8023000c668803907ee006a004c007189231ec07d80051a6e34d421c800319a200e420e80091a66107c603801117021e9c0218d3b00360064258816e8033012477280138e061c1c6db866d105e3312008c007189203ec0028d370872000c668804b0aaa03bc6d48165196634e40c883cf09623ab40098684801331ec20e8d350006334401c8009180e00645c083f1003634ec0cc80590021006e2bf8f2c8023000c66880191702367c69c84b1000e312407d80051a6e10e404880108033001469b801902aa34e200cc0e1000e312407d80051a6e10e40018cd1012200e41f685871e5a01cc69d8199002303147134009800633440c084ee8007000c0c780051a6e001c62480291a660124062801100120f341fc83e1170234d407380791c7a047a004c011018a00a46998003031e001469b800718920074004801b180e038c20f882b003219cc33786710a9638a403080251fd6018c69a8c7b1702111c0ad81a5005d006e0088029005634d400d865b0f4d00ae00880c5000a34dc001843b031e024401c8045098a056c63d8db700ca00b405f401b818a001c62480291a660124001818f000a34dc026811f0e0238f401540098012004406280051a6e00a46998369000e312402480030876063c0298c07003634d4026811f004a1c0471e870d08060e24015c079201200c45c0401b800a34dc21d8007189200e402284ab098a056c63d868f00361c342b5802b0805014e1b4841f105629ec20140459d86008421a803f9d8214fc0564025818a001469b80030876063c0488069009a19ea00ec009000a34dc0148d3306d2000c0038c49196614642a886a10e2a08ec20f8389180e17ec01f4009800e31240148d330092000c0028d37001232cc07e81670a32015408c4019883e1eca004c0110b0200a469980051a6e001c624800901b2069463d80fb00a6301c0168007189203ec06280051a6e000c21d818f0a92024471384ab096634d440e83c8801300440628007189200a46998049000a34dc001843b031e024400c8009003a301c01680251702018c71b8e3d1c5201e43d3844702b6003c1e44025803a0092016c0e7007d007606280291a66001469b80030876063c04880071892038c0b6841f0f2e0112004cd33000a34dc0038c49007214d40ae8541003a03e40568008803300b42a18018805b05940628007189200a46998049000a34dc001843b031e02445c0806301ce38dc344811c803300a469980051a6e006422a87c5180e107c46440198072206a008c0c5000a34dc0148d33000610ec0c78091000e312401c8d39091e00445c0805b19660254016851700de00640d2810917de150c03a83cf1a6a111c06e807701ea3bc203bcd39005234cc0028d37000e3124001805b196601bc048843b031e03140088b81003200b428b853f17dd01d60018d390ade413454c406f800a34dc04880291a66000c21d818f018a00445c080071892123c1b483cd07ca09fc69a402d800a34dc04880291a66000c21d818f018a34e40088b81000e3124247856f00ee1cb403783cd005a13e2037cd3900ee1cb40038c49000a34dc00180291a66016c65980910876063c06280111702123c2b783690072006403a826709f21d041e7870d1a6a100c20e841f00dd01d60d284ab095a3d9469a84471d860f241bd8f6918a6256c03a4077800a34dc04880291a66000c21d818f018a00445c0836900721bf4378873f0aa6100c1338d35083a107c016806f820a3b0202dc0fd02ce1464756805597561542018c003095a0452016c3e507f234d42568d388053000c0c780071892)) (q (ReplayFast.packedGroup 5 0xad403380b31232050c6a285ed0a55004e00988f88013002c310800300320abc1ba85d900ba17540044019805a006421a8984805b002c00380d701ee071200cc0190236002c0018303167e0abc3108007019e005c7fb81a700be0574762901c8033002c2ec80188057193c4c34029828a22a200cc003055e0ad40058303000e033c0278e4b002e04940f888530c9e216a00bc00b00060c0c067852d0c423c4c2e883c48007002c64484491b361ccc2ea85d10bb218840038017000600a40878172802f0a7c00c84b909820b7a001c00b0ba20b94016800b1b363c6c0038c890e6606bc71c857b0bb217447b185d5002e0054015802f000601b41c685451152051417c8288800723fc458820505f2000a017c02f05f222cc1028c40805f23440018229173100b60058d9b191215ec00380c3110d00ae0058c890e6606bc6cd85010a6a0a62014c2a11b662a441ba8008804f031c64485770bb23cb2012c8270015008e31282b106ea0b0c2a08cc2803f002c05988a1000e225c327889f0c4217640928e4b024e174444e88a3003e1f2c44d4013915e223c17c82050b7a23f43db88f7003a21fc10285b705ca000c007c6210e661904009813b05161764007401d852207bc09c4013807a0a8431086410bb2033c2418141084218ec05280130b8a00d40fa8270803717643108f270c82171413687650516102a00ac0150ba2006a00ac01b10ea1764092801510d2007443680b310e6188432788711c9621bc00fc4e700e1007600e80150a76032a00ec5d90037007c43b40198606008a00bc5d90215004e240802680231b0c088400f8b8a09b2004c5831939001e2ec8014800b1744172400380060f8c004400380222e0400480051a6e02440038c49002634cc00184ab001e34ec21d801707aa34e42628c7b01f60664062801c802f003c69d8003000e31240088b810012005c0ad8db70cd205247c240178006004c6998007189234e441d8174801f000c0098d3300222e040048007189212fc2648d39095205e2001c0190012005c1e480131a6600445c0800319a20f5469c8587098e150400740198012005c1e1802100222e040018cd1003215f459e8c068033001469b8019002634cc1b48007189200445c0803b0cca1bd406f40198012005c1e18021002634cc0028d370072107420f803f180d005e22380088027004400480390026025c76040138072002400b8c07088e000c668841d00261a0c0088032802f10cc02b803e8027150429d8e208023020c004c00319a234d400480111e360fec0284011970200443d38431000633440098b8100221e9c0c08c07079a05942a1813302b1) (ReplayFast.packedGroup 4 0x16000c18185d9019e392c00a800b0006001c00281c9001e000418185d105ca02cc2ec800d0012004415080170035004600580030606174417280090c76188400380050392003c000864900321764067852d0166003475380110036365c00b83c50c1a0ac46058225093a00a42788012803718ec3248303019e01ac01b83cf07a60af40118b93170608845bb40198016000c00380050392003c00083030ba20b9400481968003002c00183030bb2033c29680b3001a18ec2e88005001218843e287f7010a3f4c5f680211d4e00441e28000801f002c0018007000a0c0c2e880b30bb2033c17b879b10ba2144429885f040a0074427801b001d001600585d50016000c1818007000a03345b8813a800b009c2a280090016000c18180070a7e14e42e880050a8600ac5f682bd004a176431d80d5001a0064096801f002613c405488df11b621ec2f288dc8057151400182b1001618841818275000a14fc01380090bb218ec068801713e63784296879d1a8a17a477880ab03d5009e0048a570016002400183030a8a009c0038bed02750066053802b0c9e002c46c8999133a245c4cf40098016000c1818007056a00242fb811b019e174400c801b03f6003a00cc11b0012151400580030606033c29f852d08da03c47108ebd1d4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27397 : (runProg 6 (evenMask 217) (s27397,get4 s27397 0) p27397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h94 h104 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s27397 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4408,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),Z5466,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,Z6950,Z1879,Z1879⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z189 u76 76),(R (R Z4778 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),Z5645,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z7223,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3388⟩,⟨⟨(R u65 Z415 65),(R (R Z4890 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1421 90),Z5805,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2271,(R Z7501 u88 88),Z2271,Z2271⟩,Z3645⟩,⟨⟨(R u110 Z693 110),(R Z5132 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u65 Z1704 65),Z6808,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u110 (R u104 Z2491 104) 110),Z7837,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5522,Z971,Z971⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6997,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z269,(R (R Z4820 u12 12) u76 76),Z269,Z269⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5670,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u110 Z2173 110),Z7294,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3449⟩,⟨⟨(R u90 Z476 90),Z4984,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5858,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7568,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R u71 Z739 71),(R Z5176 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,Z6845,Z1760,Z1760⟩,(R u121 Z2551 121),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,Z5570,Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z7072,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z318 71),(R (R Z4842 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,Z5696,Z1341,Z1341⟩,⟨Z2222,Z7358,Z2222,Z2222⟩,Z3517⟩,⟨⟨(R Z544 u76 76),Z5049,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1590,Z6735,Z1590,Z1590⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7606,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3752⟩,⟨⟨Z798,Z5256,Z798,Z798⟩,⟨Z1805,Z6887,Z1805,Z1805⟩,(R u116 Z2643 116),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4749 u12 12) u76 76),Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),Z5608,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z7152,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3341⟩,⟨⟨(R u7 Z335 7),(R (R Z4866 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z5764,Z1379,Z1379⟩,⟨Z2241,(R Z7440 u88 88),Z2241,Z2241⟩,Z3593⟩,⟨⟨Z650,(R Z5103 u84 84),Z650,Z650⟩,⟨(R (R Z1657 u88 88) u128 128),Z6772,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u127 Z2441 127),(R Z7709 u88 88),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3806⟩,⟨⟨(R u65 Z849 65),Z5429,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1849 104),Z6919,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2735,(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4444,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,Z5479,Z938,Z938⟩,⟨Z1897,Z6964,Z1897,Z1897⟩,(R u121 Z2957 121)⟩,⟨⟨Z194,(R (R Z4801 u12 12) u76 76),Z194,Z194⟩,⟨(R u71 Z1167 71),Z5655,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,(R Z7240 u88 88),Z2131,Z2131⟩,Z3415⟩,⟨⟨(R u65 Z424 65),(R (R Z4899 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5818,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2280,Z7508,Z2280,Z2280⟩,Z3656⟩,⟨⟨(R u7 Z707 7),(R Z5142 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z6818 u88 88),Z1723,Z1723⟩,Z2507,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4571,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5526,Z976,Z976⟩,⟨(R u104 Z1954 104),Z7037,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z289,(R (R Z4828 u12 12) u76 76),Z289,Z289⟩,⟨(R u121 Z1276 121),Z5678,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u122 122),Z7300,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3469⟩,⟨⟨(R Z488 u76 76),Z5000,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1554,Z6715,Z1554,Z1554⟩,⟨(R u110 Z2330 110),(R Z7580 u88 88),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3716⟩,⟨⟨(R u71 Z746 71),Z5214,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,Z6859,Z1764,Z1764⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z5587,Z1064,Z1064⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7097,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u71 Z322 71),(R (R Z4849 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z5715,Z1358,Z1358⟩,⟨Z2226,Z7399,Z2226,Z2226⟩,Z3524⟩,⟨⟨Z620,(R Z5060 u84 84),Z620,Z620⟩,⟨(R u127 Z1595 127),Z6742,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2401,Z7627,Z2401,Z2401⟩,Z3763⟩,⟨⟨(R Z807 u76 76),Z5275,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1816,Z6891,Z1816,Z1816⟩,Z2655,Z4072⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5613,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z7167,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3355⟩,⟨⟨(R u7 Z340 7),(R (R Z4871 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,Z5770,Z1387,Z1387⟩,⟨Z2245,Z7449,Z2245,Z2245⟩,Z3609⟩,⟨⟨Z654,(R Z5115 u84 84),Z654,Z654⟩,⟨(R u1 Z1666 1),Z6783,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,Z7744,Z2449,Z2449⟩,Z3824⟩,⟨⟨(R u65 Z856 65),Z5441,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,Z6924,Z1853,Z1853⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4473,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,Z5492,Z956,Z956⟩,⟨Z1911,Z6978,Z1911,Z1911⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4807 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,Z5659,Z1193,Z1193⟩,⟨(R (R Z2157 u46 46) u58 58),Z7250,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R Z4909 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5833,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2292 u76 76),(R Z7515 u88 88),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3666⟩,⟨⟨(R u7 Z716 7),(R Z5151 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R Z6829 u88 88),Z1734,Z1734⟩,(R u121 Z2535 121),Z3899⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z5540,Z984,Z984⟩,⟨(R u110 (R u104 Z1961 104) 110),Z7056,(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,(R u121 Z3059 121)⟩,⟨⟨Z297,(R (R Z4832 u12 12) u76 76),Z297,Z297⟩,⟨(R u90 Z1317 90),Z5683,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2198,Z7320,Z2198,Z2198⟩,Z3489⟩,⟨⟨(R Z517 u12 12),Z5019,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1578 u63 63),(R Z6720 u88 88),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2347 u125 125),Z7588,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3732⟩,⟨⟨Z758,Z5237,Z758,Z758⟩,⟨Z1773,Z6865,Z1773,Z1773⟩,(R u116 Z2590 116),(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4736 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1073,Z5591,Z1073,Z1073⟩,⟨(R u104 Z2057 104),Z7110,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3317⟩,⟨⟨(R u71 Z327 71),(R (R Z4855 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z5736,Z1369,Z1369⟩,⟨Z2233,Z7413,Z2233,Z2233⟩,Z3546⟩,⟨⟨Z631,(R Z5066 u84 84),Z631,Z631⟩,⟨Z1606,Z6749,Z1606,Z1606⟩,⟨(R Z2426 u63 63),Z7654,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3780⟩,⟨⟨Z811,Z5290,Z811,Z811⟩,⟨Z1822,Z6895,Z1822,Z1822⟩,(R u120 (R u116 Z2697 116) 120),Z4094⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5623,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z7181,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4877 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1391,Z5781,Z1391,Z1391⟩,⟨Z2253,Z7470,Z2253,Z2253⟩,Z3620⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5119 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6794,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2464 64),(R Z7753 u119 119),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3835⟩,⟨⟨(R Z885 u26 26),Z5446,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1857 104),Z6932,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2771 u119 119) u125 125),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z5509,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R Z6985 u88 88),Z1922,Z1922⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4814 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),Z5665,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u110 Z2163 110),Z7265,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3441⟩,⟨⟨(R Z462 u12 12),Z4954,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1484,Z5843,Z1484,Z1484⟩,⟨Z2310,Z7553,Z2310,Z2310⟩,Z3675⟩,⟨⟨(R u7 Z723 7),(R Z5165 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z6840,Z1752,Z1752⟩,(R u121 Z2544 121),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5552,Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z7064,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z306 7),(R (R Z4838 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5689,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2216,Z7334,Z2216,Z2216⟩,Z3503⟩,⟨⟨Z535,Z5037,Z535,Z535⟩,⟨Z1584,Z6731,Z1584,Z1584⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7593,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3738⟩,⟨⟨(R Z779 u12 12),Z5248,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,(R Z6880 u119 119),Z1790,Z1790⟩,Z2632,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4741 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5596,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2064 104) 120),Z7145,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3322⟩,⟨⟨(R u71 Z331 71),(R (R Z4861 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,Z5754,Z1375,Z1375⟩,⟨Z2237,Z7427,Z2237,Z2237⟩,Z3574⟩,⟨⟨Z644,(R Z5071 u84 84),Z644,Z644⟩,⟨Z1623,Z6760,Z1623,Z1623⟩,⟨(R u127 Z2433 127),(R Z7691 u88 88),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3789⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1845 104),Z6901,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u120 (R u116 Z2709 116) 120),Z4116⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4769 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),Z5633,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z7207,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨Z387,(R (R Z4884 u12 12) u76 76),Z387,Z387⟩,⟨Z1399,Z5796,Z1399,Z1399⟩,⟨(R Z2264 u12 12),Z7491,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3637⟩,⟨⟨Z683,(R Z5125 u84 84),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6799,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2484 110),Z7769,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3841⟩,⟨⟨(R u90 Z907 90),Z5452,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 Z1862 104),Z6938,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R Z2850 u56 56) u63 63),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4416,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z5471,Z919,Z919⟩,⟨Z1893,Z6955,Z1893,Z1893⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z190 u84 84),(R (R Z4780 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),Z5648,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z7228,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3390⟩,⟨⟨(R u65 Z418 65),(R (R Z4892 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),Z5809,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2273,Z7503,Z2273,Z2273⟩,Z3647⟩,⟨⟨(R u110 Z696 110),(R Z5134 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1706,Z6810,Z1706,Z1706⟩,(R u110 Z2493 110),Z3862⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4554,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z5523,Z972,Z972⟩,⟨(R (R Z1949 u46 46) u54 54),Z7009,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3046 121)⟩,⟨⟨Z270,(R (R Z4821 u12 12) u76 76),Z270,Z270⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5672,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u110 Z2175 110),Z7295,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3451⟩,⟨⟨(R u90 Z483 90),Z4989,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5864,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7570,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u71 Z740 71),(R Z5181 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R Z6847 u119 119),Z1761,Z1761⟩,Z2556,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,Z5575,Z1053,Z1053⟩,⟨(R u7 Z1997 7),Z7074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z319 71),(R (R Z4843 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1346,Z5698,Z1346,Z1346⟩,⟨Z2223,Z7370,Z2223,Z2223⟩,Z3519⟩,⟨⟨Z545,Z5052,Z545,Z545⟩,⟨Z1591,Z6738,Z1591,Z1591⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7608,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3754⟩,⟨⟨Z804,Z5264,Z804,Z804⟩,⟨Z1813,Z6888,Z1813,Z1813⟩,(R u116 Z2647 116),(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5609,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2071 104),Z7154,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3351⟩,⟨⟨(R u7 Z336 7),(R (R Z4868 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z5766,Z1381,Z1381⟩,⟨Z2242,Z7445,Z2242,Z2242⟩,Z3595⟩,⟨⟨Z651,(R Z5108 u84 84),Z651,Z651⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z6779,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u127 Z2443 127),(R Z7714 u88 88),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3818⟩,⟨⟨(R u65 Z851 65),Z5431,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6920,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R (R Z2741 u54 54) u61 61),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4451,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5486,Z940,Z940⟩,⟨Z1903,(R Z6971 u88 88),Z1903,Z1903⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4803 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5656,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z7241 u88 88),Z2136,Z2136⟩,Z3417⟩,⟨⟨(R u65 Z427 65),(R Z4904 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z5821,Z1447,Z1447⟩,⟨Z2289,(R Z7511 u119 119),Z2289,Z2289⟩,Z3661⟩,⟨⟨(R u7 Z710 7),(R Z5146 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z6819,Z1724,Z1724⟩,(R u57 Z2509 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,Z5527,Z978,Z978⟩,⟨(R u110 Z1955 110),Z7045,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z294,(R (R Z4829 u12 12) u76 76),Z294,Z294⟩,⟨(R u121 Z1277 121),Z5680,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z7303,Z2189,Z2189⟩,Z3470⟩,⟨⟨Z493,Z5008,Z493,Z493⟩,⟨Z1565,Z6716,Z1565,Z1565⟩,⟨Z2332,(R Z7581 u88 88),Z2332,Z2332⟩,Z3718⟩,⟨⟨(R u71 Z748 71),Z5220,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6860,Z1765,Z1765⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z5588,Z1067,Z1067⟩,⟨(R u71 Z2016 71),Z7099,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z324 71),(R (R Z4851 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,Z5723,Z1359,Z1359⟩,⟨Z2228,(R Z7400 u88 88),Z2228,Z2228⟩,Z3525⟩,⟨⟨Z621,(R Z5061 u84 84),Z621,Z621⟩,⟨(R u127 Z1597 127),Z6744,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2402,(R Z7639 u88 88),Z2402,Z2402⟩,Z3775⟩,⟨⟨Z808,Z5278,Z808,Z808⟩,⟨Z1817,Z6892,Z1817,Z1817⟩,Z2659,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5615,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z7173,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3357⟩,⟨⟨(R u7 Z342 7),(R (R Z4872 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5772,Z1388,Z1388⟩,⟨Z2247,Z7454,Z2247,Z2247⟩,Z3610⟩,⟨⟨Z657,(R Z5116 u84 84),Z657,Z657⟩,⟨(R u1 Z1672 1),Z6786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z7747 u119 119),Z2454,Z2454⟩,Z3825⟩,⟨⟨Z859,Z5443,Z859,Z859⟩,⟨(R u116 Z1854 116),Z6925,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4484,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,Z5497,Z958,Z958⟩,⟨Z1919,(R Z6982 u88 88),Z1919,Z1919⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4809 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1194,Z5661,Z1194,Z1194⟩,⟨(R (R Z2159 u46 46) u58 58),Z7251,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3427⟩,⟨⟨Z436,(R Z4919 u84 84),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),Z5838,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2293 u76 76),(R Z7518 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3668⟩,⟨⟨(R u7 Z719 7),(R Z5155 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z6831 u88 88),Z1735,Z1735⟩,(R u121 Z2538 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4631,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,Z5542,Z987,Z987⟩,⟨(R u104 Z1963 104),Z7058,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3060 121)⟩,⟨⟨Z298,(R (R Z4833 u12 12) u76 76),Z298,Z298⟩,⟨(R u90 Z1322 90),Z5685,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2207,Z7322,Z2207,Z2207⟩,Z3498⟩,⟨⟨(R Z518 u12 12),Z5027,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1581,Z6721,Z1581,Z1581⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7589,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3733⟩,⟨⟨Z761,Z5240,Z761,Z761⟩,⟨Z1787,Z6866,Z1787,Z1787⟩,(R u116 Z2602 116),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4738 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,Z5592,Z1074,Z1074⟩,⟨(R u104 Z2058 104),(R Z7120 u88 88),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3318⟩,⟨⟨(R u71 Z328 71),(R (R Z4857 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1370,Z5741,Z1370,Z1370⟩,⟨Z2234,Z7415,Z2234,Z2234⟩,Z3547⟩,⟨⟨Z632,(R Z5067 u84 84),Z632,Z632⟩,⟨Z1611,Z6754,Z1611,Z1611⟩,⟨(R Z2427 u63 63),Z7663,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6897,Z1827,Z1827⟩,(R u120 (R u116 Z2698 116) 120),Z4096⟩⟩,⟨⟨⟨Z141,(R (R (R Z4762 u12 12) u76 76) u84 84),Z141,Z141⟩,⟨Z1129,Z5625,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z7194,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨(R u71 Z365 71),(R (R Z4879 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z5784,Z1392,Z1392⟩,⟨Z2254,(R Z7485 u119 119),Z2254,Z2254⟩,Z3632⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5120 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z6795 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z7755,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3837⟩,⟨⟨(R Z888 u26 26),Z5447,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u116 Z1858 116),Z6933,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2838,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z5514,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z6988 u88 88),Z1923,Z1923⟩,(R u57 Z3032 57)⟩,⟨⟨Z247,(R (R Z4816 u12 12) u76 76),Z247,Z247⟩,⟨Z1235,Z5666,Z1235,Z1235⟩,⟨Z2164,Z7266,Z2164,Z2164⟩,Z3443⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4964,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1485,Z5845,Z1485,Z1485⟩,⟨Z2313,Z7561,Z2313,Z2313⟩,Z3677⟩,⟨⟨(R u7 Z725 7),(R Z5170 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z6841,Z1757,Z1757⟩,(R u121 Z2547 121),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4655,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z5557,Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z7068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z308 7),(R (R Z4839 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5691,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2217,Z7339,Z2217,Z2217⟩,Z3505⟩,⟨⟨(R Z540 u76 76),Z5040,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 Z1586 127),Z6732,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7594,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3739⟩,⟨⟨(R Z780 u12 12),Z5251,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,Z6884,Z1791,Z1791⟩,(R Z2635 u52 52),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4744 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5598,Z1079,Z1079⟩,⟨(R u104 Z2067 104),Z7146,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R (R Z4862 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,Z5755,Z1376,Z1376⟩,⟨Z2238,Z7430,Z2238,Z2238⟩,Z3579⟩,⟨⟨Z646,(R Z5093 u84 84),Z646,Z646⟩,⟨Z1638,Z6764,Z1638,Z1638⟩,⟨(R u127 Z2435 127),(R Z7693 u88 88),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3801⟩,⟨⟨(R u65 Z843 65),Z5303,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z6907,Z1846,Z1846⟩,(R u116 (R Z2716 u84 84) 116),(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4774 u12 12) u76 76),Z164,Z164⟩,⟨(R u7 Z1139 7),Z5634,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z7217,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u1 Z389 1),(R (R Z4885 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1401,Z5798,Z1401,Z1401⟩,⟨(R Z2266 u12 12),Z7493,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3641⟩,⟨⟨(R u110 Z685 110),(R Z5127 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1700 65),Z6802,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2485 104),Z7800,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3854⟩,⟨⟨(R u90 Z908 90),Z5457,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6939,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R Z2851 u63 63),Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4428,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z5474,Z926,Z926⟩,⟨Z1894,Z6959,Z1894,Z1894⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4782 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5653,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z7232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u65 Z421 65),(R (R Z4894 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,Z5812,Z1427,Z1427⟩,⟨Z2274,Z7504,Z2274,Z2274⟩,Z3649⟩,⟨⟨(R Z699 u94 94),(R Z5138 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,Z6811,Z1712,Z1712⟩,(R u110 (R u104 Z2495 104) 110),Z3863⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4562,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z5524,Z973,Z973⟩,⟨(R u104 Z1951 104),Z7012,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z3047 121)⟩,⟨⟨Z285,(R (R Z4824 u12 12) u76 76),Z285,Z285⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5673,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2177,Z7297,Z2177,Z2177⟩,Z3456⟩,⟨⟨(R u90 Z485 90),Z4991,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1499 u125 125),Z6713,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 Z2323 110),Z7572,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5185 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z6849,Z1762,Z1762⟩,Z2560,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5579,Z1054,Z1054⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7075,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R Z4844 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1349,Z5700,Z1349,Z1349⟩,⟨Z2224,Z7373,Z2224,Z2224⟩,Z3521⟩,⟨⟨Z599,(R Z5058 u84 84),Z599,Z599⟩,⟨(R u127 Z1592 127),Z6740,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7609,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3756⟩,⟨⟨(R Z805 u76 76),Z5268,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1814,Z6889,Z1814,Z1814⟩,(R u116 Z2648 116),(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5610,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z7155,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3352⟩,⟨⟨(R u7 Z337 7),(R (R Z4869 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z5768,Z1384,Z1384⟩,⟨Z2243,Z7446,Z2243,Z2243⟩,Z3596⟩,⟨⟨Z652,(R Z5111 u84 84),Z652,Z652⟩,⟨Z1659,Z6780,Z1659,Z1659⟩,⟨(R u127 Z2444 127),(R Z7727 u88 88),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3822⟩,⟨⟨(R u65 Z853 65),Z5434,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1851 104),(R Z6921 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R Z2744 u54 54) u61 61),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4456,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,Z5488,Z942,Z942⟩,⟨Z1905,Z6972,Z1905,Z1905⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4804 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z5657,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2138,(R Z7244 u88 88),Z2138,Z2138⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R Z4906 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z5826,Z1461,Z1461⟩,⟨(R Z2290 u76 76),(R Z7512 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3663⟩,⟨⟨(R u7 Z713 7),(R Z5148 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z6822,Z1726,Z1726⟩,(R u57 Z2512 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4584,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,Z5528,Z981,Z981⟩,⟨Z1957,Z7054,Z1957,Z1957⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z295,(R (R Z4830 u12 12) u76 76),Z295,Z295⟩,⟨(R u121 Z1279 121),Z5681,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z7308,Z2194,Z2194⟩,Z3471⟩,⟨⟨(R Z514 u12 12),Z5010,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1574,Z6717,Z1574,Z1574⟩,⟨Z2334,(R Z7582 u88 88),Z2334,Z2334⟩,Z3725⟩,⟨⟨(R u71 Z749 71),Z5233,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R Z6862 u119 119),Z1770,Z1770⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z5589,Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z7100,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z4852 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1363,Z5730,Z1363,Z1363⟩,⟨Z2230,Z7407,Z2230,Z2230⟩,Z3534⟩,⟨⟨Z625,(R Z5063 u84 84),Z625,Z625⟩,⟨(R u127 Z1598 127),Z6745,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2423,Z7644,Z2423,Z2423⟩,Z3776⟩,⟨⟨(R Z809 u76 76),Z5283,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1818,Z6893,Z1818,Z1818⟩,(R Z2665 u119 119),Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5618,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u104 Z2078 104),Z7176,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3359⟩,⟨⟨(R u71 Z361 71),(R (R Z4874 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z5774,Z1389,Z1389⟩,⟨Z2248,Z7464,Z2248,Z2248⟩,Z3611⟩,⟨⟨Z663,(R Z5117 u84 84),Z663,Z663⟩,⟨(R u1 Z1674 1),Z6789,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 Z2460 64),Z7748,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3830⟩,⟨⟨Z864,Z5444,Z864,Z864⟩,⟨(R u104 Z1855 104),Z6926,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4492,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,Z5501,Z961,Z961⟩,⟨Z1920,(R Z6983 u88 88),Z1920,Z1920⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4811 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z5663,Z1203,Z1203⟩,⟨(R (R Z2161 u46 46) u58 58),Z7253,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3428⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),Z5839,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2294 u76 76),Z7523,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z5158 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z6832 u88 88),Z1744,Z1744⟩,(R u121 Z2541 121),Z3955⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4636,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z992 u52 52),Z5544,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u110 (R u104 Z1965 104) 110),Z7060,(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,Z3071⟩,⟨⟨(R u7 Z304 7),(R (R Z4834 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1328 90),Z5687,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2210,(R Z7332 u88 88),Z2210,Z2210⟩,Z3500⟩,⟨⟨Z519,Z5034,Z519,Z519⟩,⟨Z1582,Z6724,Z1582,Z1582⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7590,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3735⟩,⟨⟨Z773,Z5245,Z773,Z773⟩,⟨Z1788,Z6870,Z1788,Z1788⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4739 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,Z5593,Z1075,Z1075⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z7121 u88 88),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),(R (R Z4859 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,Z5745,Z1372,Z1372⟩,⟨Z2235,Z7416,Z2235,Z2235⟩,Z3550⟩,⟨⟨Z635,(R Z5068 u84 84),Z635,Z635⟩,⟨Z1612,Z6756,Z1612,Z1612⟩,⟨Z2428,(R Z7689 u88 88),Z2428,Z2428⟩,Z3783⟩,⟨⟨(R u1 Z817 1),Z5294,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6898,Z1833,Z1833⟩,(R u120 (R u116 Z2703 116) 120),Z4100⟩⟩,⟨⟨⟨Z160,(R (R (R Z4763 u12 12) u76 76) u84 84),Z160,Z160⟩,⟨(R u7 Z1132 7),Z5630,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z7195,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4881 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1393,Z5789,Z1393,Z1393⟩,⟨Z2256,Z7489,Z2256,Z2256⟩,Z3633⟩,⟨⟨Z679,(R Z5121 u84 84),Z679,Z679⟩,⟨(R u65 Z1694 65),Z6796,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2481 110),Z7763,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3839⟩,⟨⟨(R u90 Z895 90),Z5448,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1859,Z6934,Z1859,Z1859⟩,(R Z2848 u56 56),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),Z5519,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z6993,Z1924,Z1924⟩,(R u57 Z3033 57)⟩,⟨⟨Z267,(R (R Z4817 u12 12) u76 76),Z267,Z267⟩,⟨(R u57 Z1248 57),Z5667,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2167 110),Z7275,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3445⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4977,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1487,Z5848,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7563 u119 119),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u71 Z733 71),(R Z5172 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6842,Z1758,Z1758⟩,(R u121 Z2548 121),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4660,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5564,Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z7069,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z315 7),(R (R Z4840 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5693,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2219,Z7354,Z2219,Z2219⟩,Z3506⟩,⟨⟨(R Z541 u76 76),Z5043,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u127 Z1588 127),Z6733,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7596 u119 119),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3741⟩,⟨⟨(R Z783 u12 12),Z5252,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1799,Z6885,Z1799,Z1799⟩,(R Z2637 u52 52),(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4745 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5601,Z1082,Z1082⟩,⟨(R u120 (R u104 Z2068 104) 120),Z7148,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3337⟩,⟨⟨(R u71 Z333 71),(R (R Z4863 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,Z5759,Z1377,Z1377⟩,⟨Z2239,(R Z7436 u88 88),Z2239,Z2239⟩,Z3589⟩,⟨⟨Z647,(R Z5098 u84 84),Z647,Z647⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z6767,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u127 Z2437 127),(R Z7705 u88 88),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3803⟩,⟨⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1847 116),Z6909,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2719,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4775 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),Z5636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z7219,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u1 Z392 1),(R (R Z4887 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1403,Z5800,Z1403,Z1403⟩,⟨(R Z2267 u12 12),Z7494,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3642⟩,⟨⟨Z689,(R Z5128 u84 84),Z689,Z689⟩,⟨(R u65 Z1701 65),Z6806,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z7812,Z2487,Z2487⟩,Z3858⟩,⟨⟨Z909,Z5462,Z909,Z909⟩,⟨(R u116 Z1864 116),Z6942,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z2941 57),Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4440,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z5476,Z928,Z928⟩,⟨Z1895,Z6961,Z1895,Z1895⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4800 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5654,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z7238 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u65 Z422 65),(R (R Z4896 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1433 90),Z5817,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2276,Z7506,Z2276,Z2276⟩,Z3651⟩,⟨⟨Z705,(R Z5141 u84 84),Z705,Z705⟩,⟨Z1714,Z6814,Z1714,Z1714⟩,(R u104 Z2498 104),Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,Z5525,Z975,Z975⟩,⟨(R u110 (R u104 Z1952 104) 110),Z7031,(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,(R u121 Z3048 121)⟩,⟨⟨Z287,(R (R Z4826 u12 12) u76 76),Z287,Z287⟩,⟨(R u121 Z1274 121),Z5674,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z2180 110),Z7299,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3458⟩,⟨⟨(R u90 Z486 90),Z4995,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1553,Z6714,Z1553,Z1553⟩,⟨(R u110 Z2325 110),(R Z7578 u88 88),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3715⟩,⟨⟨(R u71 Z745 71),(R Z5188 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z6856,Z1763,Z1763⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4703,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,Z5582,Z1058,Z1058⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7078,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z4847 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1352,Z5703,Z1352,Z1352⟩,⟨Z2225,Z7398,Z2225,Z2225⟩,Z3522⟩,⟨⟨Z609,(R Z5059 u84 84),Z609,Z609⟩,⟨(R u127 Z1594 127),Z6741,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u110 Z2396 110),Z7614,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3757⟩,⟨⟨(R Z806 u76 76),Z5270,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1815,(R Z6890 u88 88),Z1815,Z1815⟩,(R u116 Z2649 116),Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5612,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z7157 u119 119),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3353⟩,⟨⟨(R u7 Z339 7),(R (R Z4870 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,Z5769,Z1385,Z1385⟩,⟨Z2244,Z7447,Z2244,Z2244⟩,Z3606⟩,⟨⟨Z653,(R Z5113 u84 84),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z6782 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2446 127),Z7741,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),Z5436,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1852 116),Z6922,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2764,(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4464,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,Z5490,Z943,Z943⟩,⟨Z1909,Z6976,Z1909,Z1909⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4806 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,Z5658,Z1187,Z1187⟩,⟨Z2151,Z7249,Z2151,Z2151⟩,Z3424⟩,⟨⟨(R u65 Z430 65),(R Z4908 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z5830,Z1464,Z1464⟩,⟨(R Z2291 u76 76),(R Z7513 u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3665⟩,⟨⟨(R u7 Z714 7),(R Z5150 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z6825,Z1729,Z1729⟩,(R u57 Z2518 57),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4624,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z5530,Z982,Z982⟩,⟨(R u110 Z1959 110),Z7055,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u121 Z3058 121)⟩,⟨⟨Z296,(R (R Z4831 u12 12) u76 76),Z296,Z296⟩,⟨(R u90 Z1316 90),Z5682,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2196,(R Z7309 u88 88),Z2196,Z2196⟩,Z3472⟩,⟨⟨(R Z515 u12 12),Z5017,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1577 u63 63),Z6719,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2336,(R Z7584 u88 88),Z2336,Z2336⟩,Z3729⟩,⟨⟨(R u71 Z751 71),Z5236,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z6863,Z1771,Z1771⟩,(R u116 Z2589 116),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4734 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,Z5590,Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R Z7107 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4853 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1365,Z5732,Z1365,Z1365⟩,⟨Z2232,(R Z7412 u88 88),Z2232,Z2232⟩,Z3545⟩,⟨⟨Z628,(R Z5064 u84 84),Z628,Z628⟩,⟨Z1600,(R Z6747 u119 119),Z1600,Z1600⟩,⟨(R Z2425 u63 63),Z7646,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3778⟩,⟨⟨(R Z810 u76 76),Z5287,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,Z6894,Z1820,Z1820⟩,(R u120 (R u116 Z2693 116) 120),Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5620,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z7180,Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u71 Z362 71),(R (R Z4876 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,Z5777,Z1390,Z1390⟩,⟨Z2250,Z7465,Z2250,Z2250⟩,Z3613⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5118 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),Z6793,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,Z7750,Z2461,Z2461⟩,Z3833⟩,⟨⟨Z877,Z5445,Z877,Z877⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6928,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R (R Z2770 u118 118) u125 125),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z5504,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1921,(R Z6984 u88 88),Z1921,Z1921⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4813 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),Z5664,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7256 u119 119),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3430⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4953,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5841,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,Z7542,Z2295,Z2295⟩,Z3674⟩,⟨⟨(R u7 Z722 7),(R Z5163 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z6835 u88 88),Z1746,Z1746⟩,(R u121 Z2542 121),(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z4644,Z35,Z35⟩,⟨Z1023,Z5549,Z1023,Z1023⟩,⟨Z1977,Z7061,Z1977,Z1977⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z305 7),(R (R Z4836 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5688,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2212,Z7333,Z2212,Z2212⟩,Z3501⟩,⟨⟨Z531,Z5036,Z531,Z531⟩,⟨(R u127 Z1583 127),Z6727,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7591,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3737⟩,⟨⟨Z774,Z5247,Z774,Z774⟩,⟨Z1789,Z6878,Z1789,Z1789⟩,Z2613,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4740 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5594,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2062 104) 120),Z7133,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3321⟩,⟨⟨(R u71 Z330 71),(R (R Z4860 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z5748,Z1373,Z1373⟩,⟨Z2236,Z7419,Z2236,Z2236⟩,Z3572⟩,⟨⟨Z641,(R Z5069 u84 84),Z641,Z641⟩,⟨Z1614,Z6757,Z1614,Z1614⟩,⟨(R u127 Z2430 127),(R Z7690 u88 88),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3784⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6900 u119 119),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u120 (R u116 Z2704 116) 120),Z4108⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),Z5632,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z7203,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3378⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4883 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1394,Z5794,Z1394,Z1394⟩,⟨Z2259,(R Z7490 u88 88),Z2259,Z2259⟩,Z3635⟩,⟨⟨Z680,(R Z5123 u84 84),Z680,Z680⟩,⟨(R u65 Z1695 65),Z6798,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u110 (R u104 Z2482 104) 110),(R Z7765 u119 119),(R u110 (R u104 Z2482 104) 110),(R u110 (R u104 Z2482 104) 110)⟩,Z3840⟩,⟨⟨(R u90 Z899 90),Z5450,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6936,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,(R (R Z2849 u56 56) u63 63),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,Z5521,Z969,Z969⟩,⟨Z1931,Z6994,Z1931,Z1931⟩,(R u57 Z3034 57)⟩,⟨⟨Z268,(R (R Z4819 u12 12) u76 76),Z268,Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5668,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u110 Z2169 110),Z7293,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3446⟩,⟨⟨(R u90 Z472 90),Z4979,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5855,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7567 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R u71 Z736 71),(R Z5174 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,Z6844,Z1759,Z1759⟩,(R u121 Z2550 121),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,Z5566,Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z7070,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z317 7),(R (R Z4841 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5694,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2220,Z7356,Z2220,Z2220⟩,Z3509⟩,⟨⟨(R Z543 u76 76),Z5045,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u127 Z1589 127),Z6734,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7605,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3750⟩,⟨⟨Z787,Z5254,Z787,Z787⟩,⟨Z1803,Z6886,Z1803,Z1803⟩,(R u116 Z2642 116),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4746 u12 12) u76 76),Z87,Z87⟩,⟨Z1088,Z5606,Z1088,Z1088⟩,⟨(R u104 Z2069 104),(R Z7151 u119 119),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3339⟩,⟨⟨Z334,(R (R Z4864 u12 12) u76 76),Z334,Z334⟩,⟨Z1378,Z5762,Z1378,Z1378⟩,⟨Z2240,(R Z7437 u88 88),Z2240,Z2240⟩,Z3591⟩,⟨⟨Z649,(R Z5100 u84 84),Z649,Z649⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6769,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u127 Z2439 127),(R Z7708 u88 88),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3805⟩,⟨⟨(R u65 Z847 65),Z5419,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,Z6918,Z1848,Z1848⟩,Z2731,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4777 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5641,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z7220,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3386⟩,⟨⟨(R u1 Z398 1),(R (R Z4889 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1412,Z5802,Z1412,Z1412⟩,⟨Z2270,Z7497,Z2270,Z2270⟩,Z3644⟩,⟨⟨(R u110 Z691 110),(R Z5130 u84 84),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1703 65),(R Z6807 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2489 104),Z7827,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3859⟩,⟨⟨(R u90 Z910 90),Z5464,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1871,Z6947,Z1871,Z1871⟩,(R u57 Z2945 57),Z4403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27397 ok27397)
