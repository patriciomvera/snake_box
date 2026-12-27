import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s30578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 1053944578930204834) (lf 9150404810258172526636) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129207314800843) (lf 1103490773510832196) (lf 129207314800843) (lf 129207314800843)) (lf 1630363545429098538)) (node (node (lf 1155085) (lf 94564442800139) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 837769592691966006) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 7969930263337716285448) (lf 5839167571) (lf 5839167571)) (lf 1108019663920054450)) (node (node (lf 84023517546408279781031942) (lf 1117012563415990362) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 9150548947436481200212) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1549304248486510676) (lf 6272631656766815633428) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3293449)) (node (node (lf 125905692565667) (lf 963864884028997672) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 7969786164642314584102) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522871))) (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 8412679162496524402732) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 134704670818392) (lf 114912724082885) (lf 114912724082885)) (lf 15906676941)) (node (node (lf 385035) (lf 1053941275965161483) (lf 385035) (lf 385035)) (node (lf 99517816152213) (lf 1026920777310273590) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 8559955859918876213260) (lf 48933972369477) (lf 48933972369477)) (lf 2023655)) (node (node (lf 1515669) (lf 1117019160485757030) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 8486484176279750525014) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 6493992586751244533782) (lf 122610379350219) (lf 122610379350219)) (lf 3326229)) (node (node (lf 88859811084653856798556166) (lf 954863182198259752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1103478675661520916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273252903) (lf 7453376409769309945894) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 7822239241346715402292) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 7305586267904576503816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211025)) (node (node (lf 1204243) (lf 102263641866298) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 9150548933142830039098) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7969732107153134878732) (lf 1761367) (lf 1761367)) (lf 1121530463204868280)) (node (node (lf 119859250946194) (lf 1116987273641295900) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819341489) (lf 1053962166686449754) (lf 12819341489) (lf 12819341489)) (node (lf 53332690034775) (lf 7305658335394219212826) (lf 53332690034775) (lf 53332690034775)) (lf 3522845)) (node (node (lf 31338833174537) (lf 1117009263874179112) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638143175) (lf 1103509463061299236) (lf 15638143175) (lf 15638143175)) (node (lf 9076843046387410583718) (lf 828759095841849392) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125))) (node (node (node (lf 581639) (lf 136348502523932) (lf 581639) (lf 581639)) (node (lf 62125695672361) (lf 9150548929844295155764) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966989007) (lf 8560036922513145774088) (lf 14966989007) (lf 14966989007)) (lf 974931)) (node (node (lf 10182836931262867980292) (lf 116554675683339) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 9150548943038434689100) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 8560081960708442816524) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 11208532131) (lf 1117012562409111580) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1117021358502264928) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7674638258362913259556) (lf 7181492323) (lf 7181492323)) (lf 3457325)) (node (node (lf 58827831877675) (lf 1080989262411497512) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874094915720) (lf 1103490772168654896) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13282196222757368004648) (lf 8191291218610912624696) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277145)))) (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 9150422824656682041388) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173398221003) (lf 1103509465208782916) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 129758144512202)) (node (node (lf 81000834017446539126980612) (lf 1116987274648551468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 6051198665889813790732) (lf 6107586627) (lf 6107586627)) (lf 2007221)) (node (node (lf 118209782145171) (lf 126452897726560) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816351084699) (lf 1035944469373648980) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 738671710131486740) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 125905692565637) (lf 1053936877918584872) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609413) (lf 1103509461182251016) (lf 15369609413) (lf 15369609413)) (node (lf 130307766132901) (lf 7231952430489609371686) (lf 130307766132901) (lf 130307766132901)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3260783) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 9150566939844758159404) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 6124949611188743929864) (lf 121509793849541) (lf 121509793849541)) (lf 62129856929895)) (node (node (lf 647215) (lf 837769590141796363) (lf 647215) (lf 647215)) (node (lf 9002857885867424759956) (lf 1116992771199860790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531272257522515988) (lf 6125012663782550487052) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577781943)) (node (node (lf 1777801) (lf 1117021358502264843) (lf 1777801) (lf 1777801)) (node (lf 1432179320012783646) (lf 1035945568885276758) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122610245066907) (lf 6789149499130388987926) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 819750800901554310) (lf 1035927976698888232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503777987) (lf 1103483073842315286) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563847118798886) (lf 8560199068592405823526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 8486322028001467220020) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 6493992579054663139336) (lf 5436465227) (lf 5436465227)) (lf 62129454063665)) (node (node (lf 10134659219) (lf 1053944574500093963) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1053944574500405306) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 6494001588452941152268) (lf 52232775720983) (lf 52232775720983)) (lf 1941693)) (node (node (lf 1279038238836817932) (lf 1116992771199516700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564849) (lf 9150612001129799385178) (lf 1564849) (lf 1564849)) (node (lf 12913148743045081579550) (lf 8560117997202043240474) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260711)) (node (node (lf 26940786647049) (lf 119853210615848) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638077637) (lf 1103483074916057126) (lf 15638077637) (lf 15638077637)) (node (lf 62129454243941) (lf 7969930285327948841008) (lf 62129454243941) (lf 62129454243941)) (lf 3293521))) (node (node (node (lf 1630343) (lf 100059182333963) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795094032) (lf 1035926877187604532) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 999913480378728646) (lf 6789194527430081380360) (lf 999913480378728646) (lf 999913480378728646)) (lf 679987)) (node (node (lf 14295408787) (lf 1080980466318344203) (lf 14295408787) (lf 14295408787)) (node (lf 12416639157) (lf 1053954470105055308) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 8191183108030599725068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3252619)) (node (node (lf 11476983971) (lf 131948912312348) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 9150639028225121796196) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 8191183121224739258404) (lf 15369789635) (lf 15369789635)) (lf 3211569)) (node (node (lf 102816082665643) (lf 1117021358502264872) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 1103509463866605616) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 8560199086184591867974) (lf 136904835916005) (lf 136904835916005)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 1351106279510458380) (lf 7896161321232462676012) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 1103509465343000646) (lf 44535388921925) (lf 44535388921925)) (lf 129207784521898)) (node (node (lf 112161729912964) (lf 918833285130780683) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 963870382258569270) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 6789068428839538032652) (lf 14295916739) (lf 14295916739)) (lf 8121147447)) (node (node (lf 12416376981) (lf 131948912312331) (lf 12416376981) (lf 12416376981)) (node (lf 846779546229620890) (lf 8486529211176512684116) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1777877) (lf 7231871355800711905300) (lf 1777877) (lf 1777877)) (lf 3244303)) (node (node (lf 1026915284114751620) (lf 963869282075574312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1103478675124649996) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 7969822193439333613606) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 1080958476085887020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 8559919828922833928200) (lf 130305886871693) (lf 130305886871693)) (lf 13503521126143666995246)) (node (node (lf 1695919) (lf 100064618610742) (lf 1695919) (lf 1695919)) (node (lf 31339772796951) (lf 9150639002936354357302) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510599237829) (lf 8559982881516640485388) (lf 121510599237829) (lf 121510599237829)) (lf 8121032761)) (node (node (lf 32437673631771) (lf 116553870016540) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 8486529212276024311894) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 747680008897871894) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163)) (node (node (lf 8486322024707295297670) (lf 1026922976333217832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1103489671180615706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 972868786359828518) (lf 135805324288199) (lf 135805324288199)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 9150422829054728552500) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 8560027915313891016712) (lf 5302214727) (lf 5302214727)) (lf 132507057660081)) (node (node (lf 10403111059) (lf 112159246516300) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 9150620990736868098106) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 7453232280287582666764) (lf 52232641372183) (lf 52232641372183)) (lf 2015454)) (node (node (lf 6375596059) (lf 981901273039798300) (lf 6375596059) (lf 6375596059)) (node (lf 1515697) (lf 1035953265466703968) (lf 1515697) (lf 1515697)) (node (lf 122610177982670) (lf 7674593222366639472676) (lf 122610177982670) (lf 122610177982670)) (lf 3457321)) (node (node (lf 57727112224777) (lf 1117012562409111592) (lf 57727112224777) (lf 57727112224777)) (node (lf 15637979273) (lf 1103496269055787046) (lf 15637979273) (lf 15637979273)) (node (lf 62129454243881) (lf 7674728341350577111096) (lf 62129454243881) (lf 62129454243881)) (lf 3424597))) (node (node (node (lf 9740061023700435124228) (lf 6442778635) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131953275027628) (lf 8855464075059188760628) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716465226540220432) (lf 8560081958509419560968) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007251)) (node (node (lf 14295670933) (lf 1053959967663112203) (lf 14295670933) (lf 14295670933)) (node (lf 1515701) (lf 8855473095452583051340) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061472918) (lf 8191264172823892541452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 15235113123) (lf 1117018059967332380) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 9150666053121420951658) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 6789167522324991524902) (lf 15504007331) (lf 15504007331)) (lf 3375413)) (node (node (lf 129205167038635) (lf 8855247897879028072492) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813212455107) (lf 1103492971728814136) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803301) (lf 1044946171607187530) (lf 136905372803301) (lf 136905372803301)) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 8486457131592242069548) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495239061920104516) (lf 1103500669920936016) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 15906726061)) (node (node (lf 139271) (lf 981883680853491723) (lf 139271) (lf 139271)) (node (lf 1387137825643986964) (lf 9150548930943806783542) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 7453151215494289850380) (lf 14698569923) (lf 14698569923)) (lf 2040055)) (node (node (lf 12416376969) (lf 1080989262411497483) (lf 12416376969) (lf 12416376969)) (node (lf 12685107373) (lf 9150639019429028773972) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 6494019607249497178132) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178773)) (node (node (lf 1368103) (lf 1053941275965161512) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1103509461450686476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7305766428382346068006) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8634112148975479734316) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 6493920521460625080328) (lf 130305886822541) (lf 130305886822541)) (lf 13503516619794991923246)) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 954865382027067450) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 6789140486433576091660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521933528)) (node (node (lf 12483518610) (lf 131948911853596) (lf 12483518610) (lf 12483518610)) (node (lf 105015911309487) (lf 9150639020528540401750) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 6125057707475405668378) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 57727112241189) (lf 963886874261880872) (lf 57727112241189) (lf 57727112241189)) (node (lf 13356277897) (lf 1103489671851704356) (lf 13356277897) (lf 13356277897)) (node (lf 135805189808295) (lf 7231952432688632627242) (lf 135805189808295) (lf 135805189808295)) (lf 3342667))) (node (node (node (lf 13221798021) (lf 117656804573212) (lf 13221798021) (lf 13221798021)) (node (lf 855780697969082534) (lf 954862083492184116) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 7449731143) (lf 7231871349203642138632) (lf 7449731143) (lf 7449731143)) (lf 132506990543024)) (node (node (lf 14161240211) (lf 1117004866834595916) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 954875277631717452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 7453250294686092181516) (lf 122610110881991) (lf 122610110881991)) (lf 16510599358)) (node (node (lf 1335331) (lf 981902372551442460) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1053968763756265568) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 7674611236765148987428) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244331)) (node (node (lf 57728185999369) (lf 131948912312360) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638143113) (lf 1103478677137915946) (lf 15638143113) (lf 15638143113)) (node (lf 66527500738601) (lf 8191246182614638837816) (lf 66527500738601) (lf 66527500738601)) (lf 3359063))) (node (node (node (lf 106507) (lf 136348502523944) (lf 106507) (lf 106507)) (node (lf 3557187619) (lf 8855491096656953032756) (lf 3557187619) (lf 3557187619)) (node (lf 16174948559) (lf 828737105609293832) (lf 16174948559) (lf 16174948559)) (lf 2023603)) (node (node (lf 10256632915856606773254) (lf 1026940568519524363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 963886874932985940) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 6051207677487115059220) (lf 66526426882133) (lf 66526426882133)) (lf 3178761)) (node (node (lf 55528357437477) (lf 1117024657037197340) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 1103472077786349576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 55531981545509) (lf 6789194543922755797030) (lf 55531981545509) (lf 55531981545509)) (lf 3506485)) (node (node (lf 129205167022243) (lf 7896026213243641315372) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 1103509464403476536) (lf 129206375243971) (lf 129206375243971)) (lf 1117024664621465828) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 1053944579064422562) (lf 7822257251347178405932) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314768067) (lf 1103492972534120516) (lf 129207314768067) (lf 129207314768067)) (lf 1630363545428901930)) (node (node (lf 42334217805837) (lf 1026915279751708683) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 8855274924974350483510) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 8560262102494514708488) (lf 6107603027) (lf 6107603027)) (lf 2040053)) (node (node (lf 12282159251) (lf 1117012562409111563) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 8412697198885266473044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1549304248956297302) (lf 6493992585651732906004) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326217)) (node (node (lf 125906229436579) (lf 981879282806915112) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1103490769484300296) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727093284) (lf 8560081975002093977638) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178809))) (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 9150548925446248644652) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 1103509466953613406) (lf 121510062301387) (lf 121510062301387)) (lf 15906676909)) (node (node (lf 647179) (lf 1080962874132037643) (lf 647179) (lf 647179)) (node (lf 101716973625493) (lf 1035927976699232310) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 666609718046916620) (lf 46734814781461) (lf 46734814781461)) (lf 2023639)) (node (node (lf 1777813) (lf 1117019159478976523) (lf 1777813) (lf 1777813)) (node (lf 34638576148527) (lf 8855419057754612645974) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 7674584207470803320854) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 88859811120685952419553286) (lf 963870381587218472) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504854511622) (lf 1103483073708097556) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808365639) (lf 7674737338654227218470) (lf 61029808365639) (lf 61029808365639)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 7896026217641687826484) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 7674521149379438624776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584210993)) (node (node (lf 1543675923) (lf 102261024309259) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 9150566947541339553850) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106587207) (lf 8560027917512914272268) (lf 48934106587207) (lf 48934106587207)) (lf 2007277)) (node (node (lf 15944730714125) (lf 98962489376796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 1080983764853325914) (lf 1564861) (lf 1564861)) (node (lf 53332690001951) (lf 7453232287984164061210) (lf 53332690001951) (lf 53332690001951)) (lf 3162407)) (node (node (lf 57728185999399) (lf 117654187327528) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564253833) (lf 134701181157412) (lf 14564253833) (lf 14564253833)) (node (lf 1108013067185733798) (lf 7969876242132420296752) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3178833))) (node (node (node (lf 1122439) (lf 136347495137291) (lf 1122439) (lf 1122439)) (node (lf 11215841098488869093392) (lf 981883681256456244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13893198023) (lf 747672312316477448) (lf 13893198023) (lf 13893198023)) (lf 974899)) (node (node (lf 10182981046450943836164) (lf 1026937269984591883) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 9150566957436944203852) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068487) (lf 7231952416195958210572) (lf 135804653068487) (lf 135804653068487)) (lf 3187075)) (node (node (lf 11476967587) (lf 125351037239324) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1117024657037197408) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 7969786163542802956324) (lf 6913024035) (lf 6913024035)) (lf 3506477)) (node (node (lf 90067113590792198824411146) (lf 1117018059967332392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874766020744) (lf 1103492971191943216) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13282196226605860044840) (lf 8560262128882793775160) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342681)))) (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 8043699245025388494892) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173263995074) (lf 134703328641092) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 129758144512170)) (node (node (lf 112711552835717) (lf 1116987273641295883) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 7896161326730020814902) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 6124985642184786214924) (lf 6107586579) (lf 6107586579)) (lf 2023543)) (node (node (lf 963870385950048390) (lf 126450683084811) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855787295844221098) (lf 1053958868151566420) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711885015) (lf 6494001592850987663380) (lf 16711885015) (lf 16711885015)) (lf 3326221)) (node (node (lf 125906229436549) (lf 1080958476085461032) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369674949) (lf 134699302109192) (lf 15369674949) (lf 15369674949)) (node (lf 128108474179749) (lf 7305739406784581795878) (lf 128108474179749) (lf 128108474179749)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1026915279752134700) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 6493884492663606050824) (lf 130305886871749) (lf 130305886871749)) (lf 62129856929871)) (node (node (lf 81605370723245044590002182) (lf 954863185621057590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9002857884217955877012) (lf 8486529194683838267446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 6272586616372495335436) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577650871)) (node (node (lf 1777849) (lf 1117024658043895920) (lf 1777849) (lf 1777849)) (node (lf 1432179319744348190) (lf 1053959967663194198) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245001371) (lf 7305658333195195957270) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 1035923583015338118) (lf 1080963973643681832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430101703) (lf 1103490770423824406) (lf 14430101703) (lf 14430101703)) (node (lf 108203214755541699262988326) (lf 909818391576526886) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 8855256909476329340980) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 6789140484234552836104) (lf 5436465223) (lf 5436465223)) (lf 7583965233)) (node (node (lf 10403094675) (lf 1080966172666970123) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1080966172667281466) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426915254343) (lf 6789149493632830849036) (lf 65426915254343) (lf 65426915254343)) (lf 1810621)) (node (node (lf 156132597465100) (lf 1116994970222805020) (lf 156132597465100) (lf 156132597465100)) (node (lf 12685090993) (lf 9150621008329054142554) (lf 12685090993) (lf 12685090993)) (node (lf 14967070935) (lf 6494001601647080685604) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 57727649128485) (lf 1026940568519524392) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027366537) (lf 1103489671985922086) (lf 14027366537) (lf 14027366537)) (node (lf 66527500755045) (lf 8560262124484747264048) (lf 66527500755045) (lf 66527500755045)) (lf 3342673))) (node (node (node (lf 1122313) (lf 112155286634507) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 1053941275965521972) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 7305703361494888349704) (lf 1712209) (lf 1712209)) (lf 1666396739890462770)) (node (node (lf 117110136283283) (lf 1117009264881107028) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 1080976068271931468) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 8560117989505461846028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260675)) (node (node (lf 12013854883) (lf 136347495694364) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 9150666049822886068324) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 8560118002699601379364) (lf 15369789603) (lf 15369789603)) (lf 3244337)) (node (node (lf 129204361732267) (lf 1117024657037197352) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 134701986463792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 909835983762571334) (lf 15638257893) (lf 15638257893)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 1351104630041640972) (lf 8043735273822407524396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 134703462858822) (lf 44535388921869) (lf 44535388921869)) (lf 16175177963)) (node (node (lf 13691617421) (lf 954862082686615563) (lf 13691617421) (lf 13691617421)) (node (lf 31339638464533) (lf 8412679167994082541622) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 7010429357724455305228) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 1237129) (lf 136348502524000) (lf 1237129) (lf 1237129)) (node (lf 855786745484361882) (lf 9150611997831264501844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2040025) (lf 7305658332095684329492) (lf 2040025) (lf 2040025)) (lf 3260687)) (node (node (lf 1026919682161262724) (lf 98962489376808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 1103489670241091596) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 8191183122324250886182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162431))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 1116987273641721900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 5682263782215928414216) (lf 114912724033677) (lf 114912724033677)) (lf 110620845065368920025317422)) (node (node (lf 13825851526) (lf 100062001020939) (lf 13825851526) (lf 13825851526)) (node (lf 34638441930791) (lf 9150666024534118629430) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 693631315811188748) (lf 119311307415701) (lf 119311307415701)) (lf 8120901689)) (node (node (lf 50031738724379) (lf 6442778652) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 9150611998930776129622) (lf 1564859) (lf 1564859)) (node (lf 990912328639266970) (lf 6789167513528898502678) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 26940786663461) (lf 1116994970222805032) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027382981) (lf 1103473179177041956) (lf 14027382981) (lf 14027382981)) (node (lf 135805324288167) (lf 8560289140584953397286) (lf 135805324288167) (lf 135805324288167)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 126452897726475) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 918833286473154612) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 6272640657369000624136) (lf 6375989323) (lf 6375989323)) (lf 132506789224625)) (node (node (lf 12013723795) (lf 1026932871938015243) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9150639005135377612858) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 8560036924712169029644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2015422)) (node (node (lf 4228112407) (lf 116554675683356) (lf 4228112407) (lf 4228112407)) (node (lf 104466222612656) (lf 1053967664244621408) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690018385) (lf 7969741127546529169444) (lf 53332690018385) (lf 53332690018385)) (lf 3522857)) (node (node (lf 31339370061833) (lf 125351037239336) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638143185) (lf 1103500667102363686) (lf 15638143185) (lf 15638143185)) (node (lf 66527500754985) (lf 7969876246530466807864) (lf 66527500754985) (lf 66527500754985)) (lf 3473749))) (node (node (node (lf 1188972292462395396) (lf 125351036780555) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078771728) (lf 792708308590264328) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007219)) (node (node (lf 117110136283269) (lf 1117010364392734806) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 9150621000632472748108) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 8560199054298754662412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 1351717) (lf 1080990361923141660) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1103458883646619656) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 7305676356389798494246) (lf 15772442819) (lf 15772442819)) (lf 3391797)) (node (node (lf 102816082649251) (lf 9150395803058917769260) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416455883) (lf 1103496270263746616) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145189) (lf 8560262142076933308496) (lf 16175145189) (lf 16175145189)) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 8634031084182186917932) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104460) (lf 1103509466014089296) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175177957)) (node (node (lf 253969) (lf 98965106982964) (lf 253969) (lf 253969)) (node (lf 1387139475112755220) (lf 981884780768084022) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569875) (lf 7674512144379207122956) (lf 14698569875) (lf 14698569875)) (lf 16712130791)) (node (node (lf 14563860617) (lf 1117018059967332359) (lf 14563860617) (lf 14563860617)) (node (lf 1548469) (lf 9150666041026793046100) (lf 1548469) (lf 1548469)) (node (lf 1558297154224275482) (lf 8560117993903508357140) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 30239724216359) (lf 1080962874132037672) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 134699570544652) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 8560145025396877279270) (lf 57731273482311) (lf 57731273482311)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 6051207670890045292552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385)) (node (node (lf 3288473609) (lf 918836583665713163) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407855654) (lf 8412670162993851039802) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 7305649320498383061004) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521933496)) (node (node (lf 14631002258) (lf 136347495235612) (lf 14631002258) (lf 14631002258)) (node (lf 12819325111) (lf 9150666042126304673878) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 6272640667264605274138) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 31339370061863) (lf 116554675683368) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564335815) (lf 1103490771363348516) (lf 14564335815) (lf 14564335815)) (node (lf 1108013067185963206) (lf 8560118005998136262698) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3375437))) (node (node (node (lf 73735) (lf 9060483100) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 8412670159695316156468) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 7305658325498614562824) (lf 7449862223) (lf 7449862223)) (lf 132506722107568)) (node (node (lf 7748434236364146507923) (lf 1117004865827602443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9150539935839179931724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 7969759128750899150860) (lf 135804250415303) (lf 135804250415303)) (lf 991345)) (node (node (lf 2617548835) (lf 117654187327516) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1080990361923141728) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 7969759141945038684196) (lf 1859683) (lf 1859683)) (lf 3260715)) (node (node (lf 89464347826477860678582308) (lf 136347495694376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1044953874766020804) (lf 1103483075587145776) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 66528037642281) (lf 8560181064089500958776) (lf 66528037642281) (lf 66528037642281)) (lf 3408215))) (node (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 9150639001836842729524) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 7969876220142187741192) (lf 16174948557) (lf 16174948557)) (lf 1859795)) (node (node (lf 10256777031044682629126) (lf 1035947767908483083) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 8412679184486756958292) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 6125012668180596998164) (lf 66526963769431) (lf 66526963769431)) (lf 3211529)) (node (node (lf 55528894308389) (lf 819749693805658152) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565911115702276) (lf 1103473177297993736) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57731139018789) (lf 7231916401692590342182) (lf 57731139018789) (lf 57731139018789)) (lf 3522869)) (node (node (lf 837765199746654370) (lf 8043600165833586163756) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314784459) (lf 1103490773108179006) (lf 129207314784459) (lf 129207314784459)) (lf 1925227) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 837764095133827116) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 1103496271069052996) (lf 981897982156300482) (lf 981897982156300482)) (lf 1630361895557480490)) (node (node (lf 80999653353768227677749252) (lf 1053936877918584843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 5534689831825006821388) (lf 6107619411) (lf 6107619411)) (lf 2007269)) (node (node (lf 14429642899) (lf 125353386082400) (lf 14429642899) (lf 14429642899)) (node (lf 105015911276699) (lf 9150566961834990714964) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248956297300) (lf 7305649324896429572116) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3178765)) (node (node (lf 99517413499013) (lf 94564442800168) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 1103496267042521096) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 792724801264680998) (lf 128108474425509) (lf 128108474425509)) (lf 3277113))) (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 981879283209945132) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 134705744560232) (lf 130306155323595) (lf 130306155323595)) (lf 15906480301)) (node (node (lf 385055) (lf 1116991672695062580) (lf 385055) (lf 385055)) (node (lf 103915996881045) (lf 1053942375477149750) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 6124994649384040972300) (lf 48933972254741) (lf 48933972254741)) (lf 2023607)) (node (node (lf 12416360585) (lf 1080992560946429963) (lf 12416360585) (lf 12416360585)) (node (lf 34638576148511) (lf 9150566962934502342742) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733373595) (lf 8560027923010472411158) (lf 121510733373595) (lf 121510733373595)) (lf 3211543)) (node (node (lf 88859811120685952352403462) (lf 100062001020968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 1103496267847827476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 7969885243834116915238) (lf 56631493189671) (lf 56631493189671)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 819754094670823476) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898083468) (lf 6125012661583527231496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856716849)) (node (node (lf 1812111379) (lf 1026922976333217803) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1026922976333529146) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587159) (lf 738667312084975628) (lf 48934106587159) (lf 48934106587159)) (lf 2007229)) (node (node (lf 156132597514260) (lf 1116991671687872540) (lf 156132597514260) (lf 156132597514260)) (node (lf 12819308721) (lf 1117012562409160794) (lf 12819308721) (lf 12819308721)) (node (lf 105784551419033653416149022) (lf 6789167515727921758234) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559)) (node (node (lf 57727112241161) (lf 1026938369496236072) (lf 57727112241161) (lf 57727112241161)) (node (lf 15637995657) (lf 1103475378334548006) (lf 15637995657) (lf 15637995657)) (node (lf 1108012517094375590) (lf 8560181059691454447664) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211601))) (node (node (node (lf 1237127) (lf 94560953106443) (lf 1237127) (lf 1237127)) (node (lf 91882494582086001678942224) (lf 9150566944242804670516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14966972619) (lf 6494019600652427411464) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 10182981059645083369476) (lf 1035944471588290644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 1026932871938179148) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976533143) (lf 7453313345080875483148) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 12013838499) (lf 126450683084828) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 8855473108646722584676) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 8560081973902582349860) (lf 15504023779) (lf 15504023779)) (lf 3522861)) (node (node (lf 90068884478223274941366282) (lf 1080990361923141672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874766004360) (lf 1103496269726875696) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 13282196226605860028456) (lf 8560289150480558047288) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 8633995055385167888428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212802) (lf 1103496271203270726) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 129758144315562)) (node (node (lf 11543879812) (lf 819754091852234763) (lf 11543879812) (lf 11543879812)) (node (lf 12550824083) (lf 954863183003811894) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 6272559594774731063308) (lf 14430150867) (lf 14430150867)) (lf 8121147495)) (node (node (lf 1237141) (lf 128649974775819) (lf 1237141) (lf 1237141)) (node (lf 855787295844221082) (lf 1080980466318442580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777879) (lf 6789149498030877360148) (lf 1777879) (lf 1777879)) (lf 3162383)) (node (node (lf 810742502000967812) (lf 1116987273641295912) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14295801989) (lf 1103463281961631756) (lf 14295801989) (lf 14295801989)) (node (lf 130307497435301) (lf 7453313359374526644262) (lf 130307497435301) (lf 130307497435301)) (lf 3473723))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 1035922479141093420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 7453115184498247565320) (lf 112713566560397) (lf 112713566560397)) (lf 61030076833871)) (node (node (lf 1433735) (lf 954863182198259723) (lf 1433735) (lf 1433735)) (node (lf 9002857885867424645268) (lf 9150611981338590085174) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531272257522401300) (lf 7305604284502109274124) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2039929)) (node (node (lf 972878684649324680) (lf 1117024657037197323) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732412989545260630046) (lf 1080981565830070358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867210) (lf 7674593214670058078230) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326231)) (node (node (lf 1035927981061849222) (lf 1116992771199516712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503843527) (lf 1103500666028621846) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643271) (lf 7969930279830390702118) (lf 128108608643271) (lf 128108608643271)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 9150404814656219037748) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 7305649318299359805448) (lf 6376005711) (lf 6376005711)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 1116994971229945914) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1116994970223116346) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 7010510422517748121612) (lf 48934106488855) (lf 48934106488855)) (lf 134156258083004)) (node (node (lf 2080595991) (lf 1117004865827602460) (lf 2080595991) (lf 2080595991)) (node (lf 1548473) (lf 9150639022727563657306) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 6789149506826970382372) (lf 14967070927) (lf 14967070927)) (lf 3326247)) (node (node (lf 31338833158153) (lf 1035947767908483112) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638143173) (lf 1103490771497566246) (lf 15638143173) (lf 15638143173)) (node (lf 57731273498665) (lf 8560145035292481929272) (lf 57731273498665) (lf 57731273498665)) (lf 3375445))) (node (node (node (lf 9740061023700435124228) (lf 116557292929064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174686383) (lf 1080962874132398132) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 7453277314084833198088) (lf 62128917192781) (lf 62128917192781)) (lf 2023669)) (node (node (lf 12147925125) (lf 1117009263874179083) (lf 12147925125) (lf 12147925125)) (node (lf 1515703) (lf 1117004865827766348) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571222) (lf 7453340366678639755276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3285391)) (node (node (lf 15235080355) (lf 1035953265466703900) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 9150639029324633423974) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 828752498772082724) (lf 15772475619) (lf 15772475619)) (lf 3309873)) (node (node (lf 102815948431523) (lf 7822230229749414133804) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 1103489673193881656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 8560262136579375169606) (lf 16175145191) (lf 16175145191)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 1351106279510409228) (lf 954857685445673004) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 1103496271471706186) (lf 42336231399437) (lf 42336231399437)) (lf 15906726117)) (node (node (lf 112161729912964) (lf 963869285364187188) (lf 112161729912964) (lf 112161729912964)) (node (lf 1387139475112869924) (lf 8486466144289054965814) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698602707) (lf 7231790286609372577804) (lf 14698602707) (lf 14698602707)) (lf 7986798647)) (node (node (lf 1515671) (lf 136347495694347) (lf 1515671) (lf 1515671)) (node (lf 1548475) (lf 8855473099850629562452) (lf 1548475) (lf 1548475)) (node (lf 1794139) (lf 7453232284685629177876) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 8412526040113556504708) (lf 1026919677798285352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1103490769752735756) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 8560118003799113007142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 8855464070661142249516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 6051198663690790535176) (lf 121510062301325) (lf 121510062301325)) (lf 13503521126143666798638)) (node (node (lf 1140957193) (lf 1026920777309929483) (lf 1140957193) (lf 1140957193)) (node (lf 34638441930775) (lf 9150503897146556252218) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 6125057699778824273932) (lf 121510330671253) (lf 121510330671253)) (lf 66527500640313)) (node (node (lf 85232590831888008332066826) (lf 125351036780572) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564855) (lf 8855473100950141190230) (lf 1564855) (lf 1564855)) (node (lf 999919527894007962) (lf 8560117995003019984918) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083)) (node (node (lf 31338833174565) (lf 112156629106728) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564253893) (lf 1103478676735262756) (lf 14564253893) (lf 14564253893)) (node (lf 128108608413863) (lf 6789194546121779052586) (lf 128108608413863) (lf 128108608413863)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 100059182235659) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 9150503893848021368884) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 6494001586253917896712) (lf 7449731147) (lf 7449731147)) (lf 132506990739664)) (node (node (lf 14161207443) (lf 1053954470104891403) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9150666026733141884986) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 747674511339733004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16510599358)) (node (node (lf 6375596055) (lf 1053958868151468060) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1080989262411497568) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 8560036937906308562980) (lf 6510338129) (lf 6510338129)) (lf 3162411)) (node (node (lf 57728186064937) (lf 126450683084840) (lf 57728186064937) (lf 57728186064937)) (node (lf 14564335753) (lf 1103509463195516966) (lf 14564335753) (lf 14564335753)) (node (lf 66528037642341) (lf 8191237175415384080440) (lf 66528037642341) (lf 66528037642341)) (lf 3490133))) (node (node (node (lf 1188972292932182022) (lf 126452897726504) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3691421747) (lf 8855473082258443518004) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 7453313342881852227592) (lf 14027448525) (lf 14027448525)) (lf 2023651)) (node (node (lf 954862087049461892) (lf 1117010363385823243) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2039993) (lf 9150639015030982262860) (lf 2039993) (lf 2039993)) (node (lf 1777753) (lf 909804097925365772) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 55528894275619) (lf 1117019159478976540) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868503918561476612) (lf 1103463281693196296) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442787) (lf 7969759143044550311974) (lf 15772442787) (lf 15772442787)) (lf 3424565)) (node (node (lf 129204361715875) (lf 7527091331768779194412) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509478091) (lf 1103500668310323256) (lf 129206509478091) (lf 129206509478091)) (lf 16712016101) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 9150539918246993887276) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495237412451287052) (lf 134704133947472) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175177933)) (node (node (lf 385041) (lf 98962489376779) (lf 385041) (lf 385041)) (node (lf 101716973740197) (lf 8855419040162426601526) (lf 101716973740197) (lf 101716973740197)) (node (lf 8043744303020015894674) (lf 7969660049559096819724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775)) (node (node (lf 14564139159) (lf 1117018060974129252) (lf 14564139159) (lf 14564139159)) (node (lf 1548461) (lf 981902372954128470) (lf 1548461) (lf 1548461)) (node (lf 1558297154224209946) (lf 7674755343157132083220) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227925)) (node (node (lf 56628540153895) (lf 1116991671687872552) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027664488512300269574) (lf 1103472078591655956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616135) (lf 7305793449980110340134) (lf 61029942616135) (lf 61029942616135)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 9150638997438796218412) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 6124994647185017716744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856913489)) (node (node (lf 5435957257) (lf 954865381221548043) (lf 5435957257) (lf 5435957257)) (node (lf 93696104703966975552176150) (lf 9150539925943575281722) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 7453223273088327909388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521802424)) (node (node (lf 14631256219) (lf 94564442800156) (lf 14631256219) (lf 14631256219)) (node (lf 12819325103) (lf 1026940568519573594) (lf 12819325103) (lf 12819325103)) (node (lf 121510666338508) (lf 6789149501329412243482) (lf 121510666338508) (lf 121510666338508)) (lf 3473693)) (node (node (lf 26940786663433) (lf 1026937269984591912) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638077639) (lf 1103496268921569316) (lf 15638077639) (lf 15638077639)) (node (lf 1108013067185963174) (lf 7453313364872084783152) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3440973))) (node (node (node (lf 188423) (lf 125351036682251) (lf 188423) (lf 188423)) (node (lf 26941189365801) (lf 9150539922645040398388) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448523) (lf 7453232278088559411208) (lf 14027448523) (lf 14027448523)) (lf 1085497268139327664)) (node (node (lf 1220629) (lf 963886877550231636) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 963882476886474828) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 7453277316283856453644) (lf 119311441649815) (lf 119311441649815)) (lf 991329)) (node (node (lf 2885984291) (lf 1026938369496236060) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1117019159478976608) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 6789194542823244169252) (lf 6913040483) (lf 6913040483)) (lf 3375405)) (node (node (lf 89464347826474012186542088) (lf 1035953265466703912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 972891882010476680) (lf 1103486374122078256) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13282196226605860044900) (lf 891813888671662136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178841))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 9150666023434607001652) (lf 12282405043) (lf 12282405043)) (node (lf 131955422773452) (lf 7969885227341442498568) (lf 131955422773452) (lf 131955422773452)) (lf 1859763)) (node (node (lf 10256777044238822162438) (lf 1053962166686400523) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629418) (lf 8634040113371674230868) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769429) (lf 6493947549655459119124) (lf 66526963769429) (lf 66526963769429)) (lf 3227913)) (node (node (lf 55528894341157) (lf 837764092583575592) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 1103478674856214536) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727339076) (lf 7305703377987562766374) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359031)) (node (node (lf 1053937981860438178) (lf 819749696624312364) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 120410416439491) (lf 1103500668712976446) (lf 120410416439491) (lf 120410416439491)) (lf 61030076604459) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 8412553061706957799468) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576194228418) (lf 1103500669115629636) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 129207851638955)) (node (node (lf 81000833945388945089052676) (lf 1080958476085461003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 918834385984782390) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 5682263784414951669772) (lf 5839151171) (lf 5839151171)) (lf 2007253)) (node (node (lf 14429905047) (lf 125351037239307) (lf 14429905047) (lf 14429905047)) (node (lf 105015911211163) (lf 1026937269984690260) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 7969732111551181389844) (lf 14564384981) (lf 14564384981)) (lf 3195149)) (node (node (lf 125906229502117) (lf 1026915279751708712) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295867589) (lf 1103500665089097736) (lf 14295867589) (lf 14295867589)) (node (lf 125909316706469) (lf 7010591501604692099110) (lf 125909316706469) (lf 125909316706469)) (lf 3359035))) (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 8412697176895033917484) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 5460866824533992112136) (lf 114912724082829) (lf 114912724082829)) (lf 8855504637150434525356)) (node (node (lf 647199) (lf 1116991671687872523) (lf 647199) (lf 647199)) (node (lf 9002857885867424759972) (lf 1080963973644025910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522516036) (lf 7453160222693544607756) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577781975)) (node (node (lf 1515657) (lf 1117021359509012586) (lf 1515657) (lf 1515657)) (node (lf 11732412989545260630046) (lf 1026938369496318038) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066955) (lf 6494001593950499291158) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 127005875364007) (lf 1026920777309929512) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036163) (lf 134700107415572) (lf 14430036163) (lf 14430036163)) (node (lf 61029808136231) (lf 8560181054193896308774) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 8412535051706494795828) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (lf 7584161873)) (node (node (lf 1812127763) (lf 1035930175722176523) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1035930175722487866) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 6272640659568023879692) (lf 52232775721031) (lf 52232775721031)) (lf 1941725)) (node (node (lf 156132597514252) (lf 100062001020956) (lf 156132597514252) (lf 156132597514252)) (node (lf 1564857) (lf 8486529214475047567450) (lf 1564857) (lf 1564857)) (node (lf 12913153249393488019486) (lf 7453250302382673575962) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227943)) (node (node (lf 31339370061861) (lf 1117010363385823272) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564335813) (lf 1103478676869480486) (lf 14564335813) (lf 14564335813)) (node (lf 1908841) (lf 891809490625151024) (lf 1908841) (lf 1908841)) (lf 3244369))) (node (node (node (lf 1368199) (lf 98959536488459) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795126800) (lf 1026919677798645812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 6789167505832317108232) (lf 14966972615) (lf 14966972615)) (lf 811059)) (node (node (lf 12147925139) (lf 1053958868151468043) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262908968) (lf 1035940071327137868) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 135804116066455) (lf 7674674273965792755724) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 15235063971) (lf 128649974775836) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 7305739405685070168100) (lf 15772459235) (lf 15772459235)) (lf 3178801)) (node (node (lf 90068884532267569981440010) (lf 1117019159478976552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1103500667773452336) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 1044936276002537528) (lf 132506789404901) (lf 132506789404901)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 1351106279510458404) (lf 9150503889449974857772) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 1103500669249847366) (lf 1679437) (lf 1679437)) (lf 1062978719843958954)) (node (node (lf 13691363460) (lf 837768490630152203) (lf 13691363460) (lf 13691363460)) (node (lf 6863008549520194945170) (lf 9150539923744552026166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698586323) (lf 6493920523659648335884) (lf 14698586323) (lf 14698586323)) (lf 8121147479)) (node (node (lf 10134659209) (lf 131950455947360) (lf 10134659209) (lf 10134659209)) (node (lf 855787295844155546) (lf 1117009263874277460) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885013) (lf 7010510426915794632724) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 1026919682631049378) (lf 954862082686615592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15369543813) (lf 1103473177566429196) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041039229124) (lf 7674674288259443916838) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506491))) (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8707709976289488486564) (lf 1053936877919010860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849485) (lf 7969624018563054534664) (lf 121509793849485) (lf 121509793849485)) (lf 13503521126143666995278)) (node (node (lf 1695879) (lf 981884780365135883) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 9150620988537844842550) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 7453178237092054122508) (lf 119311307530389) (lf 119311307530389)) (lf 8121032793)) (node (node (lf 1269787) (lf 94560953106460) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1117010363385905238) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867162) (lf 8560036930209727168534) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162395)) (node (node (lf 1035927981531652230) (lf 102261024309288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503909063) (lf 1103509462121775126) (lf 15503909063) (lf 15503909063)) (node (lf 128108608643239) (lf 8560262118987189125158) (lf 128108608643239) (lf 128108608643239)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 837768493180338228) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 7969732104954111623176) (lf 7449747535) (lf 7449747535)) (lf 132507057856689)) (node (node (lf 14161191059) (lf 1116994970222805003) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 7305658327697637818380) (lf 47834326425623) (lf 47834326425623)) (lf 16577716415)) (node (node (lf 4228112411) (lf 963886874261880860) (lf 4228112411) (lf 4228112411)) (node (lf 1548465) (lf 9150666044325327929434) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 7305658340891777351716) (lf 14967038159) (lf 14967038159)) (lf 3408169)) (node (node (lf 57728185999397) (lf 1053962166686400552) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564237449) (lf 1103492970520854566) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642343) (lf 7453367412465659838520) (lf 66528037642343) (lf 66528037642343)) (lf 3391829))) (node (node (node (lf 1188959098322862084) (lf 9060483112) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174686381) (lf 1116991671688233012) (lf 16174686381) (lf 16174686381)) (node (lf 12396644407632502292496) (lf 7969786148149640167432) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007267)) (node (node (lf 14295408773) (lf 117656804655190) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 7969903243938975268876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3318163)) (node (node (lf 12013887651) (lf 1053967664244621340) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 9150666050922397696102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 6494019617145101828134) (lf 15504007363) (lf 15504007363)) (lf 3326257)) (node (node (lf 129204227498147) (lf 810742497369554988) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 1103490772705525816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 8560262138778398425162) (lf 16712016103) (lf 16712016103)) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3342697) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1103509465611436106) (lf 44535388872717) (lf 44535388872717)) (lf 15906726093)) (node (node (lf 139275) (lf 963869282075574283) (lf 139275) (lf 139275)) (node (lf 1387139475112869908) (lf 8855401025763917086774) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134467) (lf 7305577262904345001996) (lf 14430134467) (lf 14430134467)) (lf 7986667575)) (node (node (lf 1777815) (lf 1053967664244621323) (lf 1777815) (lf 1777815)) (node (lf 12685107381) (lf 9150621005030519259220) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 747678909386244116) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 1026919682631049348) (lf 1035926877187244072) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 1103496267310956556) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 828753598283710502) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309887))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 9150611975841031946284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 6124985639985762959368) (lf 121509793800333) (lf 121509793800333)) (lf 13503521126143398363182)) (node (node (lf 3288473613) (lf 1080963973643681803) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 7896161328929044070458) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 6272631652368769122316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543862660726840)) (node (node (lf 85232590957989897410068490) (lf 126450682626076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564847) (lf 9150621006130030886998) (lf 1564847) (lf 1564847)) (node (lf 14832853205) (lf 8560145016600784257046) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 22542605918217) (lf 1117004865827602472) (lf 22542605918217) (lf 22542605918217)) (node (lf 15637995717) (lf 1103483074781839396) (lf 15637995717) (lf 15637995717)) (node (lf 127008828350631) (lf 7969786166841337839658) (lf 127008828350631) (lf 127008828350631)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 102258473926667) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 7896161325630509187124) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 6789149491433807593480) (lf 6375989319) (lf 6375989319)) (lf 132506990739632)) (node (node (lf 12013756563) (lf 1080976068271767563) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7896161338824648720460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 6789167508031340363788) (lf 119311441748167) (lf 119311441748167)) (lf 1818814)) (node (node (lf 6375858207) (lf 1117009263874179100) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1117018059967332448) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 747687705479266340) (lf 6510288977) (lf 6510288977)) (lf 3195179)) (node (node (lf 57727649128457) (lf 128649974775848) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638077577) (lf 134701315375142) (lf 15638077577) (lf 15638077577)) (node (lf 62129454227497) (lf 7969885253729721565240) (lf 62129454227497) (lf 62129454227497)) (lf 3539285))) (node (node (node (lf 1122437) (lf 131948911853579) (lf 1122437) (lf 1122437)) (node (lf 3959857203) (lf 9150620987438333214772) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 8560117987306438590472) (lf 132505178595533) (lf 132505178595533)) (lf 2023635)) (node (node (lf 1237015) (lf 119853210615819) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9150666036628746534988) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 8560262104693537964044) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 29140078370853) (lf 1117021358502264860) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512599404548) (lf 1103464381204840456) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 8560054953404329705510) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 129205167055019) (lf 7822239236948668891180) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 1103503966845255736) (lf 120410282221763) (lf 120410282221763)) (lf 16712081641) (lf 3293535)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 963864884700430380) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920055308) (lf 1103509466550960216) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16175177901)) (node (node (lf 647185) (lf 1026919677798285323) (lf 647185) (lf 647185)) (node (lf 101716973740181) (lf 9150566945342316298294) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 8191020978444014092300) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 1220745) (lf 1117018059967332363) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 8412697199984778100822) (lf 12685058221) (lf 12685058221)) (node (lf 1558295504352788506) (lf 6125057705276382412822) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277077)) (node (node (lf 88858040197222780681601030) (lf 837769590141796392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106338197510) (lf 1103473178103300116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 7969876236634862157862) (lf 61029942616103) (lf 61029942616103)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 8707800064226900869260) (lf 6493929528659879837704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856913457)) (node (node (lf 5436219409) (lf 102261024309255) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 963872581281824826) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 7674584201973245181964) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9187586568371679461560)) (node (node (lf 119859250946194) (lf 1026915279751708700) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819341497) (lf 1035947767908532314) (lf 12819341497) (lf 12819341497)) (node (lf 1826911) (lf 7231871359099246788634) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 57727649128487) (lf 1035944469373550632) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027382921) (lf 1103500666968145956) (lf 14027382921) (lf 14027382921)) (node (lf 1044962122311188646) (lf 8560118009296671146032) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457357))) (node (node (node (lf 319495) (lf 131948911755275) (lf 319495) (lf 319495)) (node (lf 26941055115281) (lf 963869282746941492) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448519) (lf 7969741112153366380552) (lf 14027448519) (lf 14027448519)) (lf 974947)) (node (node (lf 46732801187861) (lf 116557293027412) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 8855401037858544992332) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631495) (lf 7969786150348663422988) (lf 122609976631495) (lf 122609976631495)) (lf 925793)) (node (node (lf 2886000675) (lf 1117010363385823260) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1080992560946430048) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7305703376888051138596) (lf 7181475939) (lf 7181475939)) (lf 3440941)) (node (node (lf 1400875) (lf 1053967664244621352) (lf 1400875) (lf 1400875)) (node (lf 1044949476048404616) (lf 1103489672657010736) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13282160193960349040680) (lf 7674755362948341383224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227993))) (node (node (node (lf 614411) (lf 94567060471852) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 8043618185729653817398) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8560181037701221892104) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 10256777044239291965446) (lf 1080983764853276683) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814629402) (lf 8855401042256591503444) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1549291054346977364) (lf 6125057704176870785044) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3260681)) (node (node (lf 99517413499043) (lf 954857684640038952) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 1103483072902791176) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727339044) (lf 7453277330577507614758) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408183)) (node (node (lf 1053944579064430763) (lf 8412535047308448284716) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129206509461699) (lf 1103509464806129726) (lf 129206509461699) (lf 129206509461699)) (lf 1630363545429098570) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p30578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e643f147cb8f321f2a3d2c7990f491fe63fc882c902b1fe440a47f590561fd23f0c82b0fc11e1641587848f3f21343cf466b907619aa419c8390cd51bae419866a80331bac00c46e78dce0062370c6e100310c9e17c814f04860c9a739c05f1ce53a26063805d1d113aee0338eba9cc71a6c7314e0f8d06383a2c8c6850b210aae34482aa8353019c0d441b180ce06c20d6c067035906ae03381aa835f019c0d746b98d061ae225cc6870971042e032810a8b1f1a142c745978d0a165a2c9c6850b2516563428594897f1a1c25f44bb8d0e12ea25bc687096d12f634384bc85531a2415442ad8d120ab2153c689054d1aee34186ba8d7f1a0c35f46bd8d061af270cc6891c3137e60338df8845308a43664f058ae600ba781c6170d993c061098eff8eee1d8641887609dfb0c741174efb8c421b3277cc625045d0ec603483b08f2f1fe43cb4c6d837631b277bc6cb06a531b60e08c6c8f731e643dc472f90961cba77ac02d07313bce0b081908e270ebc27740ab8e2602aa745c45f01651d0e23080b28e4f1d0c044471f90561c7a388c05b0156016c388883d0e4e3a2a778c64508e13bbe3d386f88ddf016c03f86ef1db53b5641a880e8f570d6c769470d81561c4441e87ab0e1a212c37c8ed51db13bb602d8eec80eb016c03a4eed8df201d2739c2411ce53bae3d487b5909a1ed2774c24d016501c602d80ab0e1a212c37c8071000e39d2773c05b1dcd3a460558e9101f53b9e037800907393b96033824f01653b8e02d8ed481f30ae407c4ee18aee064276fc03301113b7608a82d49db7112402d835b073d3b6602d839e9daf1f0c2384ed5801201ba38bc71701553b4e2fe83ee9da31bf43e346e980b61ba2767c70d015539d673a81a0906b213c41a866a9d9b016c0db803700d93b2e37e876a9cff39bc03a474b80b600e403740f980b603e43fc874b033e004c0038e7e81f3016c380872b01f11e5641587949d07194c13846e5803202ac74186e48f4320f43d047b18f321ec272fce5f1d611d0e3a180aa9d93014410f8ec782c60632387c70f0155277e0b089de9d8b016c05a808500de3b0e37e870883c70be40f14ec1890a150428d4e6980ce39a275fc07d03c51dce42787728f13213c3c44ebd8f961e643854ea7844a3a9a75dc24f03513ae63bb875190621d42379c6f30fa939a61278e688fcf213c3f34eb7821a0b5a38ac71501551f3e42787ce9d6b09dc14b4eb384ee0bfa758c27705291c6e38d884d0df53abe099878784ee1e1a3aac84b0ea93ab60af85a703491d1e41e87468dfb20f437e4eab80ba02ac74881008f0f0a5472a82fe8ed321443c347578eae1da413247738ee60a52383c84d0e0d39c673882649d5315fc73cc66b1cf22002753c05101193a6e03e805f02be3a6c0f287451d4b21343ab4e8f80be3a6a3a1c70d10961c12378c04701191bbe3d880ab0de21c5a371c7430e961b8c37786f90f5e3a3a751c71101551ba6055870d0e221b8c37486f90f563a3e74780709d4302ac1cf87111d3f20f43d54e9d8e961fe43d74e9b82be068274cc35b09a20e92376c05d0dd903e6036800501f1099e13380aa8ed321343b44e9780ba03e274ac45d01651bb637680aa9d2720f43934e918e4e20f438846ed8dda1c4a133c71504ce1db6377876c9d1f00241cf472390961c8a746c06d1cdf02ac73786f893bf095c03382c303511cd641587348e5305f44ef46ed8dda1ca407c4e8b83520abc07c4e89829a03e2743c84b0e851cc642687309d0b058c10147a790961e9a741c84d0e1d3a06394882b0e9139fe07c806d1cfb1c8c42586f89cf7213438d4e7990a220ca73bc6ef0e95206e427881a9ceb1d2c05586ef0e29065e12a81fe831f063c00f81969ce7057c0cf4e7181561d9c737c84b0e1939b6027808c9cd7019c12b8e6982c206a2733c021005a06323c0c687070e14ec25b46f58dea1e0272ace550f0d39960b5816d0d01398e341850f0bde1ae2379c6f3108d398609981449cbf210472ec84f0ee5396e344827d0551396634f868305de1af272bce15005d1df6428877c9cab21443b84e53890612a2728c275033a0aea41bc8370cd51cee39d87d190861f423f2c7e510a21cda727c6990da51bde37b87e50a31393628d82ff1c971fb43ff878e9c931f34723c8510fc9391609983029c871a0c2fb86b89c83146c71fc66b0fd2210c41b47d990a21f6271ec73b0eeb210c3ba4e3b84da02ca71cc4850a3538de12a81fa9c6b094c0fe448b8906122c1ba80190f3a212c3704e338c2e14e41fd843a9c631a142c786c7096d38be24084a69c5b058c715c25503f938a6199830c9c4f139426f80da89e30d942784e2588c60d942064e2386320c423c9c84b0f25388618e86cc9c3f154470b84ee800300240028001089613341ce80fb1c3b1eb470dc82b0e5116b62d685b10d01386618b827f054d385e35185509c2b05940b386809c2711942064e1188c21542707c69b0d7d38363518b2e8fe3212c3f846c18d061b02705c6830d321af20bfc0e702fe00ba278c463080913ae278867709d538261af84211c0f11742024e058316060c0174e0382d207ea401c84f100538061f4851e9bff036409d4dfd8cf619dc2dd4aff95fe2c3427c8b2c95ff13ec27e8afe9bf71244249802e9bf305a412981b09bef15046fac4850a31) (ReplayFast.packedGroup 6 0xf826c2c5fd1b09410e3ec84d4a08315b4308503f8bd6163a81ec6a10da540ee19086d2a0730c6c1534ed5833a3b5281bc2410ffd40d634c85f70d751af634c85130d7940ce1b99031906640be3ea84a6a05b1f54419502b8c361b32814c57f204f201c3bb502584ea0a5a811c6a70e25408631b87f90e29407e0bc901d8abe15fa80dc5d70afd40661f48518a02f05ec0ce8d1ea02b157c0f0901387d21812808c4a9201f0a5c806c77b0fad402e2428e00a01314fc36a5007900e15f2802c1791f813bde08a8ef69ed311447b450038f121dfa7ccc6891f3120b6019806f1d8620b2800c25302d206aa7ffcffd02c23aec354818d06920d3c13e8eb705513ff61278ff882df05bc0b886809ff701f411d87149ff305840d54ff788a20d6c1d28eeb07dd3fd622a835b0b4e0e926a1c0c71d2134fe6a184151a7d3fce2a985469fe3184c3044fef849a085c7f6c16303f53fae7f58c710382360a68dcceb0076346a7f5c1d50376074c6304fe98abe16027f3c413082232527f2c6110c2e10127b2c44b1eca0e8a3abc5fd0ead3f8e20980869fc31ecc31a4fdf9d86021238fc0430e3d3f762fe86349fb709540594fd99c4a13c47ebc6170c153f5605d806e8e37129438d806e9fa7152c0a04fd184a202ca38dc71b01c53f3e01a806e9d2301747484fcd80b200ba7e5c23b02ba081c0f24fc988b216741cf4fc78c8a09a27e2c0d102153f0e12782709ef3020c20f8f7902910a16197828506153f062ae857e9f7f120427b84a89f7b20344004ea98aba3aa27ddc0f11f730bc41544fb7892a14ba7dac387097d3ece24787809f63123c25b4faf8c261b327d6c2f50d793eae3bd82949f5319f42ca4fa78a6e123c25c4fa58f9e200c2be8665094d3e8e24784bc9f43061c1554f9f8be6163a7cec2f105593e6e24684b89f330c6c3664f9790321d727cac3910b293e4e72a8eb49f23159c3044f8f8a720fec2964e31871638c2485c56b0ad200ba180c30112153e3633686d09f171d843c64f8981be0522491c765042523ee0f8860a918f07c4185485384de1962180c92310a601ec03f807d0da21b4c29f832106660cdc46383010f1e1fb428e88fb0a9a02ca7c3c27706053e0603f80791f013e1603f807d1efd3e0e19986d292471a6436e89229f0311b420d4f7f8abe18127bec61f1c413dee241851e9ef31efc39e4f778d461b627bac05f0f5e3a7c73b8ea3001e06827b9c28f1ee300740c64f6f8a7214ca76aced50b513db6029808e9ed71c1c3d44f6986b63d9e1cf8f659dde01b2229c05d09a2114c70e81009ec71a2434281929ec300e405d81d700d93d7e2b686088e4f02dc20a803f0e4d3d7601c839f1eb73bbc0374f59808e023a7abc0d102713d562948dfe9ea71a8c3694f5182a60ae474b4f4f8b160e641e6853709713d3606581389e9702e401f84170111178e35a85e29e2f185478b4f49827204f406c852c8eaf081c0ae87569e8f1be40364f45806e01b2782c5751e090da635286d086cf0da41b386809db33b6417e4f43806e01ca7a0c34f0d9920de01988369e7f09f41534f3d88ce0ec21a5c34b0d993cee019841700de3ce676180869e6f1c0c3e584729e6b185c3074f338ace163a798c6130c193cbe03280b29e5b02d4019806e9e5709147514f29806e01ba793c2510e853c96283848d0f013c8e1ab839c9e4318743664f1f8f321d3278ec0c902150106020829301c13c6e00b839e9e3308f42cf863f0c653c5e2b3860e9e2b184c3074f1384ee0bf2788c417010d3c3e29d84b89e1b0a740c94f0b81f63a040d24f098c9a1b32783c435011d3bc634186cc9dbf13440804ed98f2219aa38fc4a501c5006638f80189daf0d741d84ed3898216641d84ecf8a761b32762c6eb0ee13ab61ab839e9d3b117c1d842318d461b42116c2310d9208b274dc47b0cb91d5e11d875703c93a663ff8ed69ceb1be40374851810a212c384484f8dfa01d237ac6f50cd50d8e37f806e86c30d8c1b08680845701441158439012108a61158228909b1df43b8484b8dfa01b216dce770e0201d2169c2d30cf20b6a421ce9d073d0b9e35a82e68e23019c388472780f21c9a245c05f1ce91226244848a8ddf02fc77846e388a21bba0bfc0610dc503b6076817e83c701f40f1483d817a11ba41dc07f1da51eae03f87aa8a93116c2a4483980c23ab2229c4531d3120de03c8ec4906301a4745482f88963b62416c0791dbd20ae1208e9a80db016c036407380b601ca037c05b00dd067e02f819e811301e404441e580fa079209ac07b026904de03d8136874301841d0439f80c20e7a042c07901090fb603f83ec873b01841ce43a580c20e921d1c0610745069602f81a48343017c0d041a380be068a080c05d020103ee02e80fa81fb017407e40ff80ba03fa1f5c07f07d5021e03c808683cf01f40f343ef80fe0fba412c843106d201642188048e73213c39c46e7907a1b9a409c83d10251f7e41e87de8e3b20f438e47ff90963b3a370c84b0dc11ece42588248f37212c3d947918f361e423bdc79b0ef51d963cd87648ea71e6c3a947418f361d023f6c7ff0fd91f563ff87d48f831ffc3e0473f8ffe1cfa40fc831103d204641888108f7f20c43df48079062201a375c8510dd520664288818901b214440647998f3220ba40bc799102d1fee3cc87fa8fc7)) (q (ReplayFast.packedGroup 6 0x5f4432489d90f6084434f853f0fda103c364807b00f201f42328407081200b4010836d06ca14ac44e809119552286380876d04d1227603d80791c6a08040fe825501220c346598cad195219e42d385c50601221634f853f0fda103c442862690ef01e403e8761042605dc43b4885910224b4301c5130c05220636e89108fdb1b1c03d807f00f2188c30f89191f0a20843e087ed083a14741b8837311fe23a424784b70a1e244436e892c90fb249430f888490d701fc4788df711f9084643d82110dbe190a3afc17d0425190e34f86c700fe01e403e890d0c321854440890702fa084c3ae87631c8e1f0420e837106e6238432186bb8a2212da321c07b00fe11fc247851f11ed084634f821100fe01f43218f8520a61814180855b0ebe1a843698623203617a62f486bb0d7216f42dd825705860ed42c9882382c206a2321c69f10421f047c082110c8620843e08f81103a2014483855f117621c2321c6231101180e2fa90d0842301fc03c807d0c86180c41188210eca1f0445082108c8701e403e886b0c860842435c07f00f21d8c3e0864108351a7e03d807f00f201f434f86150c46186c31088d511ae21f4435860320a6181418086670d421b4c32182110eba1da4181889c90d701e403e88230eca0844130886a8d3f1a7c469861d12321d7e36f89068d3f01e403e869f0ebe3e5c30e8617124a221c7c2817d1246208a7cbc75f00f201f446b887d0c2605f446a82131f2e3e123afc61f0c4a235a34fc69f2256186431288d51f0a157c40e8805117621aa34fc07900fa05f4109875f0eba1dd440c8f850d3e199c2ae829506021b6c16e904722591a7e03e807902fa084c3ae88191f0a1d7c4028775117615fc2e385c90baa0c04896869b0d760b7414a82750d3e21a2896c9290c2e236a895c87d0c2e22147c2855f103a201445d8864a0371b6c44548bb82f6406a44ec333117521ee43d889c9143192c20d487b90f61b7c45148918a0e12da43dc6131142186c44f8f8510421f0403f80790c3a224420e861f10f601f44118765225615ec109512b8c3e21ec30d889f0c2622847c2881d100a157c2bf817910cd44a619a907aa24f14342755125862e0c2a802c5cd2009448e12781ae83bb07747e0874f90061d3a890c4a501c9447e014801d0325447616081aca23705840d651198ace18542c84fe59fca182a88bc27f062e0c321d0c3570741423e7b3908ea0db057c83651158d4612542a584e89f6f152c7db511380aa03d2888c3731fd1443e35485650b75443658b837315e521460198850a0f3036483c510b842e162c884c1630321441e247852ea20b15c401750e186b210441f54e3582d238d2428c0b510a142b685681bd21c1425618f9094a207185c2b983f90c11440605d806ca1ff07c411750fd8cea19bc33d8e6521f7093c0d550f980a60232372c07b018e053437250f7a1ee237c27d88dca1ef13f427c88eea113169c84450f58906129a879c5150aa143c6295813aa1df06342ca50ed8f3218da875c8270c6d334603c807f19a1151e268854721cd43a6032812ca1cf055426880faa1cb037409650e38a721102870c1b71abd437e2c790dd8cf612f2044c20d01111fee2a287fb0e59436e3eb877b0535151e39687fb0a8d436668386b6a1af057c24550d5a04e160a747c2411d1d434e00a83a4a1a31a6435c490f8db6243a867c6b70dd620fa866c6a10b891bce37986b6a1971eb474f8e1b1d46003407d50c98aca1642638cc7118c1431e3da87448b87170c33a85bea18b189471050c387f6182284ec6a1213943061ad83ea9a8705346a150a78d46429a85fc61d0c26101a7b3c017000e3d9a85ec03900de42ee1bb90b98f3e1bea85bc55d0af942d629c8f98915722ac4364f6b9ed6021a34fc69f05de1aea859c6230d99349669281c5187542c617a8e0aa15f133468f4f5d86ae3d72856cd4f039235f2855cec5052931be0d981b718dd3eae7d58fc0a15309d40bd855d1f821a5473c50a780d2019424684ee915723940ce88aaa14b1e7c1ba50a385ea1af2850c8b112120674437509f8d321b42638c1b318e1427603480670b85426e8068eb4a13309bc0c85097837a06dc6ae50958c46061c7d482a68b8315942e0509380ce424c0e981cd1a95424e033806318aa071c62342d380ce019419a82d29dcf1bfc3d68ee6a12308f4245508f82fe0682846c319061925764ae84fb12c5422e0ad908984920682843c46f1097212c3e35085889210441f583750f421eda841c25302d2087471a861304e14206216907f86be101283ec0c5028604d283dc6a50da541e629481409fa70ccc7e950779cca06a283ac517026d0cb60ab824b065941ce0a680c7020141c602e81550e2941be29584f0a0db09040d244e181aa1384085506b903e1faa834c8190ee1341e348868b0dba1b6c55383350da50a1618a828499f3341468384cd19f1419e03380b29c8309ec0998e40a0cb146c831c7e5028d418618a86cca0bf1a8436846ab8d561a0274ec3e11d3a0f9282ec50f0f01416e2af857c8cc319843319010a0b30fec221503f8aca40fa82bc7c1101141562b381eb0c1503ae14180eb0555414e31485610bfd41461bf838f005d413e6b88d8d0bfa365a826c2e3033a3652825c55f0afe3eae7d5880aa093144c36050478d3617bc35d50458716) (ReplayFast.packedGroup 6 0x46762b29058803300640704f9f8c363e7a84bd0971f05466e23c8654a3331b843ce8376a32f15942c95059875e41628cac6790da5464e29f86d0a323186c2cb518f8d4645ca146c519051a147a8c6c4830a35462e54782df1381462617282e11341461e13a86910575461617089a4a3070a2c18551818db629b2146c12f051945fe2b086290c0129d62ed85d314e90a3629f917a85170a2c146802ea2fb02c4138517ba12e45ca8bcc3210da93f1e7e38442a2ef09340fe5175890a2a42108c333042145ce19986d4a0571a14815517186be101a8b7c17705293c1e3108f06a2db38540c6513782fa44da8b5c24f0cad38ae1888e2b061945a617082e5134d459e343861d0a7641828b2c67d0615457e3ba88050532457c2c051638c3615942f3858ea2c3123c7dd515f86e2037425e515da0520a6a1b6c61b06d9456e5838a15200a26ea887c61b221d334666881fca2b31214508515782fa05dc4de48538c3e214a817d05b205e20228aac3732289454e241915189022c92724c3731c91453e3fc87aea29b06a42e24cd18ad633428a5c2df05293e961b98fa49a13020c0a54d0599fe34242d38d04a29300a40fe51478cda19bc2dd500fa01e12b28a2c0df22423fa2885d10b1011450e2b88ebaa2831a64721513f84ea1a54375513d84ea0a5289dc47b0bda1952721c5131c8544e613a82e10529443e2f88654a1fb179c87e85c30cb6443c734513782f6261289ac4f909fa2c9a1b6c02d00420db2899c083083944c60be90ef8106084a1b6c36d06be43ba897c5f30b2144b6028808ea2570aec4269024a24b409c14c51219012202c3bd87d5053219a4255511d8b8e1952885c7d5095943fe190877d057543f62b285e70b21438622e8658a1b705ec7e050978cf21cf2843c45d080d32f606f8cbca10b2d5c27b8b32a0eb0dcc71750598d4e16ea82ac36508c6101a58fc48309022c7a826c4f912b5411e27c8b2a8fcb1f947bd473b8e763efa80dc6a30d013fce35385c493570b8417289aa9f8f103422e84449de30c747784fbb8a221e027cbce4b06053e467c08f858dbe1b6c5874f81961a1b7458d4f65903e3dfa7a7c0210325125e24b802e9e7719a414a4f1189563c263ea88089e0f0e2481f4ee781a204ea76cc1730b290a5e4208e5d0f9e0a5c33484a89d370ccc36b4ca98d2a32a272ac55f117539262418f7b1c92129a714c0bf1d31380e3ba87e88fcb1f947c44cf58cda1b32678cf8719db3954758421984321b3266ec825103a1812668c1630b2917be2f785bc998b1a4c2ae8ed8997b1dec8124cbb872a32ce0c48594995f11ec2f9838907bd32b64bc80df163532a6412881c994f0e242ca4c2da1b612b2494c3d3125124b60b48253040524a61dd85c2924b17142fc4923819603d248bc4fd09ee2982488c5c91f55243605e908691fb01647a748f780864482478c0bd1dcd239e1ac908491c3174c82648d7817e3f1a46ac44d1fe5234e05e8f6488a7055422948cb889e1bba371c0bd0dc5022630c90fe807b00f404448c58382425a44ec15120e9221e29c9058910b02e4788487b8c3a3a6a43bc0b91e75078e12181e29077115441d47ab88a21eaa2a4c1570a9120e6122883890d705ac88e486580b2442a410c44921c11fb630c90548ed70c6c7dd47638b923f0239ec3151c511aee13f91248d3f18547c846438b5e43f22dfc04f1e0d08861298e02842319dc36940a380a20252050c0a10c26084430a891910f61864443817d00f201f444382130ec61cfc44240a1842221ec03d807f00f201f435d864310d616fc6788cd9195e1cf40508e35110e334443b878d10e6232c1838ced0daa1a9435188b71f8a0ae465340a180f201f403f8cd90d3e025c00180a3014208143118221043a246465e8cdd1f0a05ec13288210ed61dbc3e086fd0f96107420d857b19e601b42398c2d0aa60f64677473d90d616fc03c807f0c3e186c43d873d031e32f239ec61b0c3e21922dfc87b04221fb42df888710ee1cf4442c85f00f601e40a3488390e623122dfc5bf10d601e403e887b04221fb430d818f10ca32da2dfc87b04221fb4321869f081e1b2436386c300fe01e403e8e35110a16fc2358f0908ba106c20387bb06ca220a442c01f004207f405884068b7f21ec10887ed1c6a186c435869f081e01e42df80b1049a101c32d802d06ca17b40ca8865060232ec66285a7196916fe71a861b0d3e103c03c81fd005a058c0b8840708c6219465d8cc5196a169c18085ed0b7d220e2e1881906021584302487d8b4e423a435c87b04221a7c20787ed01252196432817b02ee220a3f6c6430d3e187c488807f00f2187c31189191f0a20843e0841b0aaa1fb2321c69f0d8e01fc03c807d124a21f430d891702fa084c3ae87631c8e1f0420e837106e6239c3218885096e1234247886a910b143c36e892890e701ec03e8f868d77084443d869f0d8e01ec03f807900fa14fc439892510fa186c48b817d04261d743b18e470f82147420e88fd06e20dcc473848f0d7521ce43d8211113a21cc34f853f0fda103c03c807d00fe024c66c487390f61a7c108853f0fda38d444e88850c3621cc46a818f11a5235603c807f1c6a3344327824d19e633d40fe859f004a05c41808ee908ce16fa469c07900fe32f4668861b19ba06cc43248738d3e103c049486590e6))) (q (q (ReplayFast.packedGroup 6 0x6c01283e1071624740c9817b1a9e13346a9446d8d4621e444d88c1125623cc33b8559015e01a403385110f02236423e846d1b4613346d648c190f222c4176c2ed117122c60ce86a11241226e33b8559015e01a4033806500c6006c01286a5117214443c088d91162226c495847d08da0f746218d2d071606dc0c98d22916301a4033806500c6006c01283e1071624740c9817b1a4a347a44dc06700ca006c01285ed0be6248448e8193202d21fe1c58f9e90df1a6435288b910db0b7c43c44f38d4601a403284950a9613ca42dc06900ce362c2688d92908b144443646b984ee1baa2d4cfbd0b551566437890f0ab2244c2fb86b90ab21a644894559a2ca16a4487826f0c3e216c2f9890524d6214c23d83d30792234489490a11162242434692150d5a02bc4228f530dae46a4477853f0d36237c47283730ab1211618e83210666230413d82bb0efe200c3c48fc105fa05cc0ef822e8b5349ac484890f10b617cc482855d0d1a4854034806700ca018c011801b004a21fc0c8900502f220044058807101a1d4c42292650d6e42846238d1f0b5616a40ed84cd08b202ec11f88ef224e350c7a98fd31a71216e93589090d1a4854356806900ce019442d877f10821adc89488b1214223846d38d2f099a23bc7a982f10642461c44d485b921e49b4487880324d64854484806900ce018c00d887f200a241465788d1012249948508cd30106216a936c61f04de195a935c847121d231e18c88c6a4d3144c72c526785ba1af2932c2ed05a5459616e82e305a622c2487c90f2146244a87bc5210c1122ae47d81f122c921b61c5869a908f17b484e47fd871640fa2acc46b10da171c033868f0ab238bc45583c91b3d15663ea87cf108e1ff435b855911620b8c437486da146019c4368481094e1f3c3fe8559214221bc48492651225239626090f711d613dc489486d90da23ac47288ab24cb174c6d752498326064418f923d84fa0bac15448f1889623c246bc23f11ad432e309860a9977189465d4f958c423e52044c319011100f605b803c910f185c4434fb18c46492218bc31724791a6e29b8fb08bd30174865443f8d3617a221ec43f0d8e10f2421c5a7108642226a1c07b1a85395e0258e56a4c709ac0595261a3c240f292fc0df1d69497618f86cca4b7042c14182a8a4b30fcc29652578da6495619b80b2a4a708dc11a826b040549469228270a49f19dc33c80daa49b15a41c2858ea497123c2498140a49315ac0c08590a0d3491432c420f83c2083a300c1e1244e41a4300512f8ef6212435b4db7872211126adc385092212f266fc61b225d336e66d8db719be082c6b14cdb9ab6081c1068cda9ab733041048d5a8d570a1c3555247849a07fa355c4950d550db61b68406a48b09343055243849a07ea920c1e105f948fe02c858e910b00fc44251af82c608020b2c67d02ca46ba91ec27f055148ee0f08cf09ee300a47b8523986be00ba91bc9bb033a2c2291ac0c301f548ce1378236a2eb45d454d523184aa080a53dca7b13e548be2fe81e486d70dac202449780ca035424b810aa45b095c0d5522b83c2084a8a8d1ed22a22c12634c8190c0123166348c4b118a3532914c17703b5489e0bb8eb094f729440f08a7aa4430a04141802e850f0a1c9134c69a44231a2913c289005d489607582ab050200ba911c8410f9e2c7625390f509022c72910c1c90366315a90fcc771b7e06f46ca4c699af22314634521d851e1a027f5cfeb03b207540e18c54819f033406786808d73144c35c521b8c321b3290cca770ba229f2908d2111af20714634521784ee09d4540521590de174c48448e1922621bc45888e11211484e4ed819d16b948460df81d718ad483e2b388fb8c3223ea906c3310165482e36d8afea413006c013806300d20e641ee52078036009c031806907320f82902c24d04e1480e23383e2a403109436650d5a1aa0a528ffc7cb08e121461068850a3fb19dc25b51fb947605f453b51f982fa05ec4c651f790821ada591c48309022c8a8fac275238d47ce0bd897ea3e328fc0be8a7ca3a7157c0be827523a547be73c87629d8b12147625159890645628f6c483090a2c028f5c33d0da541ae8358e00a3d313ec57d51cf84ea473a8ead1d50529449636e8a7aa20b05f48928fe88adf15bc88251e78f9a12a2508c4fb09fa28427cdc5071f3544461b9910b222147961998f52a277187489d51e38dbe2d3a8f0d05f0cae3c9c32a51df8a9e1b42738c0bf0c8a08fc73851dd8b9617644ea50ab84ea0b8485551cd90061f3c80e91cd0951476e80684aaa347468c3b851d98d2e09d441951d78902157c81851d5a04e3fa28e7c697090a473a37bc6f71001474e37588012039474613a86971049473e71f8df6a39b03740b982aa8d7f05cc153450b8a161afa8e5c213203a47263b2880aa38f05f482551c58ac21a5431491c3833a16a28e0c54f075613aa8dfc4650aa146f623a80b2a37741ac2ff51b9805a12728c6c4ab1e12416a3e8c7d1231946de0978ec0a36b05f489e51b386ce0ec28d8c37321ea3c242c1502f86e640ba808c275090640428d7c58f00b206328d6c4812061135634b84d48bd315942f451ab816246a67a991a78aa21b5a8d2c45d0811468e723851a8fa31fa43e890f4a1a3144c868514b84ea05dc8a551a1871e164a8cfc465080d) (ReplayFast.packedGroup 6 0x10b41cc52cd87c20f8c965c4331ed94b261d983bd18114b1e06f8a549ed702e40ff84131ed54b160ff835506be0e742258c14982f302493083e3182211f40ff8421182d4b0e5c483b717014b060a99234a57f2fe41db8beca57b02f43a552bb8d061a2453086830d0e2c0406f895ea56b25ac06f8b0e9b47256c33686711b4602ca958c6c30ca949863368671075613a423083e292b719b4338806500d213ba470c68312b6238493089c7255f13f44e152618b8e1a1434186c3255e2ccc47985cd0bae2cdc9308b3aa55f1a1427e85d9164d2386341868711c22c024add2b1256a256c2e386850d124aec06f8995255e172c4cb52bb8b8e1a1449a85cb255e24da95cc993256f037c49952b5a562256c3418689133a037c49d52b1a562171c4ad85cd0bb21a0c34492af14ee4ace06f8974a55f19bc33692aea563256c34286830d124ac453980df12e14ac62e992b30ba60ebc95852b38cda171c33785bb25631a14341868722c9256e2e386850cde19b4341868725624acc58985d31622256c2dd52b38b8e19bc33686830d0e17342ec92af162d4ac62e386850cde19b43418687137a27042e589bf255f0ebc2dd495b8d0a1a1c1d78b1091c31a143438afb0bb226e246ec04311c12256343868912b6297c06f8af890b31a1c34488dd10b2037c44a529184ee470e0f083029fe70ebc7f941f983e207e40c8510f8d2a470a2f8c5f10c36443c94886569b9b448c32b4d359b2a34d415c8dcc9d733ae491452ad901a1dc2955c56d0c154aa60bd82df254f09d482552a584ae39ac0d4816b20714a8e12b9076a5430ccc1a946f7a3261bda94fc02d03514a76311818721914a6e3118590887f10fc72752998a760e4425b529788ca3d7a6c1c6a10b7935960ce827b057531c66b28c7118a135966c181bd036e35926c1cd550392360a620c05b00ba01846204dc78896113c6e352958176075c324926ea4eb49d40e49276a5271a1c29b86cca523427c7938e4e8def120c2af83730afa0fa437b5019890a4062947c56d21954a3631085969123123444852898566091c0d150bb84ae06a243ec45910f937c601c8359082a42ec6f5c0b500d935766f88d5d1bd636fc0d98d949abb35740e581b91af135766ae81bf1a9937c66f881d5039e070c6a54df19bd606d40e38d829bd735946aa81bb1ad537a692a86d49b5714ec25f4da19b4236a46f485a71be136866f58da10b3a36aa6f5c5a10b3e37aa5b2c9dd2512278c4f585c913cd27964f1899d02fa26324f0c17702f229ca4eecb6513ca27842e789dc93cb172c2ea89e496cb174c2ec85db16c94a2e025916ca5134a245b585d116cd4a262e685d716dd4a1e0de8cd2a4eb00dc93a528583ae01d2941c1af03560b24732528180660212063c0c701f549fe2b38615248a1d0a93ec16f03f541fe232907ea4f7145409d527982de38da93bcecb04c549d60e4806ca4e70d6c228839ea4e30354085517188ba45c217fc27b05fd1a7602c802f070a1a72655c07d00f632aa937c23b04d149ae3d2870aa47b188c2c74293852606d44c75215928e24cc0ce8964a36705a412981a8a2cb2d4458884fd16cd0ba62318365076109f60c78ef304fa0ba418d80550551453e2cf908b0e9a205c2ef448b8022005c2455107a29e18ca468c61511a1438622d86389dfb187c77e50a187f63dba35dc315241a1aec77483529deb037c812419580b23bd40ca5017889211c234ec0590329142e34e850a9d6f488401780e705510bae17586a504fa0c6c91e83351d6d40260788fd38a2212ea79fc46508093b7e29d84449d1b43843044e4b86360ba479f4ddb884e11f228dce4b0a3536ce2d3859f1bb5368e3a1845f09d134e602d8e8c9a5b39940d64d25831a0c5c71b4d2390d60ec48d9802d059206b268fc155099248d2621c4571e45244e22584cd1e45243e031874283ff11441ad839c82e307fc0fd81710c11242606890f0811311742138093011e00840288089080d1c6e01a871a920b0d0c36648ef82aa3b7a470c357094a0dd246fc45d084e023c010840491a3159c30548c18a6e441a458c86f1d69226e812886fa01a3efa436c32120111f6e0bd91d48ec705ec48846f58716188c81f45a58ada23ea2cdc45902b6210a176c5590dba0bb2269c17d0ec511b60998ec085db0bb434c88a485db1a8c2ac82ed0d3223cc26985a50d42248435288b904ea1a2c475848100ce008c00d846d1f7e03d43e68d170b461baa269c6a305da1a6435288b90d42248447988e500d2019c032859b1b4a34ac26986cf1b3204ac15a8d8a89a7134c17686990d4623cc35288b911ca01a403380651b4a34ac095886d10b5134e17686990d4623cc26986a5117209d4350892111d6120434584d10b4a019c03286d71a620c842d186f5057d169635089210d4a22e42cdc19d10f1134e35182ed0d3223cc34588eb090223942ac86a112421a9445c889b0fb6134c13a86df1256166c37587cd10dd166e033859b0aba16946d985f31239226e3e7886f9f7e11b606f886085db1a6443786a300d2019c03288f305da11b46948d8b099a1e062888d9088db0bb443c88b105a622e2176c8790d4623cc00d8025113611b43c085ed0be6248448e819302f623040ce82ec918301a40338d4f099a14446a947818d4621e444d88f311821444034806700c6)) (q (ReplayFast.packedGroup 6 0xd943e48f1919263f6c6468e8f0e9a1f2c3cc86ef0c66103c2fd84069e33055c0a78c9f0a56321a3e4c36508c618fc278840d081e17ec2388f190ff21f2278fc07f089201c274cc075184d03e607c8c8491fb112c74c88270f663a7c3e1839f0dde0d5400b8357081e23f464a4e99847e1914225863691fb11943b38ca1047e1914225907f233e14ac29385fb190e23f40a7814d1912324c6428e991916169c0d986331e3e068274cc06504ae02ca2aac011047e191405f844b00c21c5c74c87cb0f3211cc31a840f06b632641aa85fb233e155464f47678ece235c0eb81d5184e4c0e0938c908ecf167411f864508961d9c3d98636a6030f2c64a52ff8c6e23543fa8828a5fb169c1ab845907493e4e7c98eb29e6f113c05e81d30c8a3cdc03a52fb9e9a12e297cc0b30da2136e230865889af136c26b8680a5ef137c2718e64a5eb139c3404d1da5e6347420a8c9aa5e7105c2088c98909702f44259016a5df0d5c7e452eb8d0a1a240b08192a5cb44345b352dd899a03fa8c6c37309024632967cf270da14b3636e89d29dc73b8c41752c980b20e62416c0b510594aee02986850d0e4aea962c411202e17f495fc7c50f6a0fb295dc35f259d405e2089016a57302f42398ed100dd4a1e34186870d124ae494384f709f62972943d2b90d061a2494392e4a5731a1434192b925ca13e45ab817b13b54ae634286830d0e13dc27d92f2a563187c32a528789f229ba75ecebd08e149868008ffd0469487e21390549fbb09147ee45e99d2217a4670c0150739312e0dc8d6b1b2a06dc63b41b999c207140dc8c4a99c335340e88c56986330c46aa81d9188d30c60e681cf18c130ae6188ce1185606fc6144ce1838a075c6644c3199c24a1c61852119fd6484490f51c98a4604f28ddc165031d376e06b813898e331c48e48ddb237631c48e48ddb1891472663881cb03a206e462a51bb837e311a726c1331c99462e214852120fd3f0e2b286a11f8616ea855c6912155462624084f90951458e23d861d0ca943761f491bb0a313f0e8b1861b076619527dac20b0412340a634c6790cfa16ea3aec20f03c231a43ae4817806617946f588170e053bfe2b08de9890a44fa6edc1c503ae07446a54da3a44e32ce77f820e98c732242bd8c9498a7314c2fe8c629847143c7da4c178c42163a601c53b072243747ca44998056126409c8f6e97ef188c1cb8cb297e7023c11a4bb18ad606047ca42318a9608c20fcce19062e01540fc4b938dba1b6c55349ed97be0edc5f0495b842a47242c049258dbe29ba470c3f50c11225636e8a4490b3030c0aa80fa875702f47ae4293869219b436940418cda19c427a88e110b2256c16e8895052627b402083ab09d2153c342866f0d0602cc4928e3b1dca3fcc2fc49258d0a19bc33686c50d061b0c1a982570cb224921d5c66d09ca0eac6f4404193da256c44a88e110b20a4c0838a41094a13d408983c91b462e040588035008201bc03980bb03822f7c7728bca808313d4470885912b6225414981071b4602c40898a41094a27b41e48b81077a3004338866d09d20b7436286c30df21bec3d38e7b03fe300c4848bb100822e4c2138ddb011e024c71d805106a63f6c1174041818a1a143448143008220dc5dc8205031d27b64ad889511c2216414981071482129427a81130d862e24930803513da4b249668b99016a01bc37c87a7182e38ec32b4a418d061a1c3448a4114b7462c52e4a418d0e4624343868914820b8c4c749ed91c221644ad88950526044c5c4803509ea041c34483e31836139405e8c2300de154c37f87e109fe140c95c84ed85ca0b8c522429381ba13d416e866d0d8a19c409684ef09da119c05983b9077e0f149588c09094a0a4c135925506a50a4e16e86850d0e1a240c78bc105262f543628fc325b9256e47084f501ba19b433889ed14b604b45fc92ef07ae0f142528bf309de2fda42cc4f512b6216252dc35114b6225293bc52b0aa12fde343855715f1296e341868509ea27b4338866d09de0ebc52d85f90d860ef432c4bf1817a02ec5f24a5b824e27b44708b89175e2fa401a80bb00de1be439192c1068e2ffa4f6c11502262dfc01a806509ea1a1434489ed17e602f403786ff0fc2296c1b884a509fe154c5fb83dd09ca119c97580b3176e49dc0c74a5b822a044c5bf803513da2fcc05e806f0e061f2c37c87a700ca23845f849ed91c204545fc89ed094a4bd24f6c11502262dfc01a84f50d0a1a1c34488951b4649dc0c78bb722ae263c4f68a5aa4ef08e4362820504d60d4c5ed825701762f2403781bd24ed225644a86dd25752fc65f9866f0d862fb495f92f717de18ec962844b03fe11cc2388bf10aa6103c5fb8465233e41a405952f797f21a1434185f9257e16645f7844b07454bd61e48beca5e72c4c0bd89c0a5e310b47b652ef825a2fb41e88bf8a5db264c533817913dd44de89b8a2b02ee274a82bc41f20ae160a333c66705294b9e0de887ca2af455c342868725ce25fa8abc6850d0e455a3b9c7730efd4bae34286870d1226e457d817b14ad4ba63d387dca5cf05ec50b49ed82f227b2972c6850d0e1a2458389bb02f62962883d10707454b8e77781fea5c3157496fce790af94b7612b8352a5b7092411e8beaa5b3056c96bc23d03414b567778072a5a71f8427f86dd0a014b463d3879ca59f) (ReplayFast.packedGroup 6 0xe8a3fbc011191a0e942cc90008f77085c13847978c7e09a23c2c3b319291e0e15781a88edf1ffc0038f468c6301a40598fdb04ae09446468c8b191e01f40af9021017618c484846ab8492111c31b44e180522e3412b816d02d605841678f2f1912042c223803703a2130431a8c9709c24bd231ac59d25aa0e8a162c2c3058a3242317c4cd025632722f2c1530485178e18f8e5a8bbb093c7fe81af1f9a322220ec44b006e4c4c38187cb0e02205437c87b30f4e02f4651863d0b3a3f2423885df1db60d5c20e87bb103218bc31b82451efd0ea6224835907d90cb61b28069171a18f43228ca1191e16d4321900122460ba43558fd885cf0f14650422d86b60e7a0e7c1270bca32841168c97039e04a464e876f0bc6324c64886b505ce044c64284cd056a26b428589a285cf0abc1168c970bca32840948c9d0bba326c1e58c9506ae1dbc2f18c93022632140a992dd0e5a1ec47e48ca2839f08b464b876f0bca32840938c91039e07546448c8f009605847fe8e691ffe23f4924822719360f2c81f422d824e08b4089876f0bc6179465080631922073c0ea8c89191e012c7fe8e690b720b5c1d48286845b044c3b785e3192617946508c85045a327c0948467193a0cb40938c91056a0b9a196c76f00c602cc11c85e319264c0c3c1879302a60ad4195422d990a20a42cc876f0bc6324c0a98129193a132411687f7102508b63b79001191a328c22d85e519421fe4116845f08c6326c64c863d1fb908b63fc87970ede4004646807d1946116c2f18c930496054c02e85e5194208b477281ad191e0abc31f832d0c6a078473887849053328c22d876f0bc6324c1258c8502a617946508129193a1324414845f193618f497f482988b61dbc2f18c93049617946508ee5191e18fc31b88290fea204e46a87848edf322c3b78ca28f0b0efc64d476f8bca32842cf82490252044c0938c9d190a32440e182b703461d243c282e68ddf3224631914e8bc7178c65085e5878a1bbc64b45e3825232740898c85024e324412b80630b8e178c35a80b3192e111c26685dd19361d0c1e5890f193e449c3d681551c364b741578823035e318c8cb8e0f1665178e03182570166117c64d8ca30c7a119c64f84470692323c0ea80bf0ede1ad42a984730f8e204c2f285e30b323fe41dc8c62a043167c6514f0b8b32094c646824f191e328c02e82391ff6090c3fc8e9f0c6e18fc65085b50746325a009c253191a01f41278c8f1946017411c80bf089e1914810400f82a6017415c800d1d463aac3a3801303490036006800f1e154cb612b930519154cae11c824f04a2322c649815f057241ce0d28e8120e538a63228e28a65332141678c92a64f0ed464e5275840e49d2992c0ff190949f62278c9aa3930c1c83c8255171a1b3c93e816f040618648e48e20a6470d146485321802a005c07d8e8103414c7e3d687af1c3639dc07d801303414c7603180b29d130abc1678e8919093b761258ca2858b07641cf8eef00e9090e03e82431d45041e98c8107058a0ba464c845519450b1603285931936328c22a845b1932327c1628743034e322a162c199020e434c64b82e907661aa41de8c950b7a0b1433e8edca637164c64d5319a1a6325a162c2af058a0b3c6488c8b00ca027c2238113184e00e40e0806f0df23a1c7398fdb19193f360e681b719220b1c645436186c23f3298bc64519454c062d38ca2a5e7131c64291c1822e32724c3cc8f039202fc11f8645200209941038c8c8a87150c2394593889e328a116c16102d20f14650816d0772164c6318ee5191a3224647822d040e072c4c350d388b2328a487cf2326011f263d88f228ddf328c3e48113190a4c5c64781271922434c645812908b2018c1e88c951e461eb474f8e1b0f8e1bbc15782b52366324c64682571cd602cc644822d038e081c8e089808ddf018c07f815302aa324c64f8257121e02cc64d846525e61bba869c23f08b24c1c2d382b703461d243a68e1b0f62434c07e53178f9211641e88c951e461eb470d812719224c5c15a9314a62f03fc0a993158692324a3e4c7c9099a1dba989c0bd00d923f63b785dd8bba0e6c27a85c708d60f6a2eec04d0896328c2ce85dd11fa0e8a2eec767191e049c648863d0b3a177400a87ad0f5e386c40a85e30386073c0898c8b1912321473484cd26230abc07e45dd99461d9c2ce8fc90c7a323c3d78127102a32442f186b50386073c2ee8c8b191215dc987ce6902c2492247ec4cd0f911dbe0948c9c8aab4c146458161017e1ecc3e187990ede209c74f87f908b2018423985430b3240047fc8c8d04ae3fec6498153190a15540d682c7192115560e9926e8a8711644178edb0746155464c854311fa327a986c073038a0744645882319114c2e49683071d12321a984c35b06b2325c1dc8c94a1af01f486b50eb87ae328431f824908b2169c8759307837e06f46508c27260a0f5c64d5305a2e2309c98281bb26054c1632282490b4e1164875d0eb25cf169c22c8e9f0e8e0e7c00b9088a2e302fc12492e69e3310848b847c982263212318c09b0b3e06fc747874d0f3218c42fe87c9193118c631f859f047a18c23e4c1bf014e1f2423180690c7e167c0df823d1fb63234747874d1d0e1e6437c86330bf641542108c951ec20efc61347c98c7e167c053823d19361d9c64b806908c6)))) (q (q (q (ReplayFast.packedGroup 6 0x57c22380d1190e029484485a70e9a435c3d881510a92327c1ad8465193104160d28c93065e322c0688c8701aa396c64d8ca308be118422e8c97193e14d464c85a70a2e16e439a8c270176323c08b8c9d098e3b8c0828b208e6b321c72d8c9b08ba32642308c9f0a2e117c651873507ae170a39acc8b1cb6326c22f8c970b4e27322dcd307191e16dc613811907ae32440e18ca08b6f07049914017888e0cbc64580d1190e029400b8151193e119c0e78ca3192e309c2d3908f038208b608a8c90802f111c0d28c93065e322c02f80d1190e01ec05287151d4639dc74f8ca3045a118c64b85a70a92005c84493070692323a2a4c447073d08b60688c8700f60294223832f1916017c055873519463a8c74f80c1005232641f7820305ee227411643ef9932328c223807b014a017c38b87b91d461bf474f85fb07de145c116cc9f08ce325c2d3822c87df111c1f7835b06b2325c64a83b9076e309c65081c500e9078e0e2931d184d06960688c87065e322c0118ca3034a396c0598c9b08be118422e8c97193e326428b81e3064f131c8e041e39fea1fd42a441a599460c9c08280d1190e01ec052814f065e322c02f833b0e2e1ee438a87f9034a327c0f185a70b3e325c65082e9077a32641db8c9b0a2e208464a41e3814a43842fd81e2834b0cbc645805f01a2321c03d80a5029e0cec7518e9f0e2a39dc0158f3d192e169c2db8c9105663c6c0d245b7865e322c2d3805f01a2321c03d80a5029e3a8c37e8e9f0232383c613433b81a6034422d845908aa327c64b8c991c4e0ba2193c6a10eb5078e0688c87029e0c841978c8b00be034c0528029067632340af82f9064e16dc15981e303ce324410285fd0232326461385b921ae06dc64482f11ee11d6e65180d1190e053c190832f1916017c03d80d501a60294060802b00522e34340856d067632340af82f90b6e079c2fe8c990b7202ac39a81370a2a384c36c45b98056008c223844f080e46f464d45b780f60294060875b1d4a1cd4387813708b2115428a8c971c4a326219dc203211a07f2193d06d0e921e54193432f82063992196c5b70b721a02052c0a5194507ee01481aa814b0cec3e282390052092c1228c93191a02940d481ab01533d7c30c832f03f502963e28239005206a419d8245191a181c11f8c8f0496324c1968c970f8a02a4052809d0472030401482af059e0b4464281ab0b3216ec47e8f5d1d2e325470d88650dfe3ca4644432d9946092c64982390f8a00a40d482391062326c76e8c990676091464686070f8a02a4052809d018200745c682af05120b3c1688681190a126c74b84f10e5a0cb420791fe9dbb0cec3e2823900520f9c76e8c931e6e328c1228c8d1c6e18647af81aa9e6f0bdc79b82af0f8a029406082cf190a3a5c39287311fb2119c6518c9f048a22746468307190d3f6611c8f47804602ca79bc7c50472399601481a886771f1411c802903521f146518245191a24b4125833b192524362298c848f8b322c1248ca28f331b4433a860889c301a42a98e5b02aa055c6428c930e961c0c3e592dd08c63f44647811519463cdc64844d780b6113472d8f4682d713845c692f7193e05ac0b684d7193a154c6518169191a091403e844f1cb60edc1e28c95184e016c3cc8fd9092a39942738c8502aa3d1a3ccc44f08d6326468e92dd0bfa0d6495f44e1805a0ec4174844708ce32646518c9f00fe1e646458169191a17f427083c1078a0edc64e8c27192a3f9c2a98359257e20f2270c169191a09140b08c89193e396c65081cf184e074401b881902aa055c64284e119251e662338c9f088e05643e28ca10c7a23f4355c59f049207140d0874d0f321aaa3e2c3c1078a0edc64e8c27192a3f9c2a98359007220f448687c5036e1ed464483ed02c617f464653318bf22d946505073849213442d39072a65f113c22c8c9b1062325a981c44f04963a8a980ce5b038201d2739c05f191a01f464986f91d0e1ffc97f8c9103820acc73952ff9926054c08a8c8498c7093463152f5837a4402893c599224d4b7672d846b19323474224846e9fab00e41ab84590b320e7c3d8870306a23f546474ee3839e309c6458ee325ab07049244ee38736170c6458599039e309c771924986a23242771c4590e1a4a248458e8f19263224646825118c51c363a68e870f621be41cf800900e517762ee81572629177672d845900c2091403e80ab0ffe1c5c70d86f90f623b8c38685a719163ff48918c89055e00dc03685dd190a134467088ee8e1b01f4122845900c2396c3864ee380c2396c38b87b10ffe1be42cc8ee2843b093c138844b08ca0bbc64c8edb0f5e1fe410e8c8d048a1b8e2fe8638843b093c102846519323b6c3d48ea524921ec4381831d1cb6085c8d98169043a322494b9253006e0cbc0368c931f9a092c64281530dc5492680081ab245f32340ac914f848a48ba177ce5b0b32073c61393011916093c7fe90012246419c0d58271191232342328159063a081401b8ca31932498412285fd0c4607942fc875905de1bf464881cd00d9449e2d39091a002322a7ffce7720d93f763a58c949e8f3a8c37e874a9d071d2c738c3b71929396e05e88fc9c1f01bc004839e98c7085c741490f817623f60e78c268f2f08fc3cb48d588b6328a414c5b5035520662268d388feb1fd43d6481389a2) (ReplayFast.packedGroup 6 0xc64b80a50b4e116414482e7191e243c19d819f184e0ae40538c9285cf0a240588003192e01c464585a7002e32140a680c1049a09446468c9302be4cac17c82b920e6130441c8c9f0e8a1cc487981368513000c64b80711916169c00b8c8505ce243c0848289191d0b9e0018c9708b201c46458017190a053403d805d014a1c5473b82e7191e4c1c19d90890ede309a173c017190a01c4645819f05130adc64882b9068a324a0cfc003065a325a084c003192e005c64280c10046396c0598c9b08c2117464f8453193101c6014810900e2243c87d8c8e80e304240cf802900e20b9a0cfc003263104260018c970052042412b819f03520abc197419f8b32000c64b8017190a030401180291cb6243c0598c9b191e118422e8ebb193e326415784528213005c097924f005204244878c8f1d760a241a882d6821316646498109194216bc0cf8003192e0cbe651832d88b20b9e00b8c8500f6053406080a50dd9067e0018c971946116400b8c85029a01ec02e80a5018200ac01482af020a323c48781a923661c3c38a80b1191a1cc43fc82f9026e14547f2840d0dc63262084c12f0006005c2e3924f18d216ec33d80da81ab117c64d400381aa005c642800319160ae415b8c93068e3242053c25104aa323c646890f037a435a001c1cf184e029c00180d5055e005c642805d005216d475d91b30352328c6508c8f191a095c31f890f03ae324c0a98ffb0eda49ba053c0a7184e328c1df927c814f029c223800301aa005c64281091942075c0e28c8f1dca322a084c5b519160ae40de8c930b6e323a053c0a7013e01d2053d31b088e03040538017190a1be439180fb01aa0eec1de8c9d1942132464f80fd191e075c380876d013e1e5c65140fd802e3214011832c8007005c64280c1005603f41d884c1033e326c1df8c270006029c04f80fb1cfa0422001c02b01fa067c64d83bf184e0ecc64a8039002e0ef465083b109823214060802305ce327c0aa80fb0006386c05d86ff0166323c039824f038a322a173c19f193603f406a8017190a008c1738c8f065b3c9c6498ee50572322a173c0fd033e326c1df8c27077a328400b8c85121e075c0018153192618c4651419f81fa005c642802308d6396c0cf8c9f039e309c17380a702a605346498c871fa2323c8e48c8d065a0edc64a874b0e061f2c98b8471081e41bc68e432d984e396c65092850e021db494a42e7839e309c72d85930005067e72d8017190a055422688fd000700ac07e83b10982005c64280a5018203ec0018e9081fb005c64280a50182111c233846308be327c64c8c9b02aa01fc72d8e9108be326c72d8017190a01742238467193e05540528463193201fc3ff86f9099232741da83c3192a1d2c61340d581aa119c64f8017190a111c0aa845f1936396c06080a508c6326403f86ec81ab03f470d86ff039e309c0cf8c8b01aa323c0d2c90f0e964a140d2410987663f7206ac0d5049e04220cfc1cf184e03f470d86ff0e5639dc05282e7033e323c04f80d4833f02940cf81c51d0632820cfc19f00d90b9e0de92f5033f001c0cf40fd85ce324c19680a701aa323c0e78c27065e322c0de80fd06c6326c65183bd0c62328207ec017190a030426080fc86c7035464780a500560ec42cc81a319461d3432290ec865f095c7a3432d802e32140608e9685cf005c64280c102a63a5a06ac017190a017405280c100563d1c1278251049a328c6458c93191a054c03e80d51d46396c64d83bd1942167c8368e770e563d42116ce8120d9000e70d800306c504269978ca2820b093c014878281ab3a4c3a381011da641b2068ceab00e30abc0d640179946041400b80d1190e01ec06a80d3014a2e340388c8f049a093c6468c8b02121d1411685991d1e044c61381c519420b9c2d68c9685cf322c02f84590e1e396c7718c9a845b04243a2801700e2323c1278c8b04a2324c1268c8d05ce325c41c82b304590b9e00b8071191e034412880d3016200ac1d88e271eed04260688c87002e01c464782511926093464682f9049e322c0af810501620294060802b1d4a1cc40f381370bf617f428a840d193101c600b80b101aa034c0158029171a01c464582e7192e0cb41d8810903590b9e0688c87002e01c464582571926094c64682f9020a243c03d80a5039e309c02d845901561e54194407180e206f498381bf184e0b9c64b4071921e01c464f845b065e23f219dd30521d6326a197c10500be0344643807b014a39fa0d2ce71194101c648780a5003a00a4038844f08b20cec64d8c970b320ecc1df83bd192a309c650863f1ec21bbc380876d102a09942ef82051dc101c648788fd020a017c0688c8700f602947518017016200ac03892e7192d01c627283b10b3201c2082c0170162034464380d501a6029401580230136029c0a8814f193e324c0e78fd104ae328c6138c8f191606f4082887d192d04165c6863109ca32842d683b0802f008c05981a519260cbc64583ef002e325c6519307191e044c2db8c26802f0fbc1978c8b020a005c6468447034a324c02f80d1190e01ec052846708c6327c64c8ca302a2145c38b87b910764c2461381c1037a32441a28c8e87df0cbc6458105002e32340688c8701aa152464b846708c6327c29a8c991946054428b85fd07de273a2a4c32f1916041400b8c8d1946)) (q (ReplayFast.packedGroup 6 0x32340388e8f1d0e1be40e78e98834b09240e78c270162111c003908f192e20c423384631936327c64c863d1e3e1aac0a8815702be321c6498c8d060e3fbc0ad8c88800f073c6138007014900160e78c2700062e340028039006e32546448e6902c20d8415782cd1219068e017835d06ca325480b8c98833f112c7564169991e19244878463194632640d5816102d2322464681cb0ead05ae0aa81572651042607f8c9f089a396c7fe8c89006e419c2318ca31932040465081d10c7a01b44258703192a1f2c2398553264d04060b5882881ff119c7728467171a323c08083b10982139497b8c85034a1be439180fe820b396c12b825319263234651815300fa4c0a07fc1ad03560abc12b80ff02a6324a080ce5b06aa0d741b28c95193211248008c8d1946191496240fd9ff2322207cc1bd121e213a06ccc8502a603e2054c459047e243c0548c8d00fa0364645930710f9036664e89df2236324c1638c85099a054c2f440a9847e243c0549001260e322a068c5670b2902a643e9090813b018c8744017855e0b3c1958c92800f0194035890f191e396c64d809f013a01c44188743002e328c64b8c9f0f5e167473b8815064e045c64e81151922076435a86350bc200c400380370aee0684644930f1915029672d8c9b00d601c44188c97013e027464280a5099a134464e8c9f02561d0c648806703b2322c2d082b70e1a068a052cc851cb6326c03580711062325c04f809b013a029464f874308c2019c64581e30b424c8498f839e814b321472d8c9b00d601c44188c97013e026c05280171026019c2d08c8a814b1eb43d88e1b0e0603fc87382af000a4c32038cc27121e323c04f824f049a328c6458c8d0b3e071474780710e1a325a038cc27121e323c1278c8b038a328c2cf824d191a3a3c74386f91cb6326c03980390f09005e72d8c9b194620c40598c9708ba3f241ad8c98801f095c00b8c8d001e325c2da81ab02d620c464d401784ae1c8c1f381692366400415782cf01524c2c64240118c3208da007c2570f661d5422a85fd001e3f2c64480111ff1003e22a879b0bfa1eac28a87b3191e003c008c5990c71003e2fe82570e461d540019123035605640f382f702823a24643400d86b611543d3839f0b4e322c2cc80610f361d5403f8003001a32343d585fd0a2a003c647824f035605640f382f705f20504643400f921e1ffc0a9814f190a3b9c643400d86b611543d39127073d000e0018c9721a6328c038800d193e03f464780d9002e32140688c8b002202940018c970b4e003c98a40fd8006325c0688c8b001a327c0388023039e1d0c6139171193501c606c80d11916000c64b8017190a029403880fd1946169c0078c9304a209546478c8d260e4cb47478c9b0e9a1ec47fa92fd1932382464a40fd816203640688c8b001a327c0018c97002e3214060809b1cb6243c64d8c8f01fa09340808ca3191a1cac2d38ffe80e3328c0828071190e003464f852b1932145406c80d11916000c64b8017190a02942d3800f1fee324c2fe82551919041605880d9001a327c00b8c850182026c72d890f1936323c07e824d0202328c64687250f6a041206cc0d11916003464f8003192e130406c8e5b121e004464d8c8f016203f41268551194632342d3906d218e041206cc003192e005c64280d1191602940e78c27194621f40e0862f192103460068c9f002e321402e80a501b202c41298257049e32346498c8f194601f40a9890f0e2e1ee408280d109821542068c0d1002e321406c824f191e243c12b8c9302a63c2a082c071190e000c64b85150a561eac64c40d181b2094c646807d014a093c647890f002e321402e82571926054c38b87b9194602c40068c9f00e2321c0018c9701a213040538551193214543d540d181b2093c647890f002e321412b8c9302a6094c646807d014a030401480d081b303640018c97002e3214060802903f616641d187ad1c364c440d440d991fa005c64284c1001a327c0088071190e02940608029020a1c440a98c93014e32640068c9f00e2321c06c80d700522e3436786810356000c64b835b001a327c00880290b3216bc65082c5035104160068c9f00e2321c03f8c99014f119493b40118046396c059846119350036014800d1916029c12b8783001a322c0538257002e32140aa8003192e13440388c8701b2035c05280c100522e34477872d0f620414755807d00fe00446468c99074a0c1c2cc892d0362181c1688680820b00a408440a7801a322c0148c93014e04144878c8f049e042608485990355041664981050006325c0608017190a029c477872d0f623a4c0068c8b02aa13440388c8701ae017405280291d56090c0088c8d074a094c2cc81b10d4a0b5a082c003192e030400b8c85014e23bc39687b11d260034645815509a2017405281051d56090c3fb410580e2321c06c8b8d121e323c12792830b320422053c00d19160414647890f055e005c64281550006325c2688029035a3c2c0d4400d802e321400682b9045a324a006c0a7191e000c64b8ca30b4e067c00b8c8502aa134405280c102120034755422d814e323c00b8c85056e4c8a0cfc003192e005c64280c1049a09446468c93057208b447740a79946243c00b8c8502aa000c64b84d1014a169c9838f7509160e92038cca300e2322c00b8c85029a) (ReplayFast.packedGroup 6 0x3c11c8253191a095c93a8c89001a326c1cd835707ba03f488d82c90da503f60e78c2700b61664417811d1d3e0414642400d801e094c6468ca30472001448781cf184e49d4644800d03ae074c6508c91077a0f4c1e48c97192a3f54054400d84a6323403e82571926328c11c890f039e309c07e863f19420ef41e48c97192a11641ab803900da34e437c8157029e1e9c0068c9f190e0e7464c84c1014d03f611c8ca304a6323407e890f039e309c0848fe11dd9042611c8ca3039e309c4878459192e0ef41d98ca1192a22847b040fd839e309c48785fb0bfa326478c8c95007201b437c87010f4e1db4134863f0c5618a465083bd1d5a325a038c067039e309c0018b8d0392074c6448c9102c2446c164801780b2162c7868360801f019c002890f039e309c02d801719363a5464c807f00e2325c007845106b607240e98c891922328c7fc89df10460b1c11f8599192632140a98ea080e3005c64d80671d15003e00b8c9b00ce003c3a18c9e801f114403f8005121e073c61380711942328c11f800f0dd234e42cc803701f9003e0e78c2702ae324c0078eec80e30d6c002890f039e309c65180711f91005e033800504b6005c65080b302d605a40848c9682d732840b583ad192d05ae00281098ece328a038c7b10e064a1200bc005039e309c00b8c97089601c42cc8ca3047e19140808009039232242aa86368013243c0e78c27262600c40048039006e20bc64a8c890f5e162c0b0876d0322081413241018c8a112c0e78c27121e1be438187a70f96150a038c00504b6073c6138ff9191200dc0e493130e021db44c38ca2802f16d40804005839e309c64780051942005c0b58c9b00e2322c12785b5021101c60e78c2700e207046488351191d01c60b58c9b1cb6323c00b806900e205fc64881a91dd20694223846708c6322464f8c99194601fc84582491cee06c20d4c17f192205ac64d8e5b191e005c0348071191a01f41208e8f0e8e39dc0d480b3088e119c64f81b1822a41c464241a9991a01f472d81cf184e016c1288ca319264bfc981417f82fe32240d28c8d191e01c47478e870df205ac64d81cf2602309a0d2c16b1936323c00b8069000a32840e78c271dd2035443284630c76325464c8039109505fe0b58c9b191e01c40bf86f91d0e422c651417f839e309c72d8ecc82d7323c0028ca1077a005e0028ca1192e05ac651801719160f2464a8357039e309c96a84591086166c0af8c8918c6323200bc0171dc905ae64d80171dca322c64b8ca3039e309c12492d502d5035612687ba802f325c06a8071002e322c05880af039e309c1a883491922324c0e0824705664a243a48795194605ac64d8743193e055c195416b839e309c72d887c802f05ac36586c724c200146508ca302d609bc1028071039e309c00b8c9b043a417a00bc447016202bc3a1845d193e005c64c416b800a01c422380b11942073c61382711946194c64d8e5b035205fc7b39089191605ac644803711a64c4c37c87a71db6326423281a5193d06a60e78c270362322c0b581a88363073c96a8c2682d73ff473485e704f9035600280b11942073c6138b8d01aa05ac13886530c9e0d2c7cc8c91039a07046448c8b031e43f47fe416b839e309c0b58227035332240e6924882d72e3471040d5888e325c0e78c2700e2035464d8e5b02fe3d9c5c68ca32112322c0b58c9908ca327c2ee8c8d210608648419061044105ae2238c9700e2073c61380d51936396c7b3817f19464224645800519422e341f38edb08d23a7c3d8821d0f8e1c0c31d864f262611c43668031006e3f9c644858b04463bca06ac00500e2111c05880af1942194c3a1845d194609c464f8c99040a005c64580d51912318c64685fd1055005e1ad81a5074a1ea43d68ea51c361e540d482af02d6005c99241a99d7646cc917401782d6005c167824b1925069626892f281ab0d6c2cd407180e2322c65185a7192e01c464580051942328c12483bd076e326c64a80d500d23ba40e78c270072326c72d80711916113c05982511ce601ba06ac46708c6327c64c807f014b0edc64a83c1193a073c61384e109ad01c62cc80051942093c7fe9001224601c464d865304e20c7411a862326620f4c72c40718b3200146509001191a328c122824f20ce029464b81cf184e111c3218e5b0bba327c17784651e2a32641ad85fd039e309c7fe8c89006e093c0d581592246400402d8b8d1c960a1413780711f9a07346428c910dca4a0c83c8c8680e326644c485f30e510016002859900e2322c77280a5192e167465140a5849e073c613810901a901c68108005839e309c00280671916071443a800500d2019c2e385c2800b073c6138003171a00140e281d103b2322c6448c911dca39a40b082c9058e277c22382c1014a0d8464a80711eba325a038c4670db1001665181cf184e001464581a51dd202cc6468071000f0b6c7474005800e328c2e381cf184e3b941d68c9718d206a464d845d08c2326464f835b1f921ec438180051cd23d0c6444005839e309c1ad8fc90f621c0c354800500e506a60e78c2700062e3472d81b1191239a40b086a906c232540cf80390f621c0c9894007839e309c0d48c8b1dca093c7fe8c89000e06c464b88310212326a0d8c1cf184e00dc7b48c9908ba107464d41a99946073c0d28ee90166))) (q (q (ReplayFast.packedGroup 6 0x15ac0b0859091af49547a948d59422287c27c8a149143068c304489d96a607845624887a26e4bb243ec5fd1b7921d63b2820e8a4f149c232836a90cb1b745aa4637889e08fc322863686170c64185484f87d23922425c07d00f201fc66c48438db61ad225ecdfb097920e61ab806108b23a82417c82f22361a9441c483b8e1a12ea41cc161105e48b4369482fa25220ba418cdfb201120be735903c8adf19ec2b7482b89f24aba414c03b02863f8a413c44f0c8a11ca40cc4371ed91ad657f8b63167613dc58d45758c3215d40f7860a893701b435a80350005036e24d80da902b13240634305860a376a409cd59197e08246b047ff9cbe1ada3fdc6871d9d1fde19987f5862a0c2a3edc05d00be34ba15bc2b71a6d013602683988f8b379c6d98d948f770cdc03180b300c61ee620085168f57113c71447979f6a000a3c2c4591eb91e0e26681fe8edf03dc87247679c3a031a3aec9a5135a13f44d0475b8dde3bac0ff475786e6442c10e4441888243e421d4445890a04cc222474fa53219ec7ca40fd8a2203f20a2c78f0e7e05123a6c5ed0c551d2e2f590c88e9315848874747871203423a2c02b004203d239ac13324be38f40a247318266120c28dc51b05fd1cae0ae815b1ae915be06d856e836309dc0d84729a01a0a62392c4951f6e376c80d471b8cae1c5e1eb86588e2b1b7436d8b2c81a7034c0854713827214ca388c6df15ed1c3607480ef005d08862b6822084cb1a9c13245e78bce3f0a24cc3f709311bce3098e8c8c5718ac81e46ef88a243021d4c41107510e36288838c8ddb018c7ed46e988963c8a080c6250201004e18f80128dcb14ec61146e38ada360a36cc26f1df91ad60198dea8d57131c62145e98c3e17a2333c6151e65190e35191de8c73184c7af463580f232aa318c0631cad18be18e92528c5742748f04607866e46aa2ffc61320d117a618e92328bc70b848c345e18ff648d2063c14d018d177e1049280801b032c006434186821b322eec52b1c25095e12b81ae8a6315742e584f90a6116e62ae824f0b923c2410e45298cfe19dc8b985290e7916ce53585b30dbe29e22dbc6951ac916ce8a0912514d514c62988e2e8b5f0f9476b83e28b5b04bc299459b8a1e3eca1c6c0ef071a12ea2c9c273106915f69388f1d097115561be84b68a931574887454386e641d4298d0070fa505ae18e816a828b037c0a2452d8afe409c22345178166153428b86c70f31145e298852d1e9219dc8b944e18a9a1b4226bc17702f229c2110cf5f0c22186411044ad8ada15c4101448b87123e7a234c53b096d11567b8911288a717448e2444784ee0a62222c3e920d617fa068c61501a1078e7a9860b0642078a20ec3152541103613d883487df152c1d2c4951f1d0e161cd84ee86f3112c2384363807e0dd4935808686c305f44018e5d0cce15fa127c4f720e9070e0e1824e86971574349866a867709dc86a432f8ace005c31080d1110e0cb6028821f01190cae1c4928c864f172c7d542ef81be30b2173c4450a72103421e42d785e240e2168c6a10da9027e3d486fb073a027c03742cf83a215ec03990b906f10b36062871a859307848bf42c5863a187c94942c19216061c07942ab809e023a144c08303c20a160ce8cc684fb05ec2ec915c820b061c36386cb020a3ea415542658a1a1c4a129c0b1049a3f920e1cc4b038630c2127cc4b186207040da8c508497185c8614249805a440c100424787f63cc2122c30720f1090e014801d0321079e36e81e70d6d08d61b987da845b1a5c2ec84f923120b8c3794223863e4884155421d86e615f210cc31b1f3907ee2b285eb2341079e34891291535078e0ef82fc839f1d3c80e404b80aa012c09641b182f6412a0d4c3af0b81069e18f8fa0834b117421384088347119405941858d920d4a0bfc685216505ae137835282d30c5409c411d84ee05f494881e10ebe050c14c4109891a4a62083c0df213612b2082c385072e12d491241018a7203fe344925c81fb0e1c6d540f9871612ec33d8f9e81e7188c2ca40d98cea19dc71840a98c321822052c71d01c501c627c9074802f0fec79a4013830a03cc15540098c5215843ae4005819604ea001c1cf184e00140048c8b037a328c0018c9b014a073c61380050012322c0de890f00e9003e01c93128007328c0078c97000600140048c8b047a073c61383bd01f23284413863f0b3e18da001c00f192e01a40028009191608f40e78c27037a243c223800301b2324c7ed8c8d0b26326c65183b3192a00e403683bd0df23284743859f1d1d000e0078c970006041c08584e511aa327a007cca3039e309c0028009191608f40de890f10f90036291813a8013003c6518005001a326c322844f04a6323403e8257192608e4033890f039e309c00192751912058400b8009192e01c464f80ff0b320ebc0d3810b190a054c0094071839e309c02d800302ae20643ff80310f86068a004c1cf184e1d9c65080090b3201c498980a58e021db446b4071a236058403381cf184e000c0188039005e32541bf83cd1de6064c05485e280131d9c65086450202002200bc1cf184e0014487800f0472094c6469275191205840068c9b00fa019c0018b8d03ae074c6508c91014a325c07e80710b66005a052c1cf184e16d405280ff193d03f664a81cf184e00140e98c91121e) (ReplayFast.packedGroup 6 0x4832618c01b24410a1e00d82868517006c1454c2d80364142538c01b1dd1287e00d8fda9257006c7e8474380361d0a493c01b1c7503b600d80ec9243006c70240b3803602ca017c01b005d247600d8dfa92030c847a941f191f607c433e86751e62388c05386d08a0f0dcc83a8f090a0d23ce3ea9188848f006c1fd824710c207ac28b48618c3a0fec123824b02e219d443048eb8f9a09ec37547b9803602c43dc48e58aba1a4c8f748d99f4a47da466c6251de122e68139004914b058c86548898cf219f414086d31c6e432a43ac3211d65204e00d826f0c3a21d432c8e2108ee108c92a88130c1121e62b0902c90eb006c336866f04de1b4c86586f31fb5080e101886184aa1b4a42dc1df0c15213e80e88751015156612a81710ab249e21c6cf31071a432a423c01b20be40f4309928f252e3f6a3e9c27b0d222092202c6130ada18e494b84f1080a00b48a642fb8abe0fa42418373109e41d481887d305f63d923ccc01b0c2619541c087990c123c9c409c6750da51d4e00d86a5259e41ea354c0dd23cd194e01491b88ab319dc29386d08aaf155c18390a08aaf185c1fd860c89e7006c78244e78a723c0a20cc0a70c110e362b98f3e8703184c32b42c3858646ca191c38108d10bb6183813c85a7139c35483b083b30d5c1ba419b8c3a1fea04ece4708d901a61788123062d019e240840c80cb06cc5bd40638c32182a012c27b03360c8c15d40239a1630e40db8d02803713cc01182dd206a006c03288788037008c16e801b083a40d4169884700ce018c7f585c70be6019448e8921117223342ae82df0d2a067413d88a5212602740b988eb1f822004375848109060bb200dc0650ea613cc137802305ba019c00d8025108e40d443c888912420b7c0ce88a50ab201a42f98653123a064420c81790432155c0918d5280d3006c279826f00460b7403290350ea621e40468861108e24840ce888900d2019c031838d195e23640418cd303b230a23a9c02305ba428c1698065117113ce50f802305ba019435e892a871b0b740338063003600947f59099038502be2ae91ac815b020c10a4023a146008c032c6dd0ab1008e05685110045009e13f87f6804730b449080af00d2018c013838d06e2156436f892b00ca24743428caf0be6186c7cf88d90cce19ec33e8675124e101c27987530046204c46690610a461cf2409c559185a248447586df1256019448e85f3071a0dc47cf806900c632bc46c8667124e009c057840709e6499445c88f309021a4c30d859702e619f42ad827b0dd61dc43e68eb11f7e229406e87c186363ee2011c0230a6a45cc09c4753815e144e2a886d089e701a403384f312020fa46d04065815a144c2ac86df12560e34475837311b221e430e8c2d124202bc03380650982120493288b9033a12d445290b505e2154442d44b58b9a42a21c6c0ad185a248427a806900c6156436f892b071a1f4c40384b511b232bc43c891d0a0f173485b44b589ea15641c687d3100e1b7c49588eb0a0e247430d84b48a0f157410e85cd10f112d627a8559071a1f4c3df86df125617cc32a846b09690e36475850721ea0bb647984f3120102b603480630ab21b7c49580ad071a17cc65783e107c623641b8846b05da1f4c3df84b5883e156436f84b512550bb603480630ab21b7c49585f307c20dc4657868505da23ac032850711e61a8c27984ef08fe12ac06e812d069a193629e86cc8a0f239471744b5a4da22240418860871b02b42ac86df125601a4031891d071a0f8c23d9206871b30b449085590dbe24ac05682ed11d601a403185c710f20e341ee8371216e202c3a992651172067432c885304b622240bc81da883321e448e8067003600948948853117222240c8819d02f235421c6c6df125621e42e3855d00d2019c031846b08f60f2432988d9225208741b988b9101206743e087d51b3a31646bd841f0832093c228835b073a02ec0198f5a85db187430d8a710c9a481a056c5590dbe24ac6168921015e01a40338063004e02b4235847b11b20e3417686c70c3e184c85f864d1112249c6d083e107d20dc44808fa7091e14cc06e812f1ef221821c6c06900c617cc82242ed8a0e30b449088f30d2624742ae82ed0d0e204c43c42ed91e6156405780230a6e218409d8551120245ec1b48541090a233472088b8815b156428386df125601a403183e307ba17cc1c38879015a1a1c057806500c6204c25a8537025a15441c6834705da1b52409c06700c6006c0128e210d9a3d040c8834d118902b643c891d0dbe24ac056801b004a187c309864f111202440c881fd02f2336c2ab8812985b211c50f892a984f14dc7d14c23836e349a283c507214d2e3674386f925e92cb631485b296430f4c32c45138a2614344794a79813601ba538c06900c60f8c2f99208813b1444078809c90b7216c69445a78b4e359a535c1bb1891287e36f85588b4f169c6b640ff8c3e03fa298c3730a610ace15a82b31a5d0ade15b8d9a942315b486649cf8392317a08ec80110161da43b2877b023927362428e4c93431b6c4ccc6dd13b124b6288838d81e20bc404e876b0cfe0bc418d892d0719262636f8978930f0f9c6fb48318dbe2b521c6c38d1d6e0df4418492d85021daa487c27b04ee2912486c621072214ec86f48fd8712305a07cc51101f1213642682bc91df)) (q (ReplayFast.packedGroup 6 0x295e7388a5709f62962153c187063e4254153837f071e30c21c9cbb107264a6235fc55f100620d480e82730d7d0e5e17483dc834f157c96f41058722309a009c105030e004c0d38d5b072e30c207cc0f910fe03a607780e9121534960b9904a99af17cc1954a8b8942416a4ccc17b22790b06891865881d71b745334013863e03ac16080f30cfa004a414c0b91051209e05f88268bbf02d42ef49738bd646721c1c5f31b3906a62f581a8859715a41c140d38596034a167c037059d09f6172827c8f5708fc3d5493782c63492392d24b25f51bd66ba84fd09f6253a358cd37080e3d346ac439980ae0e6204ac6db0129142613d91c2812b18ac36e80950de9089636e8aa683f7089404840958db6396c78385090b8e4a740fd80950a1218ac36e86b112d22d7c5758a310d42009c178808315961b4c0f0819719ad07ee0c581fa8d4f25cc2e785db126d17662ec8d671519176627e84fb1515142636d862b1cbe176439286a70c421422353c62b0d4e266237ace7d16b51a9e2ec8725071618ac89485c70dea465c0b986dd0d6225a45538b5f15d628c489e80830eee1de43b0873f0426078456586a7212d1c963158e5f0d5e18ac6cd85d90d0a18ac89486ad0aca1b743588f9112d22a9c06f8ef504ea1de480787d506e24624729903f0e2a2d0c363854b1d361c9273fcb550b962d6a73ec5d313b139de36d8e5e92d31b6c4b44e7381be4622738c4fd1ccb13e452f49739272174c4b9499999b2174c4cc4e5f8dba29b272dc6db0bb318ac43285d91331396623086d09b37366c2ed8e4d8ba63362549c68f0d222a4a724c68f0d222a5a541c275150535ee2e189290b7a0ecc8fe45558a2212e428885550e192aae348868d15552bf627e84fb15f9359e27c8a9092db15844b64d51913a3222524c4790cb518ae3158d510c36359a315c5c71aa2186c8cd8c4b0d0a395c315909720c214f4499c5230dad18ae2e38d510c36466c315804b1c921ac452485d30dba35ec49989c3132623cc4d74a498dba3934563499794920b841718996949344a452489a89caf186c23d832b0712122c43d8ea70ad20b9a256d135095939364b28a691c972c244798b289aa318ac6a84e4985e2392254ac68d1529392618d8c4b1ba138f633e8281050634e66168f9e9663121485549bf937e1ab45988d38949344a42e982e5149137f61828f4d055134e68ee8d388c5744a42e386a10c5640f43618337097e196c49383ad19ca37f49514e3b866e12fc32d8345124e4a946724c9f862a327a718c6dd128d38a61d685509c4f144434d46a7825e051a0d4c6a70351323613d8c8c952b1a3c3488a949c3b1d849154e138dba2d62707c6dd12c935b66b6822e9c0b1b745514dfb9a6e3e9a6f5c6250ff5379e31090b49bbf07843b8876920763c4a6edc2770e5123ce92f80df11e61de26e8c92706a5373e79e86d087070e0c60b418d9ee2399c0c6849d1c2936f62e387538caa1d4c32b4d9d8716464253aca751b3936ce1c88c169b3b265c2e7899a9b3726642e7882b8dba275219cc82b06710cfe19f86cc95bb13f427c8adc9b071b7449941aba2d606aa6b3c38b0a22359a6bdcb090ba626ea55bcab709f62ae22e0c3b9105e1702067c0cf025935d68268952995f32bc02882e9087935b689682329acf171c926858f0cf615ac41d41658cfa05942c8490d8b8e49b2284c5c7249a0e44486858f0ad61c32084c5090211359623b80b2998f14447d38cc70d352cc627e8b3122c926fe2e585d923ba13f44df4d61805a00840c84b318ba626f2588cb3116a23efc5884d399a72274a6a8cd511ac2174c9664d618dba2d426acc8c108ca34da6a8c6dd23b934e62e98b5082e305c43064d37891e14dc693c713019614ca68ec6dd110d340e309865493731b2431544bf88f202ca256d1e9160d0ce64dc84fb1375095612a84ac85b31b2432b42d585aa0b6419c8f2e872714ec248891d0e1a0e4c25f4ced845e064c1194ce78d8e195a672c3ad0b85338e2ea85cb19b13376065813e99b31b745ad49698dba25a2642cc851d69331e1be870c997f1b6c5aa4cab82e63ac2651c6db10c91ca624080df0e5212a2650c3191155327e61c8c58993b33b47894c9b8c3a42d264cc27b192f078464443418da60cdc30986870a760d046314c958a8239020c9c05103250e36309838d0da510663098f530da61b5c33c867508320c32649c55f0f161e344028761103e16043af84150c0932467a986d71c22214a2d6c3e70b59323e0be82e1064d32360f08cdc991709d41934c8987d212140998f970a3d321e831851e8ab31a8c2a586d4871b15641c64c858266468a46bc6a11f050b4619082d09143153c059451786921b4a201c4030a2e104c2088ce28a2f373c20b8ce48807339c6ef84151ba1093624088e480d3153436b404b8c86235a013c33300d23d4c199827f2252009c88b82f105ae3f1420e8317042e012c0b1824d01ce001401781fd0806145a00dc01b114112f600d84bc98d3006c92b456f803615ba41dc01b10751c3600d870c8a2f006c28b410580360412111c01b04450b0600d82c08347006c0d148d78036235a631c01b25f1242e00d890a8be3006c2f84c5f803649fa34ec01b0d39316600d918298a3006c9314c4b80364952624c01b1d291aee00d86ba9887006c91c4c398036) (ReplayFast.packedGroup 6 0x28ba1c6c9b513ae26ec88889d28307411c585409d812a35840b98689071a1b7404e82e31536358c54691b1154102764da89c9137646c44e9401780aa039c69c40098f820b5c81c805502e60c6c6b7876b03062ec4884819102ce314c00486b511ca005c43c400998a601540c8816716ca17e48848173013a005c6a58e81001228fc56a8b6f0c562aca04ec16702e603747eb809c98a701540c881672212037462980171e19314e0b380dd1fae08b25d8c1830ed61f0416b903902e603746f388a511a208b404e86b510f3002474a409d9f223a048a9800909522d3c5b18ad5167625e404e87cc845b2a5436e86db1cd23e445c98afb15962d6c591887883071dac16b90390f8203740c18d610bf22d941cc822d176213d408f8e9c97632ec436f8c52845b268436e87151f222e4c1168cbe83071dac18d82d70f8240e473681731ade3c246ad8183235e0a246a54e9596722d8427b8b1885131c447408009147e2b545b78ab3051225e26adc53d1f32185474a8ecd1ab53c263b587c105ae037478481831e1b2a547868f119e162682786c843012a1adc42087cf15f71c548c48f90830740e40c185670c2a3e6430488d10a422bea784c76b05ae1f0481c853d1f32162430a809513423c24785c2e317253c2609188431bc534e60c18d389e0b0e2c0684c75962a159c2454b1196221b7463a915a9c27025435b8841100605e4802901d1c25282e0bc8f051d31236650588d914253c1680292e485af1f0415182d69d9b3a5476685610c521c4436f896b165e2b342228b449dfb13dc5544ef389ee2a3a4a6c94d131905b60d691b302da432a778c33913b6271c27b89c09ddb00b401580211a71395e1e586549a73242c69c4c998aba325258ac61b0be6466c72b494d93a227a449d89c7135a26cc64c89b6929725844a6895f129625d44a4897723da0fa43498b149dc725ac4ab8eab89ee257a279c24309e5002636f80091465366e4bc86df12d51c463888aec9aef1f345678e471dc52cd65b685cd13d118ae0ce81e11aed0e360b9838d0c552c562b08c8c95e3171c33380948cc7198c75586930d2a2a62315ca950c561adc42086dd10061f9c578901d1b352bc65728b2716a62cf45628af112c500264ed8b5d159a09840044af18266402a452c6071fd917fe34481830ace23442ff83ff16290e361c68af10cea22922ffcaf1166a432c2ff8fec9dd72c3c1b98aec9dd32c6c51c827b0d2e475a773cf091f7d09365ae824d165d3b964ba8b37169611b45ae4ee392e22d24599846d16ad3b864ab895f1f7e25aa76fcb251f7e2d1276ecb01160a11b45874ed3957a2b047df8acc9d9f480c2d74d279a4e467c7a6852e9d573aac5684ecd95a225d459b8b4b155e2bcc64c8a3a849f2cdc58b8af3049e2d7275bcb3316263efc5ab4a3994722bda6fecdfd16d13ab65778b69159e25c45568b49146e32645994eab92ea2cdc5a58af3192e28ea750cb37162e13dc5ae4e998b023fa42ae8b6c9d2f157424090329d2b2dc457b8ab3167628fc4bc8b4f19322b520cbc1970da53a3679f86d09c6f38dc36943ff87fe1822722c27b1c8934063cb8d009d173cfc3044e07877e13ba618c5210da12bc63098af1071a196433a924321952cd623b8b15219619d42894b159c6e469a57dce370dad2bc61c68e07186110ee5788b3500e22c521cbc39708752afe28c8df509062bea55bcab709f213f455f438d871a1b42744c55d081939ae30e847b070e3b7a10ec3731e2208726fecacf03c228da6eecb191d162af21b7c6770cea0dba62ec48125c130c633a8ff08c9b185c304427f81a218546218608849309fc618824918b90fc66348e5907e210f21fec31b0da631a46fe83fc8c4f189c32643fd8a9a0ff2472c6df165e2b345548b57168a2d7413d848511c937067448b1298bb19f462e8c309b6b0dcc57a4c5d87f23cd25d8cb63161e2bb45ab8bb116b9314e57b8b6b16de1d5c58d4a3986e62c6a50dc6df1689184633e86790da211943084a0d88ca1b420e9ca3914361d5c50641c18382317482781d318a5358e36e8a8699031b745174c379d1a27a261acc35036630da63dcc4b0dad31be5548c678dbe2aca627d1b311a130be29d8442939f31ec61784171901167e4e7859f0b4237724e7cd8b0b3a365a279d10909e6182a29ac53518de313c0de8d628a6b36044e78d5287fb0ff429a487d8dba2612105cd4d1996082c6b845fd866e318a0e0c1c1037606f463341c1838236d443e8dc0838307042fe4e698db61b745af4d85a4b604b26bfc97716322b4c3988b4c9adf39a473583529a9727ac639c6df13b531b651f86df146531960e981cd0382352a2fecc6d18e617f46324033806a00cc0014c5d9ade36146bf4c5398a63172747c6210ff53a364db83e913a13a2e0f08a1c9d1325c45678aad0e622d2243cc27b10f13a0e17886bc9d032dc46adc6df16c12ec62e487578aba1d5a25ecc03072214ec3108d5b1f8e014425e8bb1011939f6208841719dd03a660180e91f2929fe7588a7e9ce3158435c4e5b8dba2a02255c6650955367627c88d89b373f045ac4d758c3e1d326b3cc0307222ec40c484bc8b271adc420855f0b264732275cd650cb1125e24b84ea9ab308c429e4c7985c6236263ad189164d2b5e56c84fb15ad319e63a8c790bfa319a69bc0bd00dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc13f8b6f167628e4057427f8dbe1c445ae8e97165d09ce5ab824f8dbe2daa116c249044724b49058b930446062c54a8009125a069c0c38b651f220404033c6b710821f3c36d8ca31f4a10ec56f855d00cd069e4968009063e069c0c38b65045a09240dd824f049a3bc41398eab12d509ce12782810d6a090c8a88273101e09fc36f8b5d165e15740ce8e41098e16aa140cefd15310936124824f22a20a0416e8d9b18de090c13d828316c62d74126855d02e61bac35482ac8503366c139877f101e31bc1218b6504fe0a04141c283050b1b7c59d4283848609fc09985411c821f442ae857911ca2dba140c27b13b62d74597819d0aba16ac15e84d11c8109fe8f18b4484e7090c3f38ee50aba103454c8a9f08da2aa2127c24322a22c5c5878957151e2c0464c8b0483770ae40dd80dd05e20c848ca82a8849320c4566422d834e24b49058009125a069c0c38b650316328c78881ee84470b8c4d041ef952a1adc4208f9103de383c2ae8219081a38c210cc483090225620f7ca950d6e21043f386db164607bc2068aa7153a11b454b41ef8aba33620d3c92d001203fc409853c83171b6c36e8aca830f061c2b380d100c607bc616838f06fe039c111415f85e20a9a09fcca3013b324400bc337097e214a004c0090cfe09cc33c82810506005c18d809d034e24b40af813f0da60c840c581bb0486086450e8a29140228244a08a23045a28ca121c24315321a4c55742438d2a1a5c59b4219a2a20e342af88250dd61fa440090051dca2b420ddcb5716662d242a08dc08317279c4d686950509057e29c8499193642d4389802f0bf210ac174842502bd04fe54a8009013a005c18d81a7125a0a0410086890cfe19e4696828304e604fc17886d30642034c1218249049e13d446a81790376037410c818b0259093e1218a95049e1b7404a8a15144a27f4517915905c6164a127ca951c261b741718aa322ea157473c9004849309245138a171442281c4ff893f045a28aa124c6dd1542258c59e8ac5113a0b8c0998d448487090c124897f13062604497897b130a08b44be42498dba27244eb89af1386275424281e11989090e4de89cb126a26c44e289a713a608b62a08730834f19f434488890c9a3c0c12485f905d2108c214815f80ee0f7a04ec0090cf2074c04e414b8902069a04ec09d002e1a24004867f0cf234b4141828104e6057c1008ead129a24b40a58a0b129605e4400880910161f543b2824f15ea15748a9822d0dd6198c74a422da2a620243ea839901ba08b46da84a68297052c514422d86360bc43698689055a3584318840b0692070204ec0090cf202740e9c4e118d1027654a831b002e1a24004867f0cf234b41418281027e057c100892d05e21b4c069809d09ea12b446a833902f206ec06e82ad1b0a062e6b08630813b002418d867904e60a0c00b815f125a0bc436980d30d12189c04a8281040204fc54a867f1a5a062c04e821901ba06ec116817903a6090c1718e5b13f627dc4fa82fb13f1090e35b88d91082456435f422d812a1b744dd89c913ae1bdc4da418b8dba2b94593896314562cf45628d5116a5057e0048679050238dc3088c68829728745078a3b147a173437b401992da25ba00bc00905060a0433c8c2d002e062c4908019011a0fc200cc0190296005c051818b00120a7415086790da624dc141892102e638f4344867f1a5a0ff4144894c803300241418017053a0a8433c86d301a6052c0c58937060a248433f83fd1c7a0a0c14e82a1014624b44d0809512420d54344867f0cf234b4148853d045a3e642c487db1e1618d46a48dbb1b2a33ac68d80c502be050c00c414b802e062c004829d054219e4369893711a1005e0048283050230b471e867f0cf219f400b85950d8e1884496814b04320a7c6ad83fd1a4d052e10c80dd1e19041608284bc802f0a0c140867d01a20e3c13f40098d121f0406e82d7063640e46b7817300aa39b400480170336326c66e88a50296090c6b08191021a12740b38e1521961a2c0dd82b9071a157c17388011012391c39f87d51dc23b4c76e8e611dbd0b9e23d861d0afe3a642e3837123360b9a1ccc8011012391c3ea8ee11da63b747298ede871b2ce45588b61163225dc5b68ad3169a120464c42b99aee3ada142c9db13ce26b44d989c7138224ec4f489d10ac2120464a41bb812a06ec77884ad0bb2235455b82e304f61b740c1901d03c220046998d710ed20ae417e41bb812a0a1431586dd05c62a6c55289fd15022a844a3813303c2213c0dd8d3a850b1b744e489d71376274c4d289af0906394c2af88ea829718742ff8b14802f002418d82d70f8240e4736805502e635bc06e876b002e358488481910732059c865838d09423bc4142814b0b9a3a820a5ce95203a2024405873f0faa1d947708af510f23efc0a58ae19446020c5704879965e463457644a189420a1443c8b350b9a2c5c8888af290f321e480e880910161f543b28ee115ea4444254848115c12bd650e8ddd21de2b6a142cdfd15de25c45b38aad146e020c142487996322db43ab8af4894326dc4f189c1222227a21c6ca95012a0e3477884ad0bb2235455b82e304f61b740c1855f203a07844008d711b721bac2509236871b2a5436e838d0c560b8c6b18aa5151a4444550462b8dba025435b884110061f3c5888e13203a) (ReplayFast.packedGroup 6 0x2a540bd86dd101e0d8442086b7104a202c418901d255220048ba8a9b1c8e38045434831954a322c5ac482583064aa42ec480f93fa4aa451740718d5a0bac2dc8333062a106435682eb0b66425c097804b00e2202c2ff901f10021b747238a5314be402c53140718bfe407c40486dd0faa294c52f807114b11f6e13a8277133d1f4613d855d0f811d960be8c8a81d744a40754661844a328a075c22501d64b3465182250d5a0bac33086dd1456221c57289630eca22743e84661844a1ab417580930dba28ac4438ae512c6020c4238aa102da19845a840eb99460ccc18a86ad05d6106481e8aab009603ac40587da81d72aac07586dd16a62a845a88b3d164e1d9413a85611d89202e199831525260c140c2812102563e9a3edc4ad0d6e210472e86dd0ec91f460418f008f8313e424090ce8f2309bc36c85e923663d64638476b82f627c23b2c88714ce44f4550471386e6160a37bc4810d711afe36d86dd12d23e4414b8a6c8d6337ec7d3869b06be1ac2112d12904491aa64f78509149d198e13d8302832f1b6c0cb4225853e0892330c19d1969196e2f98cd2852f037c33082970d6d089611285798c3617cc66f8383a33619d463442258db608941c186ad0af23e42326c561215515e636d85790706146c4b48e5f0d5a3bd406f86dd0eee1de44ec8aeb16be1d8439f87d515f61934518808302ee3e24109812f03c2425c565464d8d0a188c6ac8e208bd7152c8c745798a3615bc2bc45938b2626ac1718a4a8af32e4c0689119076e0f341b883830a3613a435686dd0db63e444b48a6d0af2131457f8483222a2d0a262c0df23b63bd21c1c51b070615bc1c18b930cb60e2c32685eb01a20e0c28d86dd0db639a45368b5b0ac213143318a30898b067413a869102ee1dcc85585e3057a13141908f530e2919361c5864d0cc703cc33d85690ad618d232dc383134119361c1851b09d22e4c4d086dd0db628c43088a6c8bd717ac8cb46358a2220ea315c6dd09db13b48c289928c4f1b744fe46118d2244bc8a5429f8c220b94170829e8c23146c2dc82e3112917fe36e89ee8bc30c5419984188b731b744c945a9863a05fa2c9c9ab133515e65c982e121b221044b48e5d05c21ab477a8f908adf1b7436d8b9305c229b2298c615252507ce0f98c9e8a371ab417544e98b8e446404a44bd95b6020c50e44a782aa1782250c1330a3512669478639236613c42e144978be6464221dc1c51b010bae1758008885715b47f9440d823e0f8a205c621194d0ff62f681ba87e3417c293904087332c842fc438d892e13a2013c4610dad00260138008863f029c74d431b927626dc041898c860b01a449342fb8db62baa178d0ad18b606cc63542e78a723bea16bce2d0dad0b465778b4907d22da215cc5c70dc62772156c6dd12790a762f6865a85032b3455e84f7158109ce55985d1155d07ee02881fa8033417c00c8550844324042db4219942e284c50c91591d1106ee350905f20b238a42dd41978dba28c20b7c6130cb1057e34a819d0b9a16a4802414b82de080a080c337207901de2b682211fe50026025800880cf0f9c78b400980ee019c0cb892d037601dc004868902be04040f78d4b04323a040a586b516d62acc7748b3a82973a0413985d71f221b7c5548b2f1dd609ec34b814a84332b045668abd159e086456982a9156907be35081ee8377002403b8197125a09248a8831f02be06ec1268e810abe0a045a78ab312f22cec5b1869719290a068a8824d1d02157c50d86df12d62aa4597813304f61a5c3358e410f2214fc16882fe849b18647af91bf20bd08664d98ad50bae2b3a0cbc92d2416002403b815f0432065c080892d012a1b6c72486dd13422e4c7c88b5518f22baa10cc68900121a8403b819703df18647af81c1986238820cbc00900ee057c496831f032e482c36d88651c922e4c04a89a11cd23e441718b230b25065e03b80090d4215b430c860b236617141d68512831708644a7848512a1057e2f5929c80ef002403b903d0bda38ea03bc0090382062c0af892d1a96002435082f10da64a9435086d3064204f40cb86d100ee14fc6bf8ab0831700240c581c18d42074a0c5c15f13420bc400486a10da64a9409e81971cd201de35086d10aa245f41d684650382433403b8113023e19f42b7415f80121a8407fd05f0da6312c00cc56d003102be36d8aca80330eb4232822121990026004801900cf005c178816a803324b4004831f0032057c0338a8f15322abc5548ab305022ab42dc824d02022a22033c009125a00640af824901fe3a045b28243055a0c7c13d80670c4a42d48a881bb049a1ad42af8ea10c523b52033cb65048609cc14e80ae803324b49058b93125a0ab407f809502be00240c582b91f2217e454a82e300ce1adc31290b5108207bc09e8b1f081a0bc42b080191a9204cc5a342b981fe39a20afc15f00110ab64d08d4a8553120427b902e834f2d7436f8b6e830f1b6c5ad40ff801218640d3818701fe005c11142a78dba2a3214fc6dd134909fe36e8ae6845b1b744da89c30a622752111c6d30dae19d487b41878012069c496818716ca088c121822d04fe0a0c14f82a185022a3a14fc101053b09ec35a8f910dbe1c445ae8b2f06e63172144c4c505790a0e8428b1284ff08b411182430012069c496818718de0404057c27b1f22)) (q (ReplayFast.packedGroup 6 0x210435b84f51f650a9e3c4881b0d5209f62d68f7e81d71b7407589ee83df065c35681ef054e0fbc13e86dd1f222a3415682751a4909f613e842b08090fbe03b82a704aa39da156c4190db10a9e0cb83ef055a0a9c13a86dd238e2852156c27d08560ab213ec55f0d5a09f471843ef832e225434886dd07de012c3b743ef8aee1adc4208803110e40720f7c19703de0fbc20286dd255226ec215c2750d22157c77a82970eee1dc44038a8b0dd510169548d8287df07bc0cb8e31054e157c356827d81be0a5c13e875c86c30d8431392a910f90d868e386dd242d0ab67188275238e0ab20f7c1970abe225434886dd14b2293c48787c10e25065e03b81970c4a07bc10cc6870a7638820f7c19703de08641b086dd1616259c14b91e503050d860cb81ef04321b745858967159223cc0258b2a84330c7410c807710261ab436d86dd12d23e44565829715fe0fbc39a8b42864f139c337824a83df065c0f785b284330ccc45541ef9cee204c03b419784320c9c1b08e6900ee14ec343861720c2065c30b817d0db61b745c9865f159607bc89e86610ee215b43b4824b03c600621b0ce77064f01dc10c840506c2320430e832686c30d8403b440580ee08642d98361868219dc7dd427f928629145278e4514c5086610c827f00ee1ab473486db0dba25a47c88617052e198457f82fba55646cc215427f9cee086610c827f0bc232040be86dd11ae20c213fc5e10b65086603b861d04fe0bec10c8c81064f05f436e874d1061086603b8577080a1a442c183270096211c46a82970d6e280c10c8840864f09d4348861d06c205f436e8841064e1adc025874d1c962ada2c1c24700ed101602585d9052e0a9a17dc5b3112a1a4402588470dba29645278a5f0fa229a213fc7871c6209d403b86dd2276184212ac47b10a501de2bb86ad05d601da10ec02b027501de03b821d0b96093404a884704fd087603b821d049b1b7417d421d843a01dc14f8173049a09d4170832704fe211c36e904b15d1093603b8d62823b047480e421d80ee1b74529407784aa18ac202829f02e61ab43c886dd0db6063c10e8b93134209d489e92a9064e1dc43bd8e6916b61da442485a50c3215b403b90d915961a1c0f186b4843b063c0b9821d058a18e210ec61f0dba0874126913d0eee201c2c183731aea2c22126c74d1545087636e855d064e19a413a8a8d01be08720f7c277150501de080905f03de169403b824c8f230a7c36e8e77031e1e44162809c8f2329143488a591b3a1c4e0258a5e880b10143328968880b1e1c3c88787053e05cc7188275080a412c36e8966880b0a7c0b987870e2638c413a83270d0e101231cc09d031d101614f86dd12d22594309905f0d42040431c818f03821012389c7130f230b847184713853e05cc3c88e3104ea44f4825877712aa201c3894791853e05cc7188275064e1b744b4884712c91e1e36e89428edf399452c47658d5a0022359c01702d50a7e894829f00e119962e3822d0129198635986db172628c43b28b5a8bab1b742ea9129012a171c73f8a6d14622a9c35086e302fa1a4417082752272066436990ff0ee1197e36d8acb1a0e15bc3ff4611928e2594647893c8bff09d4812876f057916e68b485b88b8305f40418cc28b7326541718a4682bf15740af42238c26088a2a4c5cd0a9112867348e8087ff0b7c4cc43f18ae60ffa191c49106450e661e885c0867705f46494071844a095403840778ada01dc7f9929f1e7d0ae6348889484ab1ab42e39129012a08b45b282b90d4215b48d986d307e2182c36192a2845b1e641c0861304da312432a4071a25208b44d0822d00e21ab43308255073205ec36d86dd1726341c4cc92a91596485c5af8aeb0ee20cec3ff83270c321da41b8837309ea2d6c7c8869b0ada078c1264399845a088212ac071045a198418e86ad05d60ccc4558b931cee4aa4734422da25201c436c91b3073216e436e841910a649b41de804b04aa08b44dd8017094116e611292cd073301c43c885b9073205ec36c91b30832214c1de8255002e1b7436b92170e86412c19381eb16b10e6603885e91eb21e4411286d92366106442983bd04aa214c02586ad0db246cc137861f073214d400b84ad0943128436b45b980e217a47ac87910dba089436c91b30832214c1de85b904ab40f412a90cc8b731ab417588530096297c36c91b304de187c1cc8535002e13e436b8a5909430b147084419866607a4059802710a501c6894807081d70784527407181d601c411089a10d5a05ec20c832106661b6c36e896917262bac5658a310c220cec3c384f506e20dcc0998f910d362d0a20cc17b0db61b745c98275064e40f45ad42218d5a0bac73b407181d601c411084190fb621f40be91c70dba0c9c4eb884713a910660bd86dd242e412c19382950eee1dec4038761109215fc2c1855b0cbe19941b886b709ea10642dc905f0942152c34d88470305128682f853f207a0c844238b4115922a9425089668b7320c457389652196020c0ef875e8833203c4238a2c84431ab417585b90d5a0bac07580710bfe05e436e8a4f14a6250c522890f01061a441108a69108e16cc0f091ca84431574802819d02be20043be86eb057a08842678a5e80e30c541998419207a01c4405887d02fa1b7441892a71349202e19983150832425c097903d0096) (ReplayFast.packedGroup 6 0x11a478c845d08fa42fc48789178c7617ec6c580b30472365c2cf8459220d243e26084cd1a5236f478e446987920f2c62b83b10766362c2598d911b1a11a44878d9308c21e6423e490f898e23843b3c2ab199511a61d983c9096611a22e1d2e90a0111a66ca86c10b86167c04a80ea876314443b38d8b070e117c191853b08d219ec24683b1077a35ea475c35906e91d9e2888d910ece10cc2108ccb1b1a047c0868c571a52239626688e1a5c63cb23b3cd911b1211a434d848d1c2200140868d931a7a34a426487670d5523666a18d28918b167c1d148ab81723af4043487b822e34a21b1c41706c521d67618f4a90430f0c6c5481d800a145429588211b191ef61dc8d8a8c2313340878d288b73365c296c44f10e912ae2278d9688d70ee462b441f876e365208dc11b1a51106e8848d7086830834131432f9aca438a181ccb31d610a668138eb084fb44a400485b8842b32b453e41098c16101a075c0eb15a20ccc08481a7042a171c1758a7713ce03ac5689129155e32845b692a910390856084926d034d03ae13e8b6f01d6085407c8b16842b44a455789e705d629dc16f897501be2d74458804b166d03ae0758109013a069a075c109042a186418e80eb25262c5a075c8ab16ce042410a80eb15e6127c8948aaf04f6231414c4215834e22ac5b38b6d042a2314084826f162e157c181910d10f618442e3852c860745144ba427d8c76069a10ac1a716ce08544558109058a2d2c30f826f22522abc13d8975026609f418181df0f2d09f68948aaf0f161dd41ff89e6842b042418e8dea821312ac0d3821515e604240408e6a82130bac53b84ab034e0854579916715a228ec8948aaf04fa2d9c08480e9166e05cc4f382df22960cbc3bb8e1d16d909f61758a770956069c10a8af322ce2b4430e8b5d147625d48948aaf04fa2d2c099841b16da012c1a08b370cea182c76081df0fd61d843af441b83c214247c5875e84fb14ec13e807716d90856455821516ce069c07c84aa842b0a4451d89750106069c8fd841b08d61ef43bb87790ec21cfc898821504b6051c0b7812f16da425c0f08ad088370a448fd8a3b12ea020c20f83710f7a1ddc3b087bf2262106c1f381df034e12ac7988b6d07d2389c5a547bd91b228ea20fca3b12ea020c0d3841f20ae1ef42e38805045a3a62255c4ab11570bac53b44ab962e25d451d9129155e09d40258b371d4222aa14cc40f162e1844886829922421de42c087d5095522ae455872891b344a4557914b13cd20762f98b6684fb28ec0f08a7704ea123c2af91fb22be1e2c40e827d0a1123160bd89e6865f0e244ba80d1065e05cc5a58eb1026612143b88cf11c8e019e0ef80670a3d22ae0bb89e6913b252406f8a8e836706cc29a489585ca290a444c2df05c6298243ec9c705c2264243cc52b1e7d071e0e38d00856f01f479542b39a6a0acc15b48758c7a11c2432c90b182d16962d289f2909b21344f2484fa3f22122426c84913c247e44f9484993c6278451b483b84ea0674426914a90631744130819d1d72452a412c261101f05dc6d1480b831206040174033806601ba401c6f51dc51f4e4a48a011a122a223e8cfef0cad1f063e087d118fe06fc62d47d183ae06f46d347c19b8a31ac0e28d7c8ad3186c2b486d70be6195462f86568ad33bb42b44797863a35b22b4d19f0dad0f7e3cb8f9f0be615a42b3908707bd1e5e82a85671f3d1e4620b83798e161f2c38487a11d3e0d5c0cf837906ee166431d85770bf10e661cc903e8f0f06d4462476f80b2014c929476b96962a7c0ce89d08ecb0ccc650475d88a64ab481244e38b9a15742d544df89c6137c70a41f98ada182c7f7821703f2063a39ac449082220f2379c07d206d115e39187a709a2115c67090e68ca7194c70a42f1884648020d9c6f30e6a1d740d982f1099a30f23aecc4d099a30ea39ad0ad039206f4857436786ce373a379c6f3099a34846118c3e8e2704ec71546f385e2357a358cd8b08ae364a317c971159e2d241688dfd0266351a1cac623003e06241ca808b01a218ba2b5c6230ad606042ca46a98cf62fdc48e466996361ca44bc46318e8a3a72165c5f30d0a11ec783838919ae122c1658f710cf619d44858631195d198631085672185197e50e8a231282376c504463987ce37d2315c64f0bf1189e8db8a648c234acc58b45d5825e21d22e5c4f70e5116b606f89c08b4b287406f89408b07249453e4557a2c21ac20e6c1cd0ed6262a0e6c17902fa266a0e3c0030f2e083468c41b5836a31945358c46836b071c0da81cd18a9139e0998a64823b05f408e442b94de245c52e4419811a30ba202cadd15ad0fbe1fa817086c3063c14f41d9a5a20762193c3f9005d060e57e81828573153492c42ad88ce1b5a153c54d20bd09fe0168f4e848f0cdc6258c630cea1bca0f7c18f00e100263b2862b0011065e30b88e081d70c7419340cd819a0a3a03bc247049619ec33a85570da500263b28009012a171c03b819703de338c2b6824b01d507be137887a832f01dc00485c70aee458c2ea40eb8ada06ea004c6ad001201dc0f786870a7643140f7819700ee03ac13f91670db61b745c991f5146109fe0cb836101d707bc03b80eb22ce39da075c2b9032e07bc2af8077112a03ac36e8a4f054e298c13f878b0fa6121438942a781d61b7429d848f054e))) (q (q (ReplayFast.packedGroup 6 0x34a2115c44b04e108a611488210c76363c0008d0d0076112c1158d8904e3105c455422b879e08a66c780011a1a00ec62b88771b123cb402486f9081e104c6c680cb076a362c0f98d93014e41fc0fccd3d0a2a013a0f9c45710f507660008d0d0982137442c8d2882a3315c6a68d790f0e2142065c4c1076a0f3c1e383cd1b16315c6c78d951e5a112c06586f8826b01e40008d0d0186055474882390165013e0008d0d0286031437c86fb0e5e1c1c0278134807b00046868d3d0286315c05a8d8910ee0b346c78d910776362c1e983571e5a00f46ca404f800234340a18151029e364c6c38465143e24ac02741918a2a38220b3c0c30a8d04360948c56821344b414f40eda57a3b4439a40e78c7a365a065c7a7118903262328f3f2102103c66580b908dd01ae5e4822880af0f2c62b404f9ae2177c6bc40499e5a02d479c403d807a1be2002ca57085500060248001000a109c1554005800a137a01ec7a71f92365a002cccb000200146c48f2d0df21e9c01e83d3077a36446c58d9708b216fc791403d99960004024845d000a362402780c9007a01ac0028001009211740ec805708f60f7c073911e8193032c69e8f2d0df21c8c0648d29018e13040158d950f4e01ac000804908ba00146c49211038603b423d83df0ca2101c6cb81f925de0ba46c540ed8002012422e81d900af11f4207882d040a039c22a404f9b2a332c79686f90f4e02d40358001009211740028d8903b2013c90881c300aa444c02b80ed08fa0354207842510ca35c441690bd040a0d540c8827102ce49148688c9f012a37f2076c055009200146c4800108f60f7c076405780d6070c15280552422365479686f90f4e01240028d8900022f242bb805708f603b63288d9725de362c1b2905501da13ca02bc45d0219013e6658001009211740028d8903b200f402a9113054a013c2bb8057105a08146b091090322059c0f9845d08f642fc08441f388ba2f24086c2f108f9015e22e840f06e611f4498808324da25fa027cd951e5a1bec3cf80b500d6362401f845d009e103c23e863b07be4b3440b404fa17a0dec1aa83571242362c4e983bb1b2213dc27e89c50a16278a01ecd9519963cb437d87071a9a15ec027840f105a00f41058a711af1013e23e829f0c76205a024c10d1b1a0004694804907a60ef41eb8d911b16315c26688e103fe332c3d682ab1c36103c06384330eb501266c680051b1236540918d9100ae013c02480551996315c6a681c30af637c207dc59f24e5015e69480050002076427a8057098213242668d931b160efc3a186c105d604043184057823e13d469480051b1200040ec8c5707c200e422f800d0df21c8c0638d3d12461aec7a6400d98ae01cc796921103863a9c665400580020f1c1e583b30792364462b8d8b021a34a426680051b1a23849658cca800b315c6c58d911a5213341b58d951e32117448b847c8003363c0868d290956100c6c983ad1b12048c6c88001098213346c5835d08ce0e9a000c4031b260eb46c480571b1e07645e480fb1b1600040a9814d1b0e34f406580051e9a003487889230a2a38644828d8d04561d6c2098cca81f7100c6c983ad1b12015c6c7835d0772119c62b80bd016608e46a18d3d01963d340f9802e8003048c6c88d8f000203ec37c811f1a6e315a07dc7a70e460e7400a80fa8807363c22681231b22154c1d68d89021a34a423484df0992100c210841f1b1511a626481550e461fc440a8545086734f428a8004884302f422685530df21f0c3ee807508e6176c2814403817a055400084571ce90eb66c783ad1b2611340918d910aa6043469484c90806055469e80050a2a151408f87f318ae1bf495e4403875a364c0918d911b1e043469488151c361bfc95e84de875b047c0ec812306e204346948d8f18ae0f7495e84670df21c8c3cd881d1a7a031c2608e0b05d61d141d3c4691e790dae2198421199623846c641d98a2236441b58d8f074e07641d68d890d3612cc6c583dd0c22100a259c3c518ae4af438187cb081a1cd46c684f1081e365c227883c880714441d6869b1b1207641d38d9106d6363c24f84031b160f1462b92bd0dfe1f8427f840d8aa6364c233855088070eb4288836b0736047c1ee43ad874e14446c8836b1b1e127c1c3837d07a20edc62b8d8b0ece16fc20141d986d614441d383ad1b163c942608d911b1e127c1558ccb03b236241be83d118ae100e47888e11c361f846c684ff0aa6364c43c8d3d021a031c69441d98dd200fc20b81d8875b3c946c7849f078a0edc62b8d890d3600e495e84f105561bec6c684030f3e23aa1d3c5111b220dac6c7849f075a3c941558ccb081a0e9c38684b30fc21bfc79684df823e315a259c4c1179213fc2808553053e137c6c943ad8a220dac206851106d60eb408f83e4875b36541b58d8f070e3db41dc8ccb18ae02e479687030f960eb41748d8d1b2e104c29643ad875a11a608080b287634af42088359214a1bea1b5c4691b120dac6c683590762127c2888d910556332c01f841506ea1e743d287a70e063cb462b83bf021e362c3c18d2886d71e041d8845d08fa11a427a869b06d6469427884b71b1612cc2dfc4cd021a34a2259c5bf1996362c6c484b307ae315c6cb8f2d08b21be43d38f228967117448b8d9488d30ec425983b31b22362c1e4837d1b2a) (ReplayFast.packedGroup 6 0x224493847c8133011c3788f5903d20fdc1458e22812f068c045851505ee000468680851a7a031409b814f0662361a045c465009e332c6c880011a1a42046c481a3011638940d284091b16363c20788dd0f3a1e943d3870312264af4694811318ad022e0278ccb0116023c0108f3e811700046868085009e332c0fb8d711b2211948408d89094a36ac1fc80970cfa0a2c1298047011601446bc8d4d0f0e081c4bf409783ee0cf41894085809e332c00080851b26119429580b321e204f4014801d0056035c18b808f011a1774463843103d20c6412887ed19d9021604b804f19960f9c0428d8f010e36442a980011a1a3d642168d891b5612944a94097809e332c1f380851b1e021c0238d910aa611340008d0d1eb2103c2168d890086129404b846f0f8e3a7c74987a10fbe1aac68f837506f614146c58d2906aa00242318f5705a60a1c16a4097810a363c6c8804f19960f9c0438f59085a36240008d0d0086103c3788553089a04bc04c8097017e35e4089821b1d4e34a46b88d4d099205742538489190d021e62b80bd007502160278ccb07ce2f2422e8427010a364c04385251eb2023c0498c570076008405d84071af218647a04087809e237c6654085884e14ac43c81a5005600842b9814111f60242027cd91000234340438c57016a3cb40428d3d02860b34027800b03223622042c3e7010e02146c9852b014a11946ff89091c3d02961f38087010a364c62b8001014a34f4484812c814b0d940008d0d02860a92043c087077e021c2318d91000234346c7800b028634f408980b31a5202946c9852b1c2e47ac09e40a5817211342648134810f364404383cb07ae36246ca82711b16000468684cd014a167c1d040a5894a4b4c3d640879b1636440008d0d1b1e002c0a18d3d022634a40528d930aa6021a052c52b08ca3d5470f4087889605540b3408598ae02d401d404d9b2200046868427243e13c47d383b3077a0efc6c48d950cce315c25280bb1af207ec6a681b90af626f2024c0b5021900ee6c88d8d0002343462b80350076363c2a9844d257219046cb403b8a7e36440008d0d18ae00d401d806f0df21bfc3d387230f661f8468f8d2900920ecc1e48d8b0d62365426388c48093117423e8d91000234346c483df094a1aac6c5905509e20ef47d38d950bf618ec79782391b2e116c319859905d213044df8500807711740008d0d006a2f24207842708461094665806f00921be40a187930e4634f468f80b31a5208e44828f571b0e0bdc0ab8328802b4b8c037400b9b1e0134042800b1af200546ca92110c9224e200ac00b1af2021462b80a5002a01642c58837040a082420d400b810a315c052801500b200046868087018a34f400580c11b1e02e401d80491e5a103c20986fd1b1a0d7c621887902c6364c6b8844d0692365c6c38157056d021604380011a1a030c1384015809a02046a68015040a082c10692051af100566c780b90002343401d80850e123a7c0708d95014a032404380150772362c225859f073d038606483d1014903260268151106e315a043c0a5009a0004686803b0192021c62b80491e5a20dc20786fb040a39ec07180e1093e0a4408d8151032a162c1f1411b8002343401d80a50236021c62b8f2d0df639ec070829101c6127c41b82050092103c026905502a201640ca858702ea35e41048ec71ae105d630a925082a308140408151240a082a043c0a50772363c05280c91b22046c0008d0d0076362c043840f02ea038c38c87210e5e1f8c0f98d93098e154c27f41f386be0004686887920fe467c69e851520fa053c3dd8d8682eb362c0648d9102ea133413841759b1e02e4064811b014a0d7c6c5844b010e0f440ba8d9501ce363c6c5844b0192364405c84730f8e1f7c357850282eb103c6c8855309ee364c0d18879047234f408988d8810f363c6c5844b014a03246c880b90002343401d80870e121c2c74f871d0f96038c23784f707460f442cf8d94823703246c780b90002343401d8d8d0826021c384871d01c602940008d0d0076363c6c88d8d0826012462b80b9010e1c2c3e5844908de13dc7b587bc8193363c0008d0d0076046c62b80c91b1a104c02440c98236315c0528d8f01720004686803b01020ed46c5803300921be439181750192364c873887a8193000405c808101960ed46c580330e061f2c225835f0192029c0fc4175881e0ed46c5835f03e60f346c986dd1b2a467c50890490b3e03aa08dc3cf014b363c6c488850e121c7443b8c570002343401d80a51b2208a4251811b01c2208444287090f423a7c382841700f2018411583570dd2067c1bb86e10d2605d42e482791d51046e0008d0d0186046a114c8850e121c7405c803b06c6005407140a5910a1c2438e80b9094a1c7c00a8362809b363c05c80011a1a00ec1148d91009a3624252888506c61c2400a80a4809b18ec6c780011a1a00ec0268d8d08261124455404d809a08a46c8863b1b1e0004686803b0556364c2a9844d257211aa155c04d06ba11ac152c0011a1a00ec7968049081e13c443c81f8809b08a431d8d8f01720004686803b0102362c22588ab081e104c6c6835f054a462c43c852720fe467c69e84b90a2a013462b804f006501361af87bb0ad20132152cd8f1b16112c6c8863b1b26154c95c847318ae1f0c22b82718226)) (q (ReplayFast.packedGroup 6 0x2545858ab9066640f45848561002a44a45464015961e0ccc81e8b090d1a26ec1758a5905ca05dc8a59237107642ac025877715f2204426785aa801b06bc3509076801729bc4ed82df15510006000840f001a362400a83b31b1e002c01e8d8c8003008462b80011a1a00d400a800d1b120ecc6c780bd00de1c0c3e5800b1b1a11241db8d9501ce11c2006c0331b220004686802118ae00d400a800b1b1a12941d88d8f077a010c37d800c8087000468680331b2212940108c57001636341ac8015006a0ec46c783bd1b2a0b3c6a6879f06ea103c20a912d199500ce0108c57002a002c6c683bb07820ed46c78d951b1202f495e84110e061f2c2dc4021802a0ee40948d910042363c00a800b1b1a00046868d8900860d6420884a506ea239c3ce87a30a2a1e6c3f083a90bf60f146ca80950a0a1404260840c80430efc00ac0330042362c0058d8d000234340238d8f0226315c01a80bd0029011e0198021001636346c5835b000234340898c57022e00d46c888e1199607fc04f92cb0f5a1e7c6c487e111ba129420781090a0100ce0108d8b000213040198d91098e364c0238d8f1c223e9c70588032252002c0008d0d24e2042c7e2801d1a7a3dbc0a18098808f362c0198d910042044c62b80011a1a00d426184cb0982002c6c6835b08a2018403f8047017a01246c4806f09f613dc37c86fb0f4e1c1c73d9273009a042c7e2801d018234f437080e51052158c13c8ccb0dd620d47b68819011a1dc43bf88cd0bfe2a3c9388f0e809b362c010811318ae00046868035017a01bc37c86fb0e0e1e6c0238d891792040c0268ccb1eda206402984391c420232026cd8b001636340008d0d1052104c69e927b0ddd01260058d8d0002343401a80bd01da01bc6c487030f9611bc207803d8826022a019c1170043362c6948021006613340948d90806700cc694800b1b1a362c0ff80011a1a030c0058d8d06b611445e487a90f5a1ed470d83ed21ce031c96085fb1b2634f46c3904f048a0c1c367814a804334a46c5800b1b1a00046868c57006a008402481fe8043315c0198d291b16130426884cd1b2636440008d0d006a002c6c68d8b06b6114401e8d8f017a01bc37c87030f4e1e6c3e5927307da008423840478016363422892bd017a1be43818f5d0f361f2c1d48021202d00f66c5800b1b1a38441e985151b2a1bbc3db8e9f01f500ce0008d0d1a52030c0058d8d1b161144207803d1b1e011c6c4841519963d6462b80331b26118423e804d099a364481a912d07a6353424b8d9503861e642bd809513c501360218f2300931eb43d88e1b0e0629e491a40479a5200f46c78d8b008e332c02b800b1b1a0f1c4728d90808f00f49658d8e807b103c0058d8d082610446658f6d1b1100ee0ae914e804318a46cb400b800234340058d890086008401d8ccb007a109c1dd8d8b07aa0f4c0308c571b2a011c11c8d971252167c977845906023d7404d8c571d3e1ec47518703017601cc6bc81fb0371011e624803d9b1e00f46c58463016600846c78047007a362c23183c11b2a045c694800b1b12315c95e87010eda1bf405e805b047201246bc92110c9209a2024c4ab04a229c46c385e51ae100f6010887b0896008401e8049001636240238c57257a1be439186fd017a016c8738d93014e068c69e823900f60534751404980023434061887a808f04a4010403d80163624010803d0df24af4086403d8982002c6c480210f4e1c8c3748d8b09b207646c9403b80761434010403b8042002c01d8129007900ee03c80210002343408b8d290186029c6c981550076312411c80471b161ac426880491d21011e1dd80208077008408b8d29014e364c0aa80011a1a030c02e8079001636240218d8f017200ec2268d8b08c602cc1e183c1047239bc006403b889600ce87384d10f921cb2005c021000234349788ccb01960ed46c5803b1b1e002c05c81431a7a04a462b80330df2045c6948457014e364a01dc3c70043013c665803b008e00846c98d91000234340478427085a363c6c48553094a013427f84c904e101360008d0d0fba1c8c68f8270807700846c9804f199636441f38c570076021c05d8d8f1af2109c02681fb1b16131c0008d0d25960a7c6c484a50b861aaa010c0011a1a013c6658d91179200842078427085a10bc2188d8f1b12025c0358c57257a1bec3cf88dd1b1604b427283e5072e12cc2d881c080d700840278ccb085a36242138d8f081e36440008d0d00d6362c46e879d0f4e244c138406b8042013c66580011a1a36442168d89094a010c2138431081e02240428d3d018a01ac6a680a50e3e1c841e287a51b2a15ec1bd40a5878a00046868d4d1b2236242528dab1b2a165c360857b16262aec04a81331c662c0a035c021009e332c04b842f00d5025e0008d0d009e332c010842d1b12109c6c78dab081e021469e80c5011a00046868d91094a010c023805118ae353495e86fb0f3e39ec1bd88f702fa47ca010c04f1996024c0008d0d012e362402180851a7a031403d804f199608140528021008e01448cf8c571a9a17ec02d81a3047207ac6b8815d03ca1d6437e86e7257a01bc1ab8d8f009a362a052c04f0133023c6654097809e022e7b68cca8113013c66580970e661bf404492f11b1102260d1808b08ca02140278ccb0132315c95e8d8f084e) (ReplayFast.packedGroup 6 0x1e407682ab2146229c15b88cf10e61e343c787610f7e1cfc4318f890292028447680dd184e0ae434385371c42222a15cc37100fe01e403e875f123e44cc1c888da856f03b418a85eb11ea218c453807b00f2028494988ed01be1cec7c442aba1462452152cba5174219145d342a39492312a14ec82f00010a5629c90c4851b09bc30f85fc8417082c096421d98b20874187428b89ce2942144cdef19ee104c6f942878012328a13fc295025909e62b283fc84e31b7409642699446002451042618f223d2a0c9c1610325094e6f68da5038a31f20d7c1af0162348a126c6830d320d9a0eec5cd03b909166cf8e7d1b59090e6fc886b04ae1fd207bc2750d2a1df4406913f057a16ac23f80f7070908ae13f92c91d3908a6240827b1d51086e0ce82df000107ee18e8353042e1fd2010c25722460d4a00bc0172416005c28d86ad000a011c25686f50be62c549368405053e028c46a808308aa1b7400180df0041032e2f9920a802f44a4004822909f6086c5a981fb0a3604b4347868709ea2574651822b0aae02ac59e80cb090a2d442b090ab1c8244dc29f80170dad08ae13a82e10d1e13ec8b38333053e40f40b98b5113a61dcc2b0819d051242aa10dc4f50456010c10d80f912d1010e29d8323020a0e4431080ef0d36010a115d129045213ec0fd84f503c605cc28d812d0db600cc311818116be1ff46638b5b16861584598421b845213ec36d821b01f228c210dc51b045213ec096912903f613d40f1817322721dc472386db04ea002435680f9108a086c5af8b43090a325c1f4828d015508a689480090dba1c5407c8b268437063407c8ae4841b124c248880b03c5082e75a80aa8047008c61a81c9037a33fa104ccfb186606f467e42079b9239f46e141ffa3661b8a0fdc1ff0d3207ea0ffc5111f5a07ee5548009172603e455041f98dbe04b20fbd129112a2a620f9c275225507a62ae83ff02f6173481441e38e9e08920ecc31d1d1d07062408e2f0ac21f548ec41b9a16206920d3d0a3034b26844f5419985be20c20cac3990e95064602f86f2831b0934388418380ba21820bfc539057105d654a824282cf39dc53e415da25229020abc6751d15055606f8483026632144368f928117022c88c4151a4262aa20a6c7ff015504b689490a314de046c0968a6d001200cc5334141a23637e436c41379b9a3182096d129025a1b6c537412da1a204b42fa8a66825b00248518a6e823704b408d86bd14dd04b608d82f514dd046e08d812d0ace39dc46885e10d3e122c1128569066e3fb2096c12d0db62c54536412d93de04b45348943012a294c11286db14da028c0419129148a446c4c9819d0cb504d689484ec825b046c2f391808237011c533410998da1b7c55480c705be20c40d3810920bd04361ff914b16d616a451f410991ae09240638277021214fc08086a112d622840598b2f0a9a1b4c5a283211399042646b8c6d018e092413b86a10dbe2acc369832102121e2c3ba914b13d50426080924105fa2dc40ef81a32081040e81d924081f744a416f8ab2815702ac56580fb158a1b6c3018acc81f7011c8518acc815f02bc055c0ab22822b3402385e7158902ae4d7912901da293c5639141015503b685182ea81cf14ec6b340ab8156039c56540ab959a174c540819d0d220b7c90b88bf1186002456280fb0bc60af40a98103140a452c3bb8751102248a412f825d06521e5407680ab159218b43a44103959a00240198ac481f71dcc0b9857881db2b342e98a81033a2a0416f8033140a452c3bb87512452096c2f9838081cf1b6c56640e58cbe27ca071cae112bd02d605a8fdf0935038625f829c81af2cb453e40cb8bda417c89486a102020ff42a8867b20ee3392064c31d2435031e1758582818b3e5411240c388ce1b42056c5491f7a42da052c0990319025e89489e9012e16ca04fc4bd01064b1a04dc2a32225026691f8590812f0b7c558408f913a2932046c5610c01022e30987d111a102262cf87c480d7058c0354087928a25dc4b88949255224ea042c84d1ad5017602e90970a563a6a035d1770cad017630e805d0a724182030cb9d00822efa02ec66d00ba47ac6b2405d80ba14e430e844080bb187418c826f00ba08bc0f484ea80bb017430e853906321b3403081e9043e0cba030c26f0ce61874185865908ee30e202ece9b0632187429c852b07e61b3418c8673211a287c188405782e61ca2029d12905ba3aec85d8352809f1d1c112404da252164a024c38b15e1011e8948008808702347e3403d83063a5201acdcd1aa900568519129161e005450a8009160e3e44019c26f063a05fc2f98ce6802b00547c89269151a00540198f910b8e0054586904905ba0bcc4dd8a591062175c584843f160d00ce5468021002a2c340198a59006a1a644dd826105be452c418877716121d442b69229033217ba01ac0151f2100ce00a8e831f21008600a8f9122522a347418a591616005458689bb04c20b7c8a5817710621ddc58488070ec2254c72a80ad160e3c1c56c4015840a00542f091290c262ae4546827b137600842f385f10ace1a7c91b8b0f05d60b8c52c922702ee1dc43b987690bc6078c19082cb0ad100868948b07001245045874015961626ec8a08b0f05d6025452c817705ca005413b880f2096096c583861b0be6195a00ad141161e)))) (q (q (q (ReplayFast.packedGroup 6 0x268430981570dad061634c86a50d4203b407580091c0a046c0c2882a82371b7408d41858d421a6407586750dba28b48a587790faa1b6c5ad8b5110fe3e7c00a837109f22c72044c0210112061c0754089800202240c286dd138506160ce86dd1521022654c8a610436271a01fc03f011206120c3c6dd165106160b5871481131a9401f86a101da022436e8a9b025a272410d8b3e81131a9401f800902d61a8436e8089030a2d42044c0ed01ca00fc36e812d02d61a8434586750cf2188c0fd8089030d07ee2e381b502e607ec10b80ab1d621ffc3b880171c8e18e478b41b58816089201fc16b0d321a8407280eb030a188c04485a904d608140cd81811d4e162c05986990cee039401382ad007e068c05cc36f087a18d429e403f9baa33a46ec8de11e9600fc20b80b906f1022600086a10cea163c0da82ad011106d62a88ed71bca16846ec41858d321a840728b650bf206146f282ad0aa1066e33a85a90c4616541c5840b0a79061634c86a10bf20222072c0ed2252393c072818504de01fa08ec11d13a10616072813d81da013636d804c81cb03b405082dd01ca03b47279129030a40f4025817503c605ac0cd86c70d961b4c6e88675004e195436b85c708ca182404b813d13a226b44ce898d090a474c2f989e2827b393c07280ed05ba44a40c2819b0d961b4c33a8dd10d8e1b5c23286090a7e009c32a8679207a03ac025817503c605ac08e8485036a1fec2f991290016078c426813c836b025c2b085c705ba05ac15c90190fd21fac402881f0be6404c42681df203a1fd400e862e830b06148d480270cb1066e81e8e4f01d603b489480e52246145c1a7866d235233d47d78f210dae0ab43278097057211946d08c3707d20472045c5f3011504f6894813d05be001416f89f314e640142e68ea910020ac4821413d955a2a3c500808f1dce401208ed129153e0b7c53240e585ba1af416e80ed055e039409e827c81cb0abc81e80ed22520b740b5819b0ab2047409e884d031e039436986d7045a05b411180930cee19d42a690cb124e02cc0b781f507a60f5c2aa81b503073bc418d8cc0827b17cc09e40e581da0b740cd855903c644a400582b7055e05ac81e811d057221340c78183010e1b5c09e854d1ba2249c364865901260f4c660855701060392114ca7b03c237f44c692a91401060e16e82af0b8e04f636b854d0279047607580ed059a44a4005817503c611ec8b081830c3a0b2c04b82b7109a039488e8087045209dc08e8729162508a65268a5d045229ca167d12904ee0b7c3948a8e859b44a45428a5105be26ca15cd12914aa26dc16f8a8880ff01fc0b342b7a25213d427b855714b50abe076827384e60abc17182df018d0abe89481a50db609ba139d129172644a4633800a843b44a410e82af04e6174c4cb42af834a26b42e789a8843b08740d282ab05c229d2155d12904df1b7c005421d85c60b7c90c41e383c6222443e41e3a25207dc4d1419b85ba3e0c20e86790fea01a453841478dbe069209ecdd1124e0b62051c0ed01431b7409a407f81f6069200ec13d0276007410e407d8b9a436a03cc07900fe051a03dd13b093101e60cd814700f601c466b80a10336051c03d84e90a360adc03c88ff1146436442f84f50556078c474407b856e09bc0b9819b028e01ec03e80ed0dba04b467880ab0066028a137c881028d066e0a391290a36066a03cc079028e0adc440419b828e066c17182e110cd066e0cd886880f3051c03c8c7500ff44a4004826e80f301e403f814684df051c36e890680ff1b744384079828e01fc157869105c60024038826f0cca01e2137c14700e203b4050818f058a199447186b709fa241a03fd12904dd01e603d807f00f21a142f9861b225a33cc6758cb10ad2149419f426f828e1b74459419b828e44a4172888c8143210415b826f059a066c076878905a61a1c29b82b9059e028483042d38e720ae403d8079113e238c7c4885c83372104076819b02e639748948147001222d489c889e83371f9c3c481470336011c167c883113d066e0a38047062a051c03d807f11f23dec471819b053d0b360a38047123109be07682cd0d0a210472e8739028e01fc03c912905a6186c83080a304de0b3c02e8225241e0b5420e804b225a04ac00b8cee85ab148474d42cf90821f9c16b8147062a0b3c0cd822502e60b5216bc07b00fe226428f851d090a14fc8c7889685ab1f9c72e814700f601fc89c8869115e0b9479d851e859f210405186850c3641843f38e5d0e72051c167853d05aa0b5c0b9913885af1a1430d90610bd210d442942d580f601e442a8f891159028e342861b20c20c5419985e1212e2c540a38225014615a47b8884b0612058c16b85230e250b4e45188b7028e0b8403d8079227240940b980dd044a300c42f8f8911d10b36420912901da206c3c4807f00fa0b4c2ad85670c0a0b32167c07b00fe0b3a169c78900f601f4169888d0cc6223a169c78910e6397439c814700f601e4454885722723e240b980c511790b3e4498f7b11310b362d9887311910ae60238146856f1b6c0a342ab80f601fc03c87e4828f01ec03f80790556428c481814711da3dec3f7874101da229c7c48862828f0aac851890300f601fc03c892d114e218c0a38c870e6e1214723876911ea147443986a30a7e45cc46742ab80f6) (ReplayFast.packedGroup 6 0x44f453f41eb8db607aa07dc0fb0335081e19991a88403447c09d41eba146286a0e3c08312c106ce0208ba2835f06bc0de81d71b5d06be21d8dca835b49b40d3904918e506160c1893a82d348440008dbf047a36fc63b80bb04c63b2c03a414f8c32312c031860d0cea2832006c6a50d42095c006414d8b6605ec5b441478d4604ec0b4802c821b18ec058c31d0d46042c1a886a3063a00b434c810b0dae1a84093812b1c2246a415680b107c603ee2fc858b07b902c634c831d0d46042c093800d005a1a84638819b0bf1003635286a3021600b4350866d0cee00340d780b10dae04540958e1e81b7102c2fc40d78d3225e43528ab304ea1a8407581a7033a03ec351868b01b60c8419982bb03e62b543bf8cad1cba2d8c086853701ad036e18e86990d4203ac3528ab3034e1a8c59d80fb005a2d3c24284b516d62d8c0cd80db02e62dc489e85611bd21dc20a1c949127625040cc897882832a644e38a2303322cea09ccb4f153e27440cc8a2881b71a640728ca11312092406bc69901ae05cc0cd824f02f6051a06bceb10ee2391c8f1846d050903264e3893b138202b606f88b11f7e2a1465e87d6805b01a434c80c90d8e19b401682950006015c056810b0d4a1a8433c8c511dee35b40908127025611f46fc86d70a42148c06d80d7031a352c29a912d10160dfc4e782451a9606f410340d78bf216ba064c66d005a0a54001869902161a842d485f900d2049c095847d0b5d02b6001802d00ae02b4350869901d6050427a866d052a1a94085867501ca035c77886b510063e4436f80df155238343ae8275090212843b184c50192186414183711db204e206bc1211f4d02b6350869901d6050427a86a50cda03b44ce8a4d000a14dc34d85a924360dc453980d70159050634c86a116ca16a429b8ef10ba21ad209cc0e50d8e14dc77886b5033a44f43bb87511022076c229825b007a35b40f5818480af00b400180e500ad027e096921704fd015e35280090d3219b407686db1726328c73b871504ea16a417381390a6e01c44b480571f2100b600186a50d4219b4072802d0012027c0d38ca305ce01c40b981391c9a03b434c81670d4a43644208e5d22722e4a09ccaff0a62005a04fc6db0059021e04386d6805b000c34c802d1a95021e30a869f0a421b32016c6a10d3203ac35280ed005a059c5598b3b147e09d40bb914b0eee201c8028b6b108a1ad4334402d8d321a9408440238a9a249a001c63b0d4a03b434c810b0d421a2c33c80e5022a0484093835102563e9c36b854d016608e409c830d005a1b1c29c8ce70446148432c85c7077a0f242f9809f040a0504001800900e212b40b986dd029a04b2001cc410d321a9435080e501da03ac0ab8087004644b40018183033a053c0a18c451a7e20b20a7c0791882333466a8cc9185232940a980bb04ce11646674003800606cc0ce82091a16345c6878d131a2234540a784590e4d008e0d680230367278c77889b70eae27020d6c1830a6a06cc00280df1601060e2d6899c813f063c049807101d621340ab8183033a06b48d9809f038e33e4134409f909a021c0c785a519b6027c01e8281045232da0d6c2011a0900b633c830d0dae153435286a10cda19dc3668faf1efa14cc85f802d035904e635280ed0d32042c35086d70a9a02cc090812b1f4e0d44093866d01ca148c8158f211f5e3df40c7809300e203ac42681390486060c011808f033a08062d28d53196a027c4014139827200a40d6c1ad04020962085c353007e0c1407286a10d4a008400086990d4a1a840858b93042f319c0a8410b8d321a943508217034a26840854217833a03ac0e1c6db19b1042e36f8150818b00fc07286a10d4a008400086990cda03b4062810b0d9a4a4c29c81fb02d62d940e141fb8126063c03880eb109a067418d8cb883871a6435080e501da17e415981170226378c11581c28217031401f86a10d4a00841a9869901ca03b4363862b060a2d9415981170226042c6f1857d223e070e0e18ef0830b1b5c2a680b282af03ac55689ad149a2a140bd829900f9031601f80e50d421a94010800106a61a6407680c501d6054455689ad149a2a642e6817b03f64a4c3158d6b044e063a062c6a50d42002436e80b996a2274c0ce8aa0811319dc2c580b8807f00fc29f86d6807f039435086a5004200041a9869901da00fc0448185018a1dac0a88157135a267410b826b13823bd449d426b8d3203140ab80e501da267435289ad06a61a84010803f131a02240c280010ed6054410b91b513c61214747831b12764194099812f212e26ca10bc0ed0d32267435289ad04ea12143b8877b1c8e44fc1a58df70ac2278c1f3869f13d1055e35086a50d3203940108001018a05441a9803f01da02240c2819d149a28040bb81fb02ae063c6b48551055a169a0fdca4d030f2a3c047886f0535055e34c80c501da1a941a986a1004200fc50080e5011200043b584851d1e2a244a4808320ca04bc09990971509031636e80e506a61a843528021007e03b433a86990112061406285d3000206740048aa102ae1b6c43f8aa682af1a94076812d0d4200542ec82972429031635280ed0dba269409683530d421a94010803f01ca03b434c808900121b744e4848513a60614062801506724adc80840c58cea03b474780c502e6399c855856113ae)) (q (ReplayFast.packedGroup 6 0x7062e38381012906be36e817f82fe04b207bc0770a96032c02b80ed2252002436e812d154202ac00a8963164e0b8447940df80ae0346894828681730cd4143407786d2002402b80b9019603b436e8ca3025a2a8403b86130dae0b8414f86d1064205cc33a885b01a102e61b480090196015c076809501be1b74651812d15422d4c05582c520be0b8400a8b510ac2258c77a88f3052e1dc459384f50d4602e407b40df81da015c06f836082ff2a8411c80aa81bf1b5c368867702fe312a065c5eb0195015e06f80cb00ae04f601980998be600f202bd129027a08940b9805709ea03b40d5813d044a015c27a85c715e2163404c413d908a037c34280ed0a7243141c482cb15e2198403440df8a1a015e118805681970c540d74069802e03b409e90d9108201a44b4409f81da005c0d5405780ae17cc09e896900ae17cc07688450196171c86c884100d31f3c35687151f2239cc73b4057908a1ab402b8017045a210a02bc05700d2026604a822d09d205cc57883712252211407680df14ea1a9c356821d05de3e4202bc06900ae159c04f860b0ace026488c80ed1d8d027e02b8685063a021c3dc8c4a80af027c0198fb10d0a0a540e080690d5a03b402b8797068a09cc6f14057863a015c36a854d18a235b20e0c31d0382080c918802c83830c740d7c33300ae3e0a04fc0690d0a027c19990611266425a04fc09f0656089204fd129013e378c01e8f10813f05cc076912905ba00f404f406981da188430d8615044a025400b8173225206bc16e90d910823974034822a823702540768d07023501a607686230c4208942c4858d0c361b2434283330a5201a402b928b08fa0f920d7c615012a005c31082250b1244a430d8f111bc506ae2b7817581da027e04f90d882cb1a4c37b4137949a06744ce40e39082397475881e6812309d43b1406b801a394201ed0d10452186c01e83c70ca900f630d919b18960394114838f009603b4165809101160db42f38ed7041205d41b8820f02ca06ac07c85af007a3bc40718095044a05cc03587f70235038e07589c7135a27044f481c1133900f662580e5026e0254075803d04a616742d08db0807b02540758c4b01ca090c01e8fc5035e09143e08c2b099a038a122c26d0e8631ea01ec00101da001401e8095212e045414081af048a1f046cc8d41248e0be46b942458b3a13340468a22835f34ac2ce8d30826f06bc00b8243026e36a466980011b4e238426681151a5d090e0758151033a08f67798a98835f320c49381ae84730b843ff42298c360e0c2c7420f8c3608a42c78675041d08a630d8e56841f03b434285970b1e19ec94542098be6186c3a941ab8c3623bc2f381aa83ff0154076916c8237046c3ff81e68117178404541f79cce3dc424e41eb831232ec11241e78dba02aa0eac6211b6d074e3518315212e0ccc2f591eb0276452400e407980f246620e3c079107106ce03c87aa82bf01e4387411d83662fd2068c12d193a02aa052c0ab0dba0922033c7691c8e04cc0338f8680a705dc91d40358ad603449184021a14617e2006c11d00f6003417190a3018d003607682dd0d664504052800d023a01ec171884d13e617b4052811d05c601ec53980e506660b3413d8321001a171c075819d0d2a40140af8ea910021df415f84cf00962222006c021001a03946728c4a801b00844dc802100a615c400681d307f9008608e807b014a0b8c89482dd209229cc075926d0b9a06740c7884d006a35543648020823b03b403d9129023a428c526411d84e201ee172926700f5037e0ff92aa80f70a4403d82ab00fd01ee16f912900f6280416e86b280f744a416f8177038e2acc072833306422a1413b807b156249043c5878d100a1d84107825b03aa407c55685f3054501ee89482df052203941998a8504ee037c0e38ab3066e12fc08e817700f6340c075804b0b8e17cc0fb8175155a1214754407b8bda01ea06fd1290522002c89482df01be2a3c0e38ab302ee08141488949011e012c0fb84f71f7e0b3c3eb82cd0e8201743e941c7840a44a431d810881bf0b7c8948537125a002c28886df01ca2acc19b8333097e1c942ab816f00462302052c5f30c3603948cd8c4a813b07ac0f3809d21462d3a04ec1eb03ce037c05290a3169203b48518a6513a205ec08e86130e9a03ac04e91290bc228a445c820881bf07ac0f380a501da037c2e385f714ca2d345a489d1255208a206fc1eb03ce029406f9141169203b4532861f145205f430e8ae3169a071c582915512c1071e0768a650c3e28a45a686c7038e3e6c44880dd06e2441413a8229a2522a7a0e3c6c7169a187c51480ed0a2208e430e8a6502fa157c5718229149211e412d86d108ce0f6c1b881c712b508e60768a650cee1a9425b84b9153e0dc406e8275220908a62a88c7a81bf466c4938656814b00cc02580f9047203b41148279014a156c7218a6501d625845928ac3160a454434980df0d721f3476f40a58c3617cc0768685014a337a11cc0ed0cea1a9434c8cdf10fe29945a28961153e2c940b98b0504ea172a114c61b0d0a418463a853d1f06089e33a887e83cf089c11485f318ea08b402580170c36466c0198c4b053e01ac0b9866501da44a48dd80e50fee079c04fc6dd1082397404f422b8dba027a114c6dd008e2cf2113c6dd1685088e2e391628413) (ReplayFast.packedGroup 6 0x6b2008c205003600ac0178035045a2d9400e8333066a0d2412b803d003203ac07681570002067409b81a713c61f6c488817300223d640b4401d807a0d4c00e8516807f063c042403d803203b418e8343031e21340728d6a806b00bc015801b003203b42fc912902da012c01e816b01ca00d4000831503f6055a01ec6130692091a01ac0c50da500be015801b068e0d441a6802f0bf21b4c025816f0dae000c708402f869a0d1c3698f530dae00b4093812b1c223b3a015c01b1c9e427c19b8349068e1d0c824816f0041006e2b38615005e00ac727909f066e006a017c69f0c2a16a43f6857503461b4436b8677189610041f8853d071618d2015c01901d644a4627869f11a2012c34280ed011600ac3dc8c4b01ca1b5c04381a3062a0d340fa8001198e054409b821704360322015c69f11a21854342860703461b5c74d8905114a3c1429e4019a252006401e803301da01242b7803f003200f40b98225072a103c0238623063a00d4017802b22521a142bb8195036a0cac1c4867b12160f641e28d2d029603043958ef90da60d140008dd71ba6017c1ab804500f1012600c803d006603b402484e9009e39da024c02b003200f43118057009a013c57880950b0e03440248c68809f00d401f9129003200f401980ed0ade038c86c404d803200f40198220806b00ac01f9129003200f401986ad09ea00d42b380470302012c421868501da08341c58681019a12ea023c04f003100d60258016805f00ac8948019007a00cc0288035005e06040c480d5029e011c27a8017066e314445080c30719011e00c803d014644a40198051006a00bc06a814f007e05cc034402f803200f401980ed009a006401e8035005608940238c511cb2030c01983dd09ea0764274802e808f018c00c403580a200fc00c803d0b520c743118047044a3be411b8437006901a604a817480930fc474680a8808f006401e85a900ae011c578858701a2012429e4047807e00f400c8173225200cc02380ed0355011e0288347003200f40c0802b007e44a434280ed09ea01a42b3804b008e1aa434080d3019e0a3a023c0190ace00ac01e85a900ae011c29e406989ea00f400c818903020cdc0159129002e02cc061854f0719018e1c4822480a300ac369402f81da0142015c0ed0142006401e80330cea00ac03180768057006401e80330cea1a8403486a3007e188c02b86071d0a182401580a705da1b5a015c057003200f4019803f0cea1a8403486071d0a188c044858b0c1206040f586770b5200ac017832707e214f428884bb02421a8c01e831d1896042a015c019007a00cc33a86a100d202242c581810cee00ac31a8019007a00cc33a86a100d202242c586a3007e015c3038e850c46182417485a90a7a0fd4211809f07ba048c08b924e813f1a8c01e831d013e1bb4085409f823204949274089803200f4311803f006619d4350806900ae181c74286090b5248f4214853d0962036201fc019007a16a418e8033040a015c1998765012a479400b8f830cf219d43508207007e1fdc39e8027055a07b418f8069043e049c095808919ee0a244168c8280d31ab411280db253500f6057803d18d1014635686be807b190c00c80df00a200f4074809500d203b4165403d80a2006406f80af0d0a00f408281ff095e010a01ec1730172014404a8019015e1a1402b9129013e032c2c2803c80a344a40578f830032013c00c805102c62342028c0df0032159c07b811b0a7636cc1c8891d00aa01446d583d303a9046e00c8567015e1a1402b804b019503de00c8567015e1a140768f730d01037e00c809900ae03dc05c8019044a229407688d1012a05cc894809f013a046c06f84830dba005208dc101104606a207bc0570172006411288a501da23440b980af0d0a03e489480f70ade046a07bc0ed1ee213d400b848d1c2a07fc34e84ba819703b47b880ca81bf08940b986ad1cee12845c9864d0385032e32981f7243902e67c180af803202bc02b804f019602e2068c5c711f9032e00c80af0cf203b4199873d009e3dc40a340b9914a2342057c6a10d461a2c00c805701da02e411386dd025a032c05780d101da04d2068c015002e025435b8297107e062c4b28e7112cd032e00c80b9044e1b7400a80570c0e186c3518017012a1a2c33c80df0fee0b7466886b706e2488a05cc6a501da15bc03bc0ed00ae1a8c35086a5002e025434586b7107e1ab436e86db1cee12845c981c30e2a3bfc5a140478096065c289401d8d460d440854019a25203b403b8361003a01dc02b8009008e0274076861700322aac025827d050e1994303817107de0f9c6348c4b0cee1b5c29f8fbb095a1adc42087e7157d01de02b8009027d006617d8018808f03448948047003a03b40048aab01720a7c23d804b00ee214c68e40b9808e03b400e8009155605cc0258077812a005c0d74047808e44ec03b4047817240f200ec0cb06660c5402b8047212e007409d80290c0e07f206fc333062a00fc7c14047808e178465140cb91ae015c07680cb053e3e0c33c82010e79032e02b80cb08ea081a065c0cb10a61ab42fc40cba5623e0c352828680ef40f4076827d0d420a340f7405781be01dc07b80230a96015c27a80170d3608b41e4816e80af037c03b80f7004607042a580572252002454982c5019603b436e888702fd))) (q (q (ReplayFast.packedGroup 6 0x67c777807280b719140d381c9177601c45dc4051807601a402386850d1216d45c48c1b184a016c32281a7001a07245fc8bc100f2064c4ef805f18122e645ff806d175d00ce01d80690b32011c14986850cde1b1434186c30ce201445c48b85171619140d3800d16fe01dc03c83cd16f208dc1178b8700664aec8d98b6b0c120b1c811801680ef2e145c18b8100e3067c3d787f90c6d014601d80470d0a1a2402d8051181a304c32281a7001a07245f78bbb00f2064c4ef805f18022e545fd8bab00db105c0a981b280a3081401d8599008e1a14344805107ba018c0368c0b0072067c3d487b10e0e1c0c7a580731736064c5e1406d88960a4c0238bf10076166432281a7001a04ac7ae8bec80c70a4c5f88c1d0f0a3012028c2930d8a1b0c03c8050807701a402382930d8a1b0c5f48be516fa16d405e8be100ee00ec028c063045d00ee14980470b3201a45be8be90b6a2f845f58be5010a2e4405e8077176a371c342866f0d061b0c344884d04fa01c4207805107562f7c95d8be30c123b6c71a87a917b23a9401d405185262df401b804717ca2f8405e859900a20f345ef8357033e1ea43d8879f0e060ddc0bc806c80a3011c1498b7d17c21a2434283dd25762f8c1ad80510db6135a042c29317d22f9405e8077176a1a1436286830d861a240408237005d01de14986850d061a2403c92eb0326063c5ef803117220814130406985261a1436286c30d1201a4042829300ee2df43418bb503a20692042c29300ee011c3238be480ef011c03b863f0c92307203cc05925d501de03c81d700ed01e60238b850c920a4c34286c50d861a240d381cb00d22de203bc6830349011e02384611f1901ce0e4910080a300dc2cc829300e61be43d3839f08b22faa022c051170201145bc406982c2063c6768063a25246ca030c293038a06fc5be405f85261a1436286c30d12058416391b300bb33b40c740578d0a1a2488f8687099a010404d8b7480a300e401b8bb8809f00340e781da809b2ff41618bf48093044c1e283d9023e2ea45f78bf5099a0472002c6850d061a1c34480051de24a1c0bd84ad1665011e3368c68807f0ad426a4035806a2eda01ec4c10ce209942868119021e047201ac4c10ce20994286811100c100ce341868902ce05ec0d3402f80322132016c321248100a605b8340804f185c1f7400980320022010c55d0ac22da2004c00901da1a640108a5d0052059c013802d006629ca016c0ed0d32267435080eb0d4629842ae85cd0a86095452a40278d461a640768a610902267435080eb004e295404c850714e5009e076869913e61a84075899d0cea009c4029005091629ca013c0ed0d3227cc3528a4d025a1a84075868b0cee1e2c3f480270b6615840168a51191a14241f3812f1ede0a2c4a2402d8d461a640768a610cf20174313873c804f1874351869901da298433a8026805303b401081f8804f092c304898714c9008634c86a101d600243528021005200b40178aa913b606645198035004e02aa01ac6990d462cbc07686a500161a8407589db1552066431d8675006a041c6cd403594662aa413a837101e605cc3948d9a805f1b7c014402d805218ec34c8f908053008434c8029027a2c6a014c6990d4203ac00486a50d461a2c0148b6315662cec13a8481005e00b45b8856110661f5465684a8805b1a643518b3b0d4a2acc0d386a101d619e4199873d062a1d94016812f027228fc7608e03229500be34c86a501da01fc3518b3b16c602b44bc402b8c5a350a014c13d0041009e199810c80431a64004802116262d5c12786990052278c00686a3166612043528aad04ea1a84075868b005607c45b485610cd61dec77a802680571a643528aad04ea1a8c59980ed109a1ca44b840298d321a944f1800d0d462ccc5ab80ad12e1009e34c897080431a6435080eb00121a8c34580ed0aba0084013827500520b74006807f03c61acc4e0884d090240c41b98ea904460ae2014c0290d32270435189c713b603b40c2889a80531a6435081e901d5009e34c86a50d4603b44d68aa9153200340bd818680431a6435080eb0aba002435286a301da009c01089ad151e2a6445d848110121f5404784a8804f03b434c86a504dd008634c86a101d6024434c8c7280131a9435086a30d3203b400280090d6a006407582a100420a0c778800d0121008634c86a301da001435280190d4203ac004802105421ad47788141033228cc27b8a1c80431a6435180ed000a1a9400c82a104ea1a8434586750c460c74010840b01e63bc41c7800d04862fcc0cd81df005a0c8419982bb0502400c78940218d461a64778800d02e61a9400c82a10d4203ac00480ed000a1a2c89e87710efa01ac19080b080131a8c3528021002e002404584ac80431a6435180ed000a1a9435080eb004208f477881e9027a0a0a010c699004204f45ab4021802a1a643518b2f09021a9455486a101d603b400284b513b500767c18333003a156418a802c803b0ccc18a90a300223e0c33c86a30fee1cf4303813b016600a4156802703fa214c085812b024e0f8c35080fb0041004600886a10da60ccc07f401b82ce2b54757897880230064076801b005603ac0178035045a2d9400e833504ae0d24008818f109a00fc6aa8d5d057204dc4c689e30286024c2e04011805e00d400c8011001a) (ReplayFast.packedGroup 6 0xe45678dfd04ee25c44f1800d22de00ec3b880eb0ed200b481e403b8d2615845398277146e246c4f1884922de203c04680530eee1dc412e825f0c5a04c40998761103e1ae40af82130c0a121c3da808307d500e60108039003900860108037866600748b3803380121b4a010c02110260042010d129155a03b45398acf00662da40258b331aea03ac2b08021162600240b280370ee205cc01e913c80432ccc29b809d16ae150401040378db2077c13b803708fe47443c5903b05f900865ab851501da29cc0208333007600e481e81d322520b440758b33155a00848e7404181da29cc567827712e204cc02180eb00420104022c04b1665010624280411c71010e0768a7304ee40f4350832118d227343218b3280831a4c71f403d801a278a01dc007062a37ac00e40398072459c003403981da29cc5b59129155a28dc7c186a101d606644f14005800a486a01bc005029500d60028f02806700147be4029800a431200bc0170a1e417433f86e50b360e1c7928e0b024a398c12683dd1c22427a00bc02922c2027407e80dd002e189430b861d003231b46cd8249018e128409992910f1e1cfc7304017803200a407e80f101ba458404e8f25002e04b44a28a5114c20a2c23687ef0e8205240408e6b018d005e00b9161070e03f4077821908320f9c01480f10a76144425b847f01ba027442780330a321fa43ba829b088e0b32019c3870a76144425b86772325005e1c380fd01de0864078853b0a2212dc33d80171f2a3b1c4684031800a1b32014c3870a76144410884b6802f0e4c021400f8a720272003c0091f05001600381270052005c27a800705261a1433686830d861a24338800507ae0efc32b914709de2d946088baf17f213340f14005802e001c14986850d061b0c3448659000a44a4006827d02ba069c005811f001e0a92002c01709ea0012014c113000d005e14986c3002e195c38b8006802f00a400b800705260f641eb8c2117ce306432281b9001a04645fa4017800e0a4c361871b002e30841498be7047e2eb400386850cde19b436286830d861a2401483c507a20f5c6078c071832191405f81670bf206e42cc85c5001a071c4178153177e01340bb817b045e28d2014c0170d06307c3428b6518420a4c5f38c1f0c7e19bc33685bd105e2efc0e581b8802f04a40034005802e2fe41498bdb0d061a1c5fa80291de200140df829d176d00a60038bf905261a1433686830d8619c4260803d023a2d940878e070cb9005e02480078cda1b4c00382930cda1b0c2fe400f89ee0102003c029008e0a4c0198599001e00c400b8b7d17b22f1c5f88006802f00c400780330b3200a402382930d0a1b143618689006e063c6768159006a2fc400b8bd105b64b5a00bc29317e21a0c0d286490d121b0c14986c50d0a063c6768159003e08cc88f859900ea1be474392d7002d00d63418031034a011c01d4031801e00cc0148047001a00d40188039170a2dec5bf8061171201140288b83075e0f045c58b870c8a016a028c371073604ac1ee404597122e0496183cd17062e1c02b811516ed00e634486c305261b14342818f19da056400f8233223e2fc40eb81bd17a2005e5e2823b17aa08142cc86850d061a1c01c8bcb257a1be438187550f4e1f2c0f2819f0bf62f341d783c117ae2f4c32288cb104e005c58d8b6b05522cea01cc6870d120edc95d8bcd179e3b6c07a87b100722e7a018c689001e1b0c14986c50d0a00a401a818f19da056400f8233223e00340198599008e1a1c5f28b7d17b22f1c5ed8bf100c22fa40188bdf13da4aec5f18edb01ea1ec45d080398e063f3a018c03904821a14344818f040a16641498beb089e01bc37c87551d0e064475f906d064a0d1c5ee400f808e0a4c3428689008a063c0b18ec9040a3d8c02c800f17ca2df45c8805117bd003e007804502c63d8c02c86850d12063c1028ec90052011c01881bd17a22e3c5e58051882e20b2018c0470d12011476481631ec60164342818f040a2e145b98b811e96105c38587cb11962e2a007c689008a3b2402381631ec6016402a80310d0a063c1028683034a014401d86830d0e1a240078b97174a02d400c8182801f1914605800f0df61c1c7a58b9a80a30a4c5f28b7d17222f7c43a800e808b0a4c01b8bb500522f1c0ad8b7d008e2fc401a80330b323d1437c8e8725b6068201bc683005200d40d28047006e00ee5c28645171500de3418029006a0694023803717a219145eb403780661a0c0148035034a00ec01b8599171a4b6201dc047177a19145e14035806a00ec5bc81bd176500ee0e48064806b0a4c5be8bb5036e2f1a019c029008e0a4c34286830bf22d945c48be918362f540de864b034900a614986850d8a1a0c3618689005217e45b2900100662f04117802e80670a4c34286c50d861a240b0805c805300ec02386850d061a240288033031e00a45c28b79171619140b381a7039a05dc51a402980a200cc01d8047008a1a0c3428689031e1664337866d0b760f3401480350c8a2f0c61081c9006e213402f8c1309f2234a02fc6870d12455c4c74035834e00340e48bbf006a016e34186870d6900a660e8c0d177a08fc0e4803700e61be438087a70eda49cc0148c1525762e5a022c6850d120144019818f00761664023804500c63032022c0450b32016c6098c0b1786)) (q (ReplayFast.packedGroup 6 0x2404b8003004201a40b382770f9a1f5c3b487d900361dec920800f24be0c8400891290daa023435a80550a7e120401f400d800a3e04031805b00ee0bac004809700060084310806902ce00343e6801b00290036175809700c63e047df804b0119000e03481670122111c3b887790ed21cfc3ea80031f7e398401e800d0119006e3b484830266019c00d401d809a1a7a00ac567009a183c007838908160cb4221401380460082008c03b0022011a006c03b0059001600686df000900462ea86d4800b004400080051f0200340768167003a023c03f88b0802300440008015034e004c00e80ed000200540b38277010600147c0803d004e00842d48d590119007e01d86d0802b1b7c00640138002004c04d801d04ee003400086df0086004401e81a700661dc43b489012481004e006800100b1001600680010096016400e8001004a09dc0028013031a01140218c970055004e0128005001a007407682f700021b7c022846d22521fa402a8775034e01fc1ff8eb51d62008406e81731e0a004a002c01d05ee012400a831d000a00e4024851100a612dc1be8f4d009d005601c8049003a009413b800d000203b436f8511096e0dc41c5807f003d00360008063006e00342d4801d01da04b413b8011007a020402880950c521584036801500e2022c03583e90906437402f853f06d20182035c0ed025a00f401d801906d201ac03040718b5218a42b0806d002a03b409681650ee2002c92f807880db012c024808b088a01e2028c081006e00342d48623003a03b40968277063a004401e856500160144025804917ee022c03c83e9090a04cc644851f03be1fa45f98775195501460768037001a002c311812d002a44a403080510116120481f8371098a01e2028c973001b0074076812d002200f4010806f0bae003201bc011007a0074076812d00ca00dc037401d803a0142020c6df00de44a4020406b805e01ba028c001014900a60078028809f013c8cf80508047008c01e401f82ce00840488011003d011600080a680870004049401fa3aa00f200dd2910079004e009816700fe006c19080450da5006e18e80e70026188c03581df003605cc5f9801f00861aa47e9401b803601242d4406b80ee039c01e801302ce016c13b8083009616a40468c890091017e2b08ca920a501760268f5e80b31b7c0464057859200f2029c039009212e2023c04700760146297809c809f14cc04e404d87f60272024c5370139011e24a809c808b00040514043803e1dba020c63b013d003600681b0801744a40054037801a2092019c00d244d00be006875c804f01ec11a402581360006894803722820002011c17d1bbe3ac2001c2770205000601180250c3a000423d82c08003000c0128001004e005c0044027804a1b4c23d816f04a2009c6344001804a03b40118095005e02a4022800d0002005c0048032805f00f40128017001200bc0298043008201f436886d30a7e0c843988c6909c20272017c00901da008c04a800d005e01740328057033a1a5404c804722f207ca023c06d001203b404c807511360554026803b8a960272019c61d0da60d142fe402f801a009430e8177005e0164181825b0da2136c634402f8046025434a914b0ee21df481d806a804b008c04a80ed004a021402880a100be0224001808722961ddc3b888070efa40142db8021064203e40194025827a03b40128003005d00960108023012a15740128777100e207c7e085810b8e17341b8837300a60104288869b000608b404e8047202a00ea012c021004a00ae008803c804b008c04a80250056173402987db1d6203944868321008e49040f0833a8057008c04a855d0afe20043b4802b00a61f6c75880e500060c849208046805700349548eb100b1009601180950aba03b4054804500e201cc00685cd0d2a09ec0ee857f009e3aa405d880100061df43b4880d0092009415e854909c61424267802a8047008c08080e0804717b481e905f066a008c62581bb22863392055d03b1d65000e4298479063a312c02591a900061b4a00cc0192569008600c80208153006409b401b8032006a053c0191b35028e00c80d68143006415c407f803201fa04fc0190211026e00c80c68017006400540998032169204bc0190429025600c80ea812700646364091803247c2047c0191959023600c8b3a81170064597408980322a22043c019141d021600c8a548107006457b408180322bb203ec019127501e600c896a80ef00644bc407580322502039c01914a101c600c8a4c80df00644ed406d80322872034c019147d019600c8a3280c700645b1406180322aa202fc0191569017600c8a0880b7006456a405980322a1202bc0191401015600c8ab280a700644d94051803226da026c0191445012600c89f2808f00644c6404580322672021c0191359010600c89c0807b128409e803b803203b44f4814d012e00842d9897700762b4c75887770ee2201c3b4807d01d644a4350903d15620c8417f8133013a0a9c634403b803203b42d98333207a03ac0f49129156100e6247809c805b0e9404e402196ae093c0169129155a008451b80ed14e6278c424818f008a09d4006916f0ee21df430984c10d2e211c075816d033a01ac41d8d5706421b4c33a860905d2353c26785a3227d00b60108a3701da29cc5b4804b1666) (q (ReplayFast.packedGroup 3 0x601280010c76000c0528001000e44a436f88d7003201843b2806f012a00bc01e400780820002001c003000e0a440054007801a001c00182f70522000431d80050012029c00c820b00ca05543bb8771001e201c40f876900221b2400980211e0e007402b80948027001413b84d30206025402e803c8023001401880350c42004a006cf850001001e000863b1f22000431d8005001200a40aa80a680071b7c000c001000e01dc02d80051f020bac0048167000600a409981450155000e02d82eb02ce025c004807700c63e04034800d007a000c7df808d003e04cc0a292908007003401e8f81000a018c02d807705d6) (ReplayFast.packedGroup 0 0x428c00080170009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30578 : (runProg 6 (evenMask 217) (s30578,get4 s30578 0) p30578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h80 h84 h96 h100 h119 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1074 u69 69),Z5220,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1911,Z6602,Z1911,Z1911⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z247,(R Z4227 u112 112),Z247,Z247⟩,⟨(R u121 Z1270 121),(R Z5424 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z6874,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z519,Z4642,Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),Z5759,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7083,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3357⟩,⟨⟨Z897,(R Z5064 u84 84),Z897,Z897⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),Z7584,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z5279,Z1109,Z1109⟩,⟨Z1951,(R Z6698 u119 119),Z1951,Z1951⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z309 7),Z4299,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1322,(R Z5488 u112 112),Z1322,Z1322⟩,⟨Z2138,Z6899,Z2138,Z2138⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4702,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1553,Z5791,Z1553,Z1553⟩,⟨Z2323,Z7204,Z2323,Z2323⟩,Z3420⟩,⟨⟨Z940,(R Z5092 u84 84),Z940,Z940⟩,⟨(R Z1789 u36 36),Z6126,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2623,Z7612,Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),Z5317,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1974,Z6757,Z1974,Z1974⟩,(R u64 Z2886 64)⟩,⟨⟨Z387,(R Z4394 u112 112),Z387,Z387⟩,⟨Z1369,Z5557,Z1369,Z1369⟩,⟨Z2189,Z6955,Z2189,Z2189⟩,(R Z3123 u128 128)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4935 u78 78),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u96 Z1634 96),(R Z5819 u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2402,Z7325,Z2402,Z2402⟩,Z3458⟩,⟨⟨Z978,(R Z5155 u84 84),Z978,Z978⟩,⟨(R u100 Z1852 100),Z6394,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2663,(R Z7696 u119 119),Z2663,Z2663⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4114 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1195,Z5388,Z1195,Z1195⟩,⟨(R u71 Z2012 71),Z6816,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z461 u12 12),(R Z4563 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1398,Z5723,Z1398,Z1398⟩,⟨Z2230,Z6990,Z2230,Z2230⟩,Z3317⟩,⟨⟨(R u65 Z840 65),(R Z5034 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5848 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z7517,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3531⟩,⟨⟨Z1032,(R Z5180 u84 84),Z1032,Z1032⟩,⟨(R u100 Z1868 100),Z6506,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2690 u36 36),Z7760,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5233,Z1079,Z1079⟩,⟨(R Z1921 u69 69),Z6622,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R Z2766 u119 119) u125 125)⟩,⟨⟨Z270,Z4246,Z270,Z270⟩,⟨(R u121 Z1277 121),Z5462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),Z6887,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z535,(R Z4654 u112 112),Z535,Z535⟩,⟨Z1490,(R Z5769 u112 112),Z1490,Z1490⟩,⟨(R u76 Z2272 76),(R Z7094 u119 119),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3375⟩,⟨⟨Z909,(R Z5069 u84 84),Z909,Z909⟩,⟨(R u100 Z1750 100),Z6022,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2599,Z7589,Z2599,Z2599⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3822,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5290,Z1119,Z1119⟩,⟨Z1955,Z6718,Z1955,Z1955⟩,Z2826⟩,⟨⟨(R u7 Z316 7),Z4315,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1337,(R Z5492 u112 112),Z1337,Z1337⟩,⟨(R (R Z2159 u46 46) u58 58),Z6919,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4715,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5797 u112 112),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2334,Z7217,Z2334,Z2334⟩,Z3427⟩,⟨⟨(R Z964 u84 84),(R Z5097 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1794 100),Z6194,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2635,Z7621,Z2635,Z2635⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z5322,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z6795,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2897⟩,⟨⟨(R u65 Z415 65),Z4407,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z5568 u112 112),Z1376,Z1376⟩,⟨Z2196,Z6960,Z2196,Z2196⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4964 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5826,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2427 u63 63),Z7360,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3503⟩,⟨⟨Z982,(R (R Z5165 u84 84) u112 112),Z982,Z982⟩,⟨(R u100 Z1856 100),Z6410,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2667,Z7723,Z2667,Z2667⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1207 u32 32),(R Z5398 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2024 u119 119),Z6829,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z470 76),Z4579,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1421 96),(R Z5734 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2236,Z6998,Z2236,Z2236⟩,Z3322⟩,⟨⟨(R u65 Z849 65),(R (R Z5039 u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5858,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7528,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3546⟩,⟨⟨Z1051,(R Z5188 u84 84),Z1051,Z1051⟩,⟨Z1879,Z6526,Z1879,Z1879⟩,⟨Z2694,Z7821,Z2694,Z2694⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5268,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z6646,Z1925,Z1925⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4271,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1288,(R Z5474 u112 112),Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z6891,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z575 76),(R Z4663 u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1498 u125 125),Z5774,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7099,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3385⟩,⟨⟨(R Z913 u84 84),(R Z5079 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,Z6058,Z1755,Z1755⟩,⟨Z2608,Z7593,Z2608,Z2608⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1125,(R Z5295 u112 112),Z1125,Z1125⟩,⟨Z1960,Z6729,Z1960,Z1960⟩,(R Z2847 u63 63)⟩,⟨⟨(R u71 Z332 71),(R Z4342 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1344,Z5504,Z1344,Z1344⟩,⟨Z2173,Z6930,Z2173,Z2173⟩,(R u64 Z3089 64)⟩,⟨⟨Z602,(R (R Z4911 u78 78) u84 84),Z602,Z602⟩,⟨(R u96 Z1581 96),Z5802,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2345 u125 125),(R Z7226 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩,⟨⟨Z969,(R Z5109 u84 84),Z969,Z969⟩,⟨Z1817,Z6262,Z1817,Z1817⟩,⟨Z2647,(R Z7629 u119 119),Z2647,Z2647⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z5338,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z6804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2920⟩,⟨⟨(R u65 Z424 65),(R Z4526 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z5579,Z1385,Z1385⟩,⟨Z2207,Z6965,Z2207,Z2207⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z720 7),(R Z5013 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5838 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7496,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3512⟩,⟨⟨Z986,(R Z5170 u84 84),Z986,Z986⟩,⟨(R u100 Z1860 100),Z6430,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2673,Z7743,Z2673,Z2673⟩,Z3710⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4163 u84 84) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5405,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2053 u36 36),Z6837,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z482 76),Z4607,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5744,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2240,Z7024,Z2240,Z2240⟩,Z3328⟩,⟨⟨(R u65 Z856 65),(R Z5045 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5869,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7568,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3563⟩,⟨⟨Z1058,Z5205,Z1058,Z1058⟩,⟨Z1898,Z6546,Z1898,Z1898⟩,⟨Z2703,(R Z7842 u119 119),Z2703,Z2703⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5272,Z1104,Z1104⟩,⟨(R (R Z1945 u46 46) u54 54),Z6674,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z303 7),Z4283,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5479,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u76 Z580 76),Z4683,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1535 126),Z5784,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7107,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3412⟩,⟨⟨Z917,(R Z5084 u84 84),Z917,Z917⟩,⟨Z1763,Z6094,Z1763,Z1763⟩,⟨Z2613,Z7598,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z1969,Z6737,Z1969,Z1969⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z338 7),Z4362,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5544 u112 112),Z1358,Z1358⟩,⟨Z2185,Z6949,Z2185,Z2185⟩,(R Z3118 u128 128)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R (R Z4918 u78 78) u84 84),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1590,Z5812,Z1590,Z1590⟩,⟨(R u126 Z2382 126),Z7307,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3452⟩,⟨⟨Z974,(R Z5148 u84 84),Z974,Z974⟩,⟨(R u100 Z1848 100),Z6370,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2659,Z7644,Z2659,Z2659⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u119 119),(R Z5375 u112 112),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u7 Z1996 7),Z6810,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2928 u119 119) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4546,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z5710 u112 112),Z1391,Z1391⟩,⟨Z2220,Z6976,Z2220,Z2220⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨Z811,(R Z5021 u78 78),Z811,Z811⟩,⟨(R u1 Z1666 1),(R Z5843 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2476 u16 16) u46 46),Z7507,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,Z3521⟩,⟨⟨Z990,(R (R Z5175 u84 84) u112 112),Z990,Z990⟩,⟨(R u100 Z1864 100),Z6450,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2681,Z7751,Z2681,Z2681⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1244 57),Z5412,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2062 100),(R Z6847 u119 119),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z514 u12 12),Z4627,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5754 u112 112),Z1461,Z1461⟩,⟨Z2245,Z7039,Z2245,Z2245⟩,Z3351⟩,⟨⟨Z877,(R Z5054 u78 78),Z877,Z877⟩,⟨(R Z1736 u36 36),Z5974,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2570,Z7578,Z2570,Z2570⟩,Z3569⟩,⟨⟨Z1067,Z5213,Z1067,Z1067⟩,⟨Z1903,Z6562,Z1903,Z1903⟩,(R Z2714 u84 84),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1075 u69 69),Z5225,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1914,Z6606,Z1914,Z1914⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z267,Z4231,Z267,Z267⟩,⟨(R u121 Z1271 121),Z5428,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z6879,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z522 76),Z4643,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5762,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7084,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3359⟩,⟨⟨Z899,(R Z5065 u84 84),Z899,Z899⟩,⟨Z1744,Z6002,Z1744,Z1744⟩,⟨(R (R Z2586 u54 54) u58 58),Z7586,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,Z5283,Z1113,Z1113⟩,⟨Z1952,Z6702,Z1952,Z1952⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z310 7),Z4303,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1328,(R Z5489 u112 112),Z1328,Z1328⟩,⟨Z2145,(R Z6900 u119 119),Z2145,Z2145⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4703,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1564,Z5793,Z1564,Z1564⟩,⟨Z2325,Z7210,Z2325,Z2325⟩,Z3422⟩,⟨⟨Z942,(R Z5093 u84 84),Z942,Z942⟩,⟨(R Z1790 u36 36),Z6130,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2625,Z7613,Z2625,Z2625⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5318,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,(R u64 Z2887 64)⟩,⟨⟨(R u1 Z389 1),(R Z4395 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5564,Z1372,Z1372⟩,⟨Z2191,Z6957,Z2191,Z2191⟩,(R u126 Z3204 126)⟩,⟨⟨Z657,(R (R Z4945 u78 78) u112 112),Z657,Z657⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5820 u112 112),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2408,Z7326,Z2408,Z2408⟩,Z3498⟩,⟨⟨Z979,(R (R Z5158 u84 84) u112 112),Z979,Z979⟩,⟨(R u100 Z1853 100),(R Z6398 u119 119),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2664 u119 119),Z7708,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4115 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u32 32),(R Z5390 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2016 71),(R Z6817 u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z462 u12 12),Z4567,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1403,Z5730,Z1403,Z1403⟩,⟨Z2232,Z6993,Z2232,Z2232⟩,Z3318⟩,⟨⟨(R u65 Z843 65),(R (R Z5036 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5850 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),Z7518,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3533⟩,⟨⟨Z1044,(R Z5181 u84 84),Z1044,Z1044⟩,⟨(R u100 Z1869 100),Z6510,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2691 u36 36),Z7764,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1082,Z5260,Z1082,Z1082⟩,⟨(R Z1922 u69 69),(R Z6626 u119 119),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2767 u119 119) u125 125)⟩,⟨⟨Z292,Z4247,Z292,Z292⟩,⟨(R u121 Z1279 121),Z5464,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z6888,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3018⟩,⟨⟨(R Z545 u79 79),(R Z4655 u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1495 u125 125),(R Z5770 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u100 Z2276 100),Z7096,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3380⟩,⟨⟨Z910,(R Z5070 u84 84),Z910,Z910⟩,⟨(R u100 Z1752 100),(R Z6026 u119 119),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2602,Z7590,Z2602,Z2602⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z5292 u112 112),Z1121,Z1121⟩,⟨Z1956,Z6720,Z1956,Z1956⟩,Z2828⟩,⟨⟨(R u7 Z317 7),Z4330,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1339,Z5494,Z1339,Z1339⟩,⟨(R (R Z2161 u46 46) u58 58),Z6920,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4722,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5798 u112 112),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2336,Z7220,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R Z966 u84 84),(R Z5099 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1796 100),Z6206,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2637,(R Z7622 u119 119),Z2637,Z2637⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z5324,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z6796,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u64 Z2898 64)⟩,⟨⟨(R u65 Z418 65),Z4411,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z5569 u112 112),Z1379,Z1379⟩,⟨Z2197,Z6961,Z2197,Z2197⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4977 u78 78),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1643 96),Z5830,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u127 Z2439 127),Z7490,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3505⟩,⟨⟨Z983,(R Z5166 u84 84),Z983,Z983⟩,⟨(R u100 Z1857 100),Z6418,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2668,Z7728,Z2668,Z2668⟩,Z3696⟩⟩,⟨⟨⟨Z141,(R Z4147 u84 84),Z141,Z141⟩,⟨(R u96 Z1210 96),(R Z5399 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2030,Z6832,Z2030,Z2030⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z476,Z4582,Z476,Z476⟩,⟨(R u76 Z1423 76),(R Z5735 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2237,Z6999,Z2237,Z2237⟩,Z3323⟩,⟨⟨(R u65 Z851 65),(R (R Z5040 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5860,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7529,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3547⟩,⟨⟨Z1053,(R Z5190 u84 84),Z1053,Z1053⟩,⟨Z1893,(R Z6530 u119 119),Z1893,Z1893⟩,⟨(R u100 Z2695 100),(R Z7822 u119 119),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5269,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R Z6650 u119 119),Z1928,Z1928⟩,(R u126 Z2800 126)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4275,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1302,Z5475,Z1302,Z1302⟩,⟨(R u121 Z2119 121),Z6892,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4666 u112 112),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1499 u125 125),Z5777,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7100,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3386⟩,⟨⟨(R Z914 u84 84),(R (R Z5081 u84 84) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,Z6070,Z1756,Z1756⟩,⟨Z2610,Z7594,Z2610,Z2610⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,(R Z5296 u112 112),Z1126,Z1126⟩,⟨Z1963,Z6732,Z1963,Z1963⟩,Z2848⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R Z4343 u112 112),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨Z1346,Z5506,Z1346,Z1346⟩,⟨Z2177,(R Z6931 u119 119),Z2177,Z2177⟩,(R u64 Z3090 64)⟩,⟨⟨Z609,(R (R (R Z4914 u78 78) u84 84) u112 112),Z609,Z609⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5805,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R Z2346 u125 125),Z7228,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩,⟨⟨Z971,(R Z5113 u84 84),Z971,Z971⟩,⟨(R u100 Z1845 100),Z6350,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2648,Z7630,Z2648,Z2648⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z5366 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z6806,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2923⟩,⟨⟨(R u65 Z427 65),Z4531,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5582,Z1388,Z1388⟩,⟨Z2210,Z6969,Z2210,Z2210⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z722 7),(R (R Z5014 u78 78) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5839 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2459,Z7497,Z2459,Z2459⟩,Z3515⟩,⟨⟨Z987,(R (R Z5172 u84 84) u112 112),Z987,Z987⟩,⟨(R u100 Z1861 100),Z6434,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2675,Z7744,Z2675,Z2675⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4167 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨(R Z2055 u36 36),(R Z6838 u119 119),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2953 121)⟩,⟨⟨Z486,Z4614,Z486,Z486⟩,⟨(R u96 Z1433 96),Z5745,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2241,Z7025,Z2241,Z2241⟩,Z3337⟩,⟨⟨Z864,(R Z5048 u78 78),Z864,Z864⟩,⟨Z1729,Z5954,Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z7571,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3564⟩,⟨⟨Z1060,Z5206,Z1060,Z1060⟩,⟨Z1899,Z6550,Z1899,Z1899⟩,⟨(R u100 Z2704 100),Z7844,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,Z5273,Z1105,Z1105⟩,⟨(R (R Z1948 u46 46) u54 54),Z6682,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z304 7),(R Z4286 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5481 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6896,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z581 76),Z4685,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5786,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7135,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨Z922,(R Z5085 u84 84),Z922,Z922⟩,⟨Z1765,(R Z6098 u119 119),Z1765,Z1765⟩,⟨Z2616,Z7603,Z2616,Z2616⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,Z6750,Z1971,Z1971⟩,Z2878⟩,⟨⟨(R u7 Z340 7),Z4379,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1363,Z5545,Z1363,Z1363⟩,⟨Z2186,Z6952,Z2186,Z2186⟩,(R Z3119 u128 128)⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R (R Z4919 u78 78) u84 84),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R u127 Z1592 127),Z5814,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2391 126),Z7320,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3454⟩,⟨⟨Z975,(R (R Z5150 u84 84) u112 112),Z975,Z975⟩,⟨(R u100 Z1849 100),Z6374,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2660 u119 119),Z7650,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4094 u78 78) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z5376,Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6811,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2929 u119 119) u128 128)⟩,⟨⟨Z436,Z4547,Z436,Z436⟩,⟨Z1392,Z5715,Z1392,Z1392⟩,⟨Z2223,Z6978,Z2223,Z2223⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u1 Z814 1),(R (R Z5022 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5844 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z7508,Z2507,Z2507⟩,Z3522⟩,⟨⟨Z992,(R (R Z5176 u84 84) u112 112),Z992,Z992⟩,⟨(R u100 Z1865 100),Z6494,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2684,Z7752,Z2684,Z2684⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z5413,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2068 100),Z6859,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z515 u12 12),Z4631,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1464,Z5755,Z1464,Z1464⟩,⟨Z2248,Z7055,Z2248,Z2248⟩,Z3352⟩,⟨⟨Z879,(R Z5058 u84 84),Z879,Z879⟩,⟨(R Z1738 u36 36),Z5978,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2576,Z7580,Z2576,Z2576⟩,Z3570⟩,⟨⟨(R Z1070 u69 69),Z5214,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1905,Z6574,Z1905,Z1905⟩,Z2719,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5228 u112 112),Z1076,Z1076⟩,⟨(R Z1919 u69 69),Z6610,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z268,Z4239,Z268,Z268⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z6884,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z523 76),(R Z4650 u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1485,Z5766,Z1485,Z1485⟩,⟨(R (R Z2268 u12 12) u36 36),Z7088,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3372⟩,⟨⟨Z907,(R (R Z5066 u84 84) u112 112),Z907,Z907⟩,⟨Z1746,Z6010,Z1746,Z1746⟩,⟨Z2590,(R Z7587 u119 119),Z2590,Z2590⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R Z5285 u112 112),Z1114,Z1114⟩,⟨Z1953,(R Z6710 u119 119),Z1953,Z1953⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z314 7),Z4306,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1331,(R Z5490 u112 112),Z1331,Z1331⟩,⟨Z2151,Z6904,Z2151,Z2151⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u76 Z586 76),Z4711,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1565,Z5794,Z1565,Z1565⟩,⟨Z2330,Z7213,Z2330,Z2330⟩,Z3424⟩,⟨⟨Z943,(R (R Z5095 u84 84) u112 112),Z943,Z943⟩,⟨Z1791,Z6150,Z1791,Z1791⟩,⟨Z2629,Z7614,Z2629,Z2629⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R Z5320 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1976,Z6766,Z1976,Z1976⟩,Z2888⟩,⟨⟨(R u1 Z392 1),Z4399,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5566 u112 112),Z1373,Z1373⟩,⟨Z2193,(R Z6958 u119 119),Z2193,Z2193⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4950 u78 78),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1637 96),(R Z5821 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2423,Z7333,Z2423,Z2423⟩,Z3500⟩,⟨⟨Z980,(R Z5159 u84 84),Z980,Z980⟩,⟨(R u100 Z1854 100),Z6402,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2665 u119 119),Z7716,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1205,Z5395,Z1205,Z1205⟩,⟨(R u71 Z2018 71),Z6818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z464 u12 12),Z4570,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1409,(R Z5732 u112 112),Z1409,Z1409⟩,⟨Z2233,Z6995,Z2233,Z2233⟩,Z3319⟩,⟨⟨(R u65 Z845 65),(R (R Z5037 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z7520,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3534⟩,⟨⟨Z1046,(R Z5184 u84 84),Z1046,Z1046⟩,⟨(R u100 Z1870 100),Z6514,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2692 u36 36),Z7766,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z5264,Z1088,Z1088⟩,⟨(R Z1923 u69 69),Z6634,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2769 u119 119) u125 125)⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4255,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1280 121),(R Z5466 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z6889,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4659 u112 112),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1496 u125 125),(R Z5771 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7097,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3382⟩,⟨⟨(R Z911 u84 84),(R Z5071 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1753 100),Z6030,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2605,Z7591,Z2605,Z2605⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R Z5293 u112 112),Z1123,Z1123⟩,⟨Z1957,Z6725,Z1957,Z1957⟩,Z2837⟩,⟨⟨(R u71 Z328 71),Z4331,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1340,Z5497,Z1340,Z1340⟩,⟨(R (R Z2162 u46 46) u58 58),Z6925,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R u76 Z596 76),Z4723,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1579 u63 63),(R Z5799 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2342 u125 125),Z7222,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3430⟩,⟨⟨(R Z967 u84 84),(R Z5100 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1797 100),Z6218,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2642,Z7623,Z2642,Z2642⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z5325,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z6799,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2916⟩,⟨⟨(R u65 Z421 65),Z4414,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5570 u112 112),Z1381,Z1381⟩,⟨Z2198,Z6962,Z2198,Z2198⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z5010 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5833,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u127 Z2441 127),Z7491,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3506⟩,⟨⟨Z984,(R Z5167 u84 84),Z984,Z984⟩,⟨(R u100 Z1858 100),Z6422,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2670,Z7739,Z2670,Z2670⟩,Z3707⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4150 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 Z1217 96),(R Z5400 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2044,Z6833,Z2044,Z2044⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z480 76),Z4583,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5736 u112 112),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2238,Z7003,Z2238,Z2238⟩,Z3324⟩,⟨⟨(R u65 Z853 65),(R Z5042 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5864,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z7530 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩,⟨⟨Z1054,Z5198,Z1054,Z1054⟩,⟨Z1894,Z6538,Z1894,Z1894⟩,⟨(R u100 Z2698 100),Z7828,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5270 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,(R u126 Z2803 126)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4278,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5476,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6893,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4667 u112 112),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5780,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2295,Z7101,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z915,(R Z5082 u84 84),Z915,Z915⟩,⟨Z1757,Z6074,Z1757,Z1757⟩,⟨Z2611,Z7595,Z2611,Z2611⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,Z5300,Z1127,Z1127⟩,⟨Z1965,Z6734,Z1965,Z1965⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z335 7),Z4347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1347,Z5540,Z1347,Z1347⟩,⟨Z2180,Z6946,Z2180,Z2180⟩,Z3091⟩,⟨⟨Z621,(R (R Z4915 u78 78) u84 84),Z621,Z621⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5808,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R Z2347 u125 125),Z7255,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩,⟨⟨Z972,(R (R Z5141 u84 84) u112 112),Z972,Z972⟩,⟨(R u100 Z1846 100),Z6358,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2649,Z7633,Z2649,Z2649⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4063 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z5371,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z6807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2925 u119 119) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4539,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5584,Z1389,Z1389⟩,⟨Z2212,(R Z6970 u119 119),Z2212,Z2212⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z5017 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5840 u112 112),Z1659,Z1659⟩,⟨(R u64 Z2462 64),Z7499,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3517⟩,⟨⟨Z988,(R (R Z5173 u84 84) u112 112),Z988,Z988⟩,⟨(R u100 Z1862 100),Z6442,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2677,Z7745,Z2677,Z2677⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4170 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u57 Z1239 57),Z5409,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2057 100),Z6842,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z491 u78 78),Z4615,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5748,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2242,(R Z7026 u119 119),Z2242,Z2242⟩,Z3339⟩,⟨⟨Z873,(R Z5049 u78 78),Z873,Z873⟩,⟨(R Z1734 u36 36),Z5958,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2551 121),Z7574,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3566⟩,⟨⟨Z1062,Z5211,Z1062,Z1062⟩,⟨Z1900,Z6554,Z1900,Z1900⟩,(R u100 Z2706 100),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,Z5275,Z1106,Z1106⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6686 u119 119),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z305 7),(R Z4287 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1316,Z5485,Z1316,Z1316⟩,⟨Z2131,Z6897,Z2131,Z2131⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z582 76),Z4686,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5789 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7158,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z926,(R Z5086 u84 84),Z926,Z926⟩,⟨(R Z1787 u36 36),Z6114,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2619,Z7605,Z2619,Z2619⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z5308,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,Z6751,Z1972,Z1972⟩,Z2884⟩,⟨⟨(R u7 Z341 7),Z4383,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1365,Z5549,Z1365,Z1365⟩,⟨Z2187,Z6953,Z2187,Z2187⟩,(R Z3120 u128 128)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R Z4930 u78 78) u112 112),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R u127 Z1594 127),(R Z5817 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2396 u78 78) u112 112),Z7322,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3455⟩,⟨⟨Z976,(R Z5151 u84 84),Z976,Z976⟩,⟨(R u100 Z1850 100),Z6382,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2661 u119 119),Z7691,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4099 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1183,Z5380,Z1183,Z1183⟩,⟨(R u71 Z2007 71),Z6812,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2930 u128 128)⟩,⟨⟨Z440,Z4554,Z440,Z440⟩,⟨Z1394,(R Z5718 u112 112),Z1394,Z1394⟩,⟨Z2224,Z6986,Z2224,Z2224⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u1 Z817 1),(R Z5023 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5845 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z7512,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩,⟨⟨Z994,(R Z5178 u84 84),Z994,Z994⟩,⟨(R u100 Z1866 100),Z6498,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2687 u36 36),(R Z7753 u119 119),(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),Z5415,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6865,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z517 u12 12),Z4635,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5757,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2254,Z7057,Z2254,Z2254⟩,Z3353⟩,⟨⟨Z882,(R Z5059 u84 84),Z882,Z882⟩,⟨(R u100 Z1740 100),Z5986,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7581,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3572⟩,⟨⟨(R Z1072 u69 69),(R Z5215 u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1908,Z6586,Z1908,Z1908⟩,Z2735,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,Z5229,Z1077,Z1077⟩,⟨(R Z1920 u69 69),Z6614,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2764⟩,⟨⟨Z269,Z4243,Z269,Z269⟩,⟨(R u121 Z1276 121),(R Z5457 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z6885,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z529 76),(R Z4651 u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1487,(R Z5768 u112 112),Z1487,Z1487⟩,⟨(R u100 Z2270 100),Z7091,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3373⟩,⟨⟨Z908,(R Z5067 u84 84),Z908,Z908⟩,⟨(R u100 Z1749 100),Z6014,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2596,Z7588,Z2596,Z2596⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z5286,Z1115,Z1115⟩,⟨Z1954,Z6713,Z1954,Z1954⟩,Z2821⟩,⟨⟨(R u7 Z315 7),Z4307,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1336,(R Z5491 u112 112),Z1336,Z1336⟩,⟨(R (R Z2157 u46 46) u58 58),Z6911,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4714,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1574 u32 32),(R Z5796 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2332,Z7216,Z2332,Z2332⟩,Z3425⟩,⟨⟨Z961,(R Z5096 u84 84),Z961,Z961⟩,⟨(R u100 Z1793 100),(R Z6166 u119 119),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2632,Z7616,Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5321,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z6793,Z1977,Z1977⟩,(R u64 Z2895 64)⟩,⟨⟨(R u1 Z398 1),Z4403,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5567 u112 112),Z1375,Z1375⟩,⟨Z2194,Z6959,Z2194,Z2194⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4959 u78 78) u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5823,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R Z2426 u63 63),Z7337,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3501⟩,⟨⟨Z981,(R Z5163 u84 84),Z981,Z981⟩,⟨(R u100 Z1855 100),Z6406,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2666,(R Z7717 u119 119),Z2666,Z2666⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4127 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1206 u32 32),(R Z5397 u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u71 Z2021 71),Z6819,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z469 76),Z4575,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5733 u112 112),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2235,Z6996,Z2235,Z2235⟩,Z3321⟩,⟨⟨(R u65 Z847 65),(R (R Z5038 u78 78) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z7524,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3545⟩,⟨⟨Z1049,(R Z5185 u84 84),Z1049,Z1049⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,⟨Z2693,(R Z7768 u119 119),Z2693,Z2693⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5266,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,Z6638,Z1924,Z1924⟩,(R Z2770 u125 125)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4259,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1282,Z5471,Z1282,Z1282⟩,⟨(R u121 Z2115 121),Z6890,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z574 76),(R Z4662 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1497 u125 125),(R Z5772 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u100 Z2282 100),Z7098,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3384⟩,⟨⟨(R Z912 u84 84),(R Z5078 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1754 100),Z6050,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2607,Z7592,Z2607,Z2607⟩,Z3595⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1124,(R Z5294 u112 112),Z1124,Z1124⟩,⟨Z1959,Z6727,Z1959,Z1959⟩,(R Z2846 u63 63)⟩,⟨⟨(R u71 Z329 71),Z4339,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2166,Z6926,Z2166,Z2166⟩,(R u64 Z3088 64)⟩,⟨⟨Z599,(R (R Z4904 u78 78) u84 84),Z599,Z599⟩,⟨(R u96 Z1580 96),(R Z5800 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2344 u125 125),Z7225,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3441⟩,⟨⟨(R Z968 u84 84),(R (R Z5108 u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1799 100),Z6226,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2643,Z7628,Z2643,Z2643⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z5333 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z6802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2917⟩,⟨⟨(R u65 Z422 65),Z4415,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨Z2204,Z6964,Z2204,Z2204⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z719 7),(R Z5012 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5835,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u127 Z2444 127),Z7494,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3509⟩,⟨⟨Z985,(R Z5168 u84 84),Z985,Z985⟩,⟨(R u100 Z1859 100),Z6426,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2671,Z7742,Z2671,Z2671⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4162 u84 84) u112 112),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u96 Z1223 96),(R Z5401 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2052 u36 36),Z6835,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z481 76),(R Z4594 u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 Z1427 96),Z5741,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2239,Z7023,Z2239,Z2239⟩,Z3326⟩,⟨⟨(R u65 Z854 65),(R Z5043 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5866,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7567,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3551⟩,⟨⟨Z1056,(R Z5201 u112 112),Z1056,Z1056⟩,⟨Z1897,Z6542,Z1897,Z1897⟩,⟨(R u100 Z2700 100),Z7838,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z1937,Z6666,Z1937,Z1937⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z302 7),Z4279,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5478,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6894,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4679,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1533 126),Z5781,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2310,(R Z7106 u119 119),Z2310,Z2310⟩,Z3390⟩,⟨⟨(R Z916 u84 84),(R Z5083 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,Z6082,Z1758,Z1758⟩,⟨Z2612,(R Z7596 u119 119),Z2612,Z2612⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,Z5301,Z1128,Z1128⟩,⟨Z1968,Z6735,Z1968,Z1968⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z337 7),Z4359,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1349,Z5542,Z1349,Z1349⟩,⟨Z2183,Z6947,Z2183,Z2183⟩,(R Z3095 u58 58)⟩,⟨⟨Z625,(R (R Z4916 u78 78) u84 84),Z625,Z625⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5809,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u126 Z2380 126),Z7263,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3451⟩,⟨⟨Z973,(R Z5146 u84 84),Z973,Z973⟩,⟨(R u100 Z1847 100),Z6362,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2655,Z7639,Z2655,Z2655⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),Z5373,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z6808,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2926 u119 119) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4543,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5708,Z1390,Z1390⟩,⟨Z2217,Z6972,Z2217,Z2217⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z725 7),(R Z5019 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5841 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2471 64),(R Z7500 u119 119),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3519⟩,⟨⟨Z989,(R (R Z5174 u84 84) u112 112),Z989,Z989⟩,⟨(R u100 Z1863 100),(R Z6446 u119 119),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2679,Z7750,Z2679,Z2679⟩,Z3715⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4179 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u57 Z1242 57),Z5410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,Z6846,Z2059,Z2059⟩,(R u121 Z2956 121)⟩,⟨⟨Z493,(R Z4623 u112 112),Z493,Z493⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨Z2243,Z7032,Z2243,Z2243⟩,Z3341⟩,⟨⟨Z875,(R Z5052 u78 78),Z875,Z875⟩,⟨(R Z1735 u36 36),Z5962,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,Z7576,Z2560,Z2560⟩,Z3568⟩,⟨⟨Z1064,Z5212,Z1064,Z1064⟩,⟨Z1902,Z6558,Z1902,Z1902⟩,(R u100 Z2709 100),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5278 u112 112),Z1108,Z1108⟩,⟨(R (R Z1950 u46 46) u54 54),Z6694,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z306 7),Z4291,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1317,Z5486,Z1317,Z1317⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,(R u121 Z3048 121)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4687,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u126 Z1544 126),Z5790,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7202,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3417⟩,⟨⟨Z938,(R Z5088 u84 84),Z938,Z938⟩,⟨(R Z1788 u36 36),Z6118,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2620,Z7608,Z2620,Z2620⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1973,Z6753,Z1973,Z1973⟩,Z2885⟩,⟨⟨(R u7 Z344 7),(R Z4393 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1367,(R Z5552 u112 112),Z1367,Z1367⟩,⟨Z2188,Z6954,Z2188,Z2188⟩,Z3121⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4931 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u96 Z1633 96),(R Z5818 u112 112),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2401,Z7324,Z2401,Z2401⟩,Z3456⟩,⟨⟨Z977,(R Z5152 u84 84),Z977,Z977⟩,⟨(R u100 Z1851 100),Z6386,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2662 u119 119),Z7695,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4111 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1194,(R Z5383 u112 112),Z1194,Z1194⟩,⟨(R u71 Z2010 71),Z6814,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z459,(R Z4562 u112 112),Z459,Z459⟩,⟨Z1396,Z5722,Z1396,Z1396⟩,⟨Z2226,Z6988,Z2226,Z2226⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u1 Z823 1),(R Z5027 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5847 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z7515,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3530⟩,⟨⟨Z1023,(R Z5179 u84 84),Z1023,Z1023⟩,⟨(R u100 Z1867 100),Z6502,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2689 u36 36),Z7754,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4226 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),Z5423,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6867,Z2083,Z2083⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z518 u12 12),Z4639,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5758,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2264 u12 12) u36 36),Z7082,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3355⟩,⟨⟨Z895,(R Z5063 u84 84),Z895,Z895⟩,⟨(R u100 Z1741 100),Z5990,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7582,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3574⟩,⟨⟨(R Z1073 u69 69),Z5216,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1909,Z6594,Z1909,Z1909⟩,(R (R Z2740 u54 54) u61 61),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30578 ok30578)
