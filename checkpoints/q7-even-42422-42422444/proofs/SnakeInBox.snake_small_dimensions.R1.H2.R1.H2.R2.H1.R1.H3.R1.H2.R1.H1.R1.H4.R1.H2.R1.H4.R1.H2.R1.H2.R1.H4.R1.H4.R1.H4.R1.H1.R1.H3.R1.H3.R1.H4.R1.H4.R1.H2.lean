import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s35361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 7046750245) (lf 1080963974583681078) (lf 7046750245) (lf 7046750245)) (node (lf 58829174317131) (lf 1130493677161185312) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712081641) (lf 8560172037099036901396) (lf 16712081641) (lf 16712081641))) (node (node (lf 112161729912964) (lf 8412490002516081475612) (lf 112161729912964) (lf 112161729912964)) (node (lf 1564849) (lf 9150566961834990714964) (lf 1564849) (lf 1564849)) (node (lf 48933972369429) (lf 1103490772168654896) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 8781695104366632828964) (lf 2007219) (lf 2007219))) (node (node (lf 12416376981) (lf 7896026213243641315372) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 9150621013826612281444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 6789068426640514777096) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1040505)) (node (node (lf 8117414157133615939724) (lf 9150548929844295155764) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 104465954111648) (lf 1103489670241091596) (lf 104465954111648) (lf 104465954111648)) (node (lf 15772442819) (lf 7969903241739952013320) (lf 15772442819) (lf 15772442819)) (lf 3260715))) (node (node (node (lf 106663500726404) (lf 3391851) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046897673) (lf 981886981804605498) (lf 7046897673) (lf 7046897673)) (node (lf 128657491845314) (lf 1103483074781839396) (lf 128657491845314) (lf 128657491845314)) (node (lf 9224444022773874507946) (lf 6789140494130157486106) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1812111379) (lf 8855256896282189807644) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 9150666041026793046100) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1103500668310323256) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7969822193439333613606) (lf 2023543) (lf 2023543))) (node (node (lf 14564139145) (lf 8634031084182186917932) (lf 14564139145) (lf 14564139145)) (node (lf 16711622837) (lf 1117021358905032810) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 7969687068957837836296) (lf 14832853205) (lf 14832853205)) (lf 3178761)) (node (node (lf 1297089471455674396) (lf 1035926878798266420) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1613893) (lf 1130500273425743892) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 7969660049559096819724) (lf 130307497435301) (lf 130307497435301)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 1080966173606936634) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832738445) (lf 1130504672680280102) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 8560036935707285307424) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182981046450943836164) (lf 9150539909450900865052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339638464533) (lf 9150666042126304673878) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1130531062973005892) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7969822195638356869162) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073885339) (lf 1026915281496997932) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 1103475376321282056) (lf 12685107381) (lf 12685107381)) (node (lf 105785658228184424664121374) (lf 6494001586253917896712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195157)) (node (node (lf 12013887651) (lf 8412634131997808754742) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 1130494776001740822) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 8560036924712169029644) (lf 131407277777095) (lf 131407277777095)) (lf 3195205))) (node (node (node (lf 614411) (lf 1026943867054456839) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 8486529206778466173004) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1103478677137915946) (lf 6107603027) (lf 6107603027)) (node (lf 16175194289) (lf 7010591500505180471332) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136348821) (lf 8634112140179386712092) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 8486529217773582450784) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 1103509466550960216) (lf 16711885015) (lf 16711885015)) (node (lf 2056429) (lf 8560172056890246201400) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397525) (lf 8633913994989921583156) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325111) (lf 1103503963624030216) (lf 12819325111) (lf 12819325111)) (node (lf 15101321377) (lf 7969786148149640167432) (lf 15101321377) (lf 15101321377)) (lf 3522845)) (node (node (lf 810742502000967812) (lf 8634085132875273601078) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15637995717) (lf 1130493676758532122) (lf 15637995717) (lf 15637995717)) (node (lf 7047274597) (lf 8781623033578455236620) (lf 7047274597) (lf 7047274597)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 3825524745) (lf 8633995063081749282874) (lf 3825524745) (lf 3825524745)) (node (lf 99739700883462732043010058) (lf 1103478676466827296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 6789095455934860443670) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 7527082315773431414812) (lf 647185) (lf 647185)) (node (lf 1958059) (lf 8855446078252865290324) (lf 1958059) (lf 1958059)) (node (lf 1531270608053633044) (lf 1103500667773452336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 6789194543922755797030) (lf 2023603) (lf 2023603))) (node (node (lf 14563942551) (lf 8633895976193365557292) (lf 14563942551) (lf 14563942551)) (node (lf 1515577) (lf 1053967665586847844) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 6124994647185017716744) (lf 122610379350171) (lf 122610379350171)) (lf 991329)) (node (node (lf 2214846487) (lf 9150566944242804670516) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1103509461450686476) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264581) (lf 5534689831825006821388) (lf 57731139264581) (lf 57731139264581)) (lf 3440941))) (node (node (node (lf 2483101701) (lf 3539307) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 9150593969139103825978) (lf 32438613270563) (lf 32438613270563)) (node (lf 182524098199564) (lf 1103490771363348516) (lf 182524098199564) (lf 182524098199564)) (node (lf 15906726061) (lf 6789167515727921758234) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 8633913981795782049820) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8855419057754612645974) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 1130534360702631992) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 8191210143922015158310) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684649324680) (lf 963864886713696300) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414164371814629418) (lf 1103463281693196296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305037) (lf 7231844327605877866504) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 15100813469) (lf 9150666023434607001652) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 1103490770289606676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 6051252709085342334988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022243) (lf 9150539935839179931724) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 1103490771497566246) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666995278) (lf 8560172043696106668064) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295408787) (lf 9150548916650155622428) (lf 14295408787) (lf 14295408787)) (node (lf 1387137825643986964) (lf 8855446081551400173658) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1103503967784779846) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032793) (lf 8560289142783976652842) (lf 8121032793) (lf 8121032793))) (node (node (lf 119859250954395) (lf 9150666019036560490540) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548461) (lf 1103483072902791176) (lf 1548461) (lf 1548461)) (node (lf 123160269373654) (lf 7453232278088559411208) (lf 123160269373654) (lf 123160269373654)) (lf 3227927)) (node (node (lf 3557072931) (lf 8855392018564662329398) (lf 3557072931) (lf 3557072931)) (node (lf 1630279) (lf 1103483073842315286) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 8781442889593360089100) (lf 128108608413863) (lf 128108608413863)) (lf 3211591))) (node (node (node (lf 42333143932933) (lf 123153758814219) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 9150621000632472748108) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 1130511270018580522) (lf 6107586579) (lf 6107586579)) (node (lf 16175145137) (lf 8560118002699601379364) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256632915856606773254) (lf 1053928083168247836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 1026943868799320160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930389) (lf 1130531064717836382) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007261) (lf 8191264197013148352568) (lf 2007261) (lf 2007261))) (node (node (lf 103914386186389) (lf 8486421107193269551156) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819341497) (lf 1103512759717183496) (lf 12819341497) (lf 12819341497)) (node (lf 1013431976714764448) (lf 7453313342881852227592) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 8486529194683838267446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630345) (lf 1103483074110750746) (lf 1630345) (lf 1630345)) (node (lf 7584161893) (lf 6493992585651732906004) (lf 7584161893) (lf 7584161893)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 9150539925943575281722) (lf 3288637449) (lf 3288637449)) (node (lf 120410282221763) (lf 1130514567882424352) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245323) (lf 6494001593950499291158) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 1071961176731369638) (lf 8855464092651374805076) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311307415701) (lf 1103509463866605616) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 7969786164642314584102) (lf 1859795) (lf 1859795))) (node (node (lf 12416458901) (lf 8633913990591875072044) (lf 12416458901) (lf 12416458901)) (node (lf 8120639541) (lf 8855491124144743727206) (lf 8120639541) (lf 8120639541)) (node (lf 122610245001371) (lf 7305586267904576503816) (lf 122610245001371) (lf 122610245001371)) (lf 3195139)) (node (node (lf 4228112411) (lf 8855446060660679245876) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1130488178797658132) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 6124985642184786214924) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 8634112156672061128762) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14832738507) (lf 1103509463061299236) (lf 14832738507) (lf 14832738507)) (node (lf 15906676941) (lf 7969822186842263846938) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 8265060165114212745244) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9150593984532266614870) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1130525565012131902) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 8560199068592405823526) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 981879285223211052) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 1103466580228128776) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 6789140484234552836104) (lf 14832738461) (lf 14832738461)) (lf 3260685)) (node (node (lf 2885984291) (lf 8264979114614571089974) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1130525562193559572) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 6789140486433576091660) (lf 61029942616135) (lf 61029942616135)) (lf 3522875))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 9150548943038434689100) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1103500667102363686) (lf 7449862223) (lf 7449862223)) (node (lf 16175194343) (lf 8191102056431446442020) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 8486511165991677591580) (lf 10537312389) (lf 10537312389)) (node (lf 103915996881045) (lf 8634112174264247173210) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549304248956297300) (lf 1103512763877933126) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1121531563521933528) (lf 8191183127821809025072) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888236565) (lf 7896026217641687826484) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 1103489669972656136) (lf 12684992669) (lf 12684992669)) (node (lf 14967062742) (lf 8781397851398063046664) (lf 14967062742) (lf 14967062742)) (lf 3162395)) (node (node (lf 55528894341157) (lf 8486466144289054965814) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511622) (lf 1130514567211335702) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266394278) (lf 8781478918390379118604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663))) (node (node (node (lf 81000834017446539126980612) (lf 1117024657037197323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1080976069211586636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 8191237164420267802660) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 7527082324569524437036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 8855491120846208843872) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 5460866824533992112136) (lf 16711885013) (lf 16711885013)) (node (lf 1810621) (lf 8781695121958818873412) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682645) (lf 8265096207105371308084) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819308705) (lf 1130488178260787212) (lf 12819308705) (lf 12819308705)) (node (lf 7181492323) (lf 8781478916191355863048) (lf 7181492323) (lf 7181492323)) (lf 3260711)) (node (node (lf 6912663591) (lf 1026920779055136822) (lf 6912663591) (lf 6912663591)) (node (lf 1613961) (lf 1130511268944838682) (lf 1613961) (lf 1613961)) (node (lf 136904835916005) (lf 8560036929110215540756) (lf 136904835916005) (lf 136904835916005)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 9150548933142830039098) (lf 7046733833) (lf 7046733833)) (node (lf 119860459299010) (lf 1103473179177041956) (lf 119860459299010) (lf 119860459299010)) (node (lf 129207851638955) (lf 8191183113528157863958) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 7896026204447548293148) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 9150621005030519259220) (lf 1450157) (lf 1450157)) (node (lf 9002984002601856041108) (lf 1130507972423172152) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040053) (lf 7010591501604692099110) (lf 2040053) (lf 2040053))) (node (node (lf 14564139157) (lf 9150503889449974857772) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 1080990362862747750) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 6789095448238279049224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260675)) (node (node (lf 6375858207) (lf 9150611980239078457396) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1103473178103300116) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 7010429357724455305228) (lf 125909316706469) (lf 125909316706469)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 8855491099955487916090) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 1130496976098770982) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 7231862355198526914592) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 8265096193911231774748) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1026938371241181270) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 1103490773510832196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 8781650069469870669862) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897477251082) (lf 9150593961442522431532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224227824150619963546) (lf 1103472077786349576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 8191093033839028895752) (lf 69825498701915) (lf 69825498701915)) (lf 3260687)) (node (node (lf 12013838499) (lf 8855274924974350483510) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 1130488178931875862) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 8781388846397831544844) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309887))) (node (node (node (lf 1122437) (lf 819749693805658123) (lf 1122437) (lf 1122437)) (node (lf 1351106279510458380) (lf 8634085144969901506636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1974497) (lf 1103509463195516966) (lf 1974497) (lf 1974497)) (node (lf 62129856913457) (lf 7453250307880231714852) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408773) (lf 1008892086894460956) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424645268) (lf 1053962168028708954) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 1103509465611436106) (lf 14564384981) (lf 14564384981)) (node (lf 1121530463204868280) (lf 8560262124484747264048) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1279039888305635348) (lf 8855256909476329340980) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070832541726) (lf 1103492968507588616) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6510288929) (lf 6789194527430081380360) (lf 6510288929) (lf 6510288929)) (lf 3293467)) (node (node (lf 99517413499013) (lf 8265123229802647207990) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 1103509462121775126) (lf 15503909063) (lf 15503909063)) (node (lf 9076870067985174806694) (lf 8781532961585907662860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293515))) (node (node (node (lf 112711552835717) (lf 6641602571436743295004) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 8855401042256591503444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 1130504673351368752) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 8191264186018032074788) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 8412526040109193527340) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1080987064327864416) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040025) (lf 8559919828922833928200) (lf 2040025) (lf 2040025)) (node (lf 8523735103) (lf 8781650087062056714310) (lf 8523735103) (lf 8523735103))) (node (node (lf 121506572181645) (lf 8043744285419708792884) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416589985) (lf 1130496974353940492) (lf 12416589985) (lf 12416589985)) (node (lf 15369789603) (lf 8560172030501967134728) (lf 15369789603) (lf 15369789603)) (lf 3522857)) (node (node (lf 126456052375714) (lf 8855491097756464660534) (lf 126456052375714) (lf 126456052375714)) (node (lf 1777801) (lf 1103509462390210586) (lf 1777801) (lf 1777801)) (node (lf 16712016103) (lf 7010591491709087449108) (lf 16712016103) (lf 16712016103)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 3825606695) (lf 1116992771602710582) (lf 3825606695) (lf 3825606695)) (node (lf 58829979623499) (lf 1103473178908606496) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 8781559987581718446100) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112161730035853) (lf 8633850931400998748188) (lf 112161730035853) (lf 112161730035853)) (node (lf 1958065) (lf 981901275455766612) (lf 1958065) (lf 1958065)) (node (lf 48933972254741) (lf 1130512369932877872) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 6494019617145101828134) (lf 2056439) (lf 2056439))) (node (node (lf 14563860629) (lf 8264961094718503436332) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 1035953267077333092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224209946) (lf 8559955857719852957704) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1040497)) (node (node (lf 8117414155484147122316) (lf 963869284760207412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103366442483872) (lf 1130512367516958732) (lf 103366442483872) (lf 103366442483872)) (node (lf 15772442787) (lf 8560199052099731406856) (lf 15772442787) (lf 15772442787)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (node (lf 10920940896786848202788) (lf 8412724206189379584058) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1679437) (lf 1130504672546062372) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 7231862351899992031258) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812127763) (lf 9150404801462079504412) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1080980467258097748) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1103503966845255736) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 8191183122324250886182) (lf 8523817079) (lf 8523817079))) (node (node (lf 828750302433935496) (lf 9150539918246993887276) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 2039993) (lf 1117024657439916144) (lf 2039993) (lf 2039993)) (node (lf 14832853197) (lf 8559982879317617229832) (lf 14832853197) (lf 14832853197)) (lf 3211529)) (node (node (lf 1297089471455674384) (lf 8855491096656953032756) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 55531042086981) (lf 1103483073708097556) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 8191020978444014092300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 1116994970625966138) (lf 12550758563) (lf 12550758563)) (node (lf 15906480269) (lf 1103486373450989606) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324327) (lf 7231916398394055458848) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10182981059645083369476) (lf 954848891365916700) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387139475112869924) (lf 1080981566769725526) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332287348821) (lf 1130534361507938372) (lf 53332287348821) (lf 53332287348821)) (node (lf 1117028512710705334) (lf 8191183124523274141738) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120409073868947) (lf 1035922480751755308) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1130496974085505032) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424395685918) (lf 6789149491433807593480) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227925)) (node (node (lf 15235113123) (lf 9150503894947532996662) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1130496975025029142) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 6789167508031340363788) (lf 131407277777063) (lf 131407277777063)) (lf 3227973))) (node (node (node (lf 1155085) (lf 1035951066443415563) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 9150611993433217990732) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 1130500274902138922) (lf 5704933395) (lf 5704933395)) (node (lf 16175177961) (lf 7231952429390097743908) (lf 16175177961) (lf 16175177961))) (node (node (lf 117110136283269) (lf 8855473069064303984668) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 8634103170363527299168) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777879) (lf 1103512765085892696) (lf 1777879) (lf 1777879)) (node (lf 2056413) (lf 8781532985775163473976) (lf 2056413) (lf 2056413))) (node (node (lf 88521223397517) (lf 8855274923874838855732) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564859) (lf 1130525561388253192) (lf 1564859) (lf 1564859)) (node (lf 15101305049) (lf 8191147077034557440008) (lf 15101305049) (lf 15101305049)) (lf 3178785)) (node (node (lf 1026919682631049378) (lf 8855446061760190873654) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13356277897) (lf 1130494776270176282) (lf 13356277897) (lf 13356277897)) (node (lf 7584161895) (lf 8781650055176219508748) (lf 7584161895) (lf 7584161895)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 7046897703) (lf 9150503897146556252218) (lf 7046897703) (lf 7046897703)) (node (lf 99740291179273090748661770) (lf 1130500274231050272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 7010456384819777716246) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 7822230220953321111580) (lf 253963) (lf 253963)) (node (lf 1564839) (lf 9150593983432754987092) (lf 1564839) (lf 1564839)) (node (lf 1531272257522401300) (lf 1130522265537675312) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056419) (lf 7231916401692590342182) (lf 2056419) (lf 2056419))) (node (node (lf 12416376969) (lf 9150404810258172526636) (lf 12416376969) (lf 12416376969)) (node (lf 3825655861) (lf 9150666049822886068324) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 6493929528659879837704) (lf 121510733439179) (lf 121510733439179)) (lf 925793)) (node (node (lf 4228128799) (lf 981883683269722164) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1130534357749841932) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 1008908579568877626) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1130512369127571492) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 8781415875692177211418) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 8855274910680699322396) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 9150566962934502342742) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 1130512370872401982) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 7453376409769309945894) (lf 8523800679) (lf 8523800679))) (node (node (lf 972878685320429704) (lf 8486484153190006341676) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1414164371814629402) (lf 1130484879457419272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101304989) (lf 8560009900915381501960) (lf 15101304989) (lf 15101304989)) (lf 3178765)) (node (node (lf 15100813469) (lf 1080962875072053300) (lf 15100813469) (lf 15100813469)) (node (lf 13758931139) (lf 1130514567077117972) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041038983332) (lf 7231844329804901122060) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440955))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578930204834) (lf 954875279644983372) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731147) (lf 1130512369261789222) (lf 7449731147) (lf 7449731147)) (node (lf 13503584177088541540430) (lf 6494001601647080685604) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 99516339626131) (lf 963856090620674076) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112755220) (lf 9150593986731289870426) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1549291054346977364) (lf 1130525565549002822) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8121032761) (lf 7010591507102250238000) (lf 8121032761) (lf 8121032761))) (node (node (lf 981886983818403986) (lf 1080958477025542188) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548445) (lf 1130504670667014152) (lf 1548445) (lf 1548445)) (node (lf 123160269373654) (lf 7969741112153366380552) (lf 123160269373654) (lf 123160269373654)) (lf 3277079)) (node (node (lf 3557138469) (lf 9150539923744552026166) (lf 3557138469) (lf 3557138469)) (node (lf 12027664488512300269574) (lf 1130504671606538262) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941351) (lf 7010591487311040937996) (lf 135805726941351) (lf 135805726941351)) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 125352782102539) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 9150639015030982262860) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1130512369530224682) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 8781478931584518651940) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777031044682629126) (lf 9150666010240467468316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407855638) (lf 8855473106447699329120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 1130534363252768862) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 8781695115361749106744) (lf 2007229) (lf 2007229))) (node (node (lf 103914386186381) (lf 9150503893848021368884) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819341489) (lf 1130534357481406472) (lf 12819341489) (lf 12819341489)) (node (lf 1859683) (lf 7969822176946659196936) (lf 1859683) (lf 1859683)) (lf 3293473)) (node (node (lf 1026919682631049348) (lf 8634103147273783115830) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564253833) (lf 1130504671874973722) (lf 14564253833) (lf 14564253833)) (node (lf 8121032805) (lf 6789140490831622602772) (lf 8121032805) (lf 8121032805)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 954865384040333370) (lf 7046832165) (lf 7046832165)) (node (lf 129206375243971) (lf 1103509462792863776) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307900137643) (lf 6789149499130388987926) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731789) (lf 8855247889082935050268) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 9150611997831264501844) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1130531061630828592) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 8191147093527231856678) (lf 1859763) (lf 1859763))) (node (node (lf 14563942549) (lf 9150422824656682041388) (lf 14563942549) (lf 14563942549)) (node (lf 12416639157) (lf 9150639029324633423974) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 7969669054559328321544) (lf 120410684874907) (lf 120410684874907)) (lf 3219847)) (node (node (lf 6375596059) (lf 9150593965840568942644) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1130491477332590612) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 6272559594774731063308) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380184383498) (lf 8855473085556978401338) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15906480331) (lf 1103512761596231716) (lf 15906480331) (lf 15906480331)) (node (lf 15906676909) (lf 7969849208440028119066) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 9150503880653881835548) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 1008923972731666518) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 1103509464806129726) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 8781559997477323096102) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 8412724198492798189612) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1130488177992351752) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265136760400524181660) (lf 7305649318299359805448) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162383)) (node (node (lf 2886000675) (lf 8412553067204515938358) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1103509461987557396) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 7969732107153134878732) (lf 61029942616103) (lf 61029942616103)) (lf 3162431))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 963882478899740748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843405) (lf 1130522264866586662) (lf 1843405) (lf 1843405)) (node (lf 16040943847) (lf 8560036937906308562980) (lf 16040943847) (lf 16040943847))) (node (node (lf 12147990677) (lf 8634085118581622439964) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759972) (lf 8855473103149164445786) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 1130534361642156102) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531563521933496) (lf 8560118009296671146032) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888236557) (lf 8264961099116549947444) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1130511267736879112) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6494019600652427411464) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 99517413499043) (lf 8634040096878999814198) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 1103500666028621846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 7305793435686459179020) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162443))) (node (node (node (lf 81000834017453136398098442) (lf 131949851967499) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 1117004866230616140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 1130531061228175402) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 8560172045895129923620) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 7822230229749414133804) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 9150639026026098540640) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 6051162634893771505672) (lf 16711950553) (lf 16711950553)) (node (lf 1126034063100707004) (lf 8560199086184591867974) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 103914654638221) (lf 8412670159695316156468) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819243169) (lf 1130491476795719692) (lf 12819243169) (lf 12819243169)) (node (lf 15504023779) (lf 7305766411889671651336) (lf 15504023779) (lf 15504023779)) (lf 3309863)) (node (node (lf 10847144912192639614982) (lf 8634112154473037873206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564237449) (lf 1130512368456482842) (lf 14564237449) (lf 14564237449)) (node (lf 15638257893) (lf 6789167512429386874900) (lf 15638257893) (lf 15638257893)) (lf 3178841)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 3825606665) (lf 963872583295090746) (lf 3825606665) (lf 3825606665)) (node (lf 128656552321218) (lf 1130494776941264932) (lf 128656552321218) (lf 128656552321218)) (node (lf 9224444023324234498250) (lf 8191210135125922136086) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3288604689) (lf 8264961085922410414108) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 1035944470984310868) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 1103489673193881656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007269) (lf 7231952430489609371686) (lf 2007269) (lf 2007269))) (node (node (lf 12416458889) (lf 918828890439909420) (lf 12416458889) (lf 12416458889)) (node (lf 16711622839) (lf 1117019159881777254) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 7010456377123196321800) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3285391)) (node (node (lf 1318945) (lf 1026919679543509044) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1130494775867523092) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 7231790286609372577804) (lf 130307766132933) (lf 130307766132933)) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 9150639005135377612858) (lf 15772000427) (lf 15772000427)) (node (lf 121509793849485) (lf 1103478676869480486) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929895) (lf 8560027928508030550048) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 8412670146501176623132) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 9150621006130030886998) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 1103492972534120516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 8781695105466144456742) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 1008900882987483180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224218816401005428890) (lf 1130493675550572552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 8560027915313891016712) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 15235063971) (lf 9150422830154240180278) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 1130491477466808342) (lf 15369674949) (lf 15369674949)) (node (lf 108203214755541699262988326) (lf 6494001588452941152268) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3350935))) (node (node (node (lf 106507) (lf 94566456066059) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 8855446073854818779212) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16107962572) (lf 1130531060959739942) (lf 16107962572) (lf 16107962572)) (node (lf 7584210993) (lf 6789194542823244169252) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295670933) (lf 8855464061865049227292) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 9150666044325327929434) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1130531063375659082) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 8781695110963702595632) (lf 2056427) (lf 2056427))) (node (node (lf 1279039888305635340) (lf 9150404814656219037748) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1432213954964701214) (lf 1130514566271811592) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101321437) (lf 7231916385199915925512) (lf 15101321437) (lf 15101321437)) (lf 3440925)) (node (node (lf 125906229502117) (lf 8634058111277509328950) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 1130531059885998102) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 8781541968785162420236) (lf 1908841) (lf 1908841)) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 6715389547731715719196) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 9150548947436481200212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1103486374122078256) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 8560199067492894195748) (lf 2056437) (lf 2056437))) (node (node (lf 117659959222418) (lf 8633886968994110799916) (lf 117659959222418) (lf 117659959222418)) (node (lf 135801968320663) (lf 1117015861346893920) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 6051198663690790535176) (lf 1794139) (lf 1794139)) (node (lf 8523604031) (lf 8560289160376162697290) (lf 8523604031) (lf 8523604031))) (node (node (lf 6936696433977169445004) (lf 8265105214304626065460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 104466222612656) (lf 1130500272888872972) (lf 104466222612656) (lf 104466222612656)) (node (lf 15772475619) (lf 7969885227341442498568) (lf 15772475619) (lf 15772475619)) (lf 3162411)) (node (node (lf 3288653861) (lf 9150639002936354357302) (lf 3288653861) (lf 3288653861)) (node (lf 1908873) (lf 1130531060154433562) (lf 1908873) (lf 1908873)) (node (lf 136905372803301) (lf 7969822183543728963604) (lf 136905372803301) (lf 136905372803301)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 3288653833) (lf 8265060181606887161914) (lf 3288653833) (lf 3288653833)) (node (lf 58829979639883) (lf 1130494776672829472) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 8781650059574266019860) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707908) (lf 9150359765465805717532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1400999) (lf 8412724220483030745172) (lf 1400999) (lf 1400999)) (node (lf 1531272257522516036) (lf 1103492971191943216) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 6789167522324991524902) (lf 2023651) (lf 2023651))) (node (node (lf 10805764233) (lf 8412535047308448284716) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 8855491123045232099428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 5682272789415183171592) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1040481)) (node (node (lf 8117414157133615890572) (lf 8265123228703135580212) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 1103503963892465676) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 8560262102494514708488) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 10920940896786177097736) (lf 8486511182484352008250) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 42336231399437) (lf 1103486373316771876) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 8191093043734633545754) (lf 15906726117) (lf 15906726117))) (node (node (lf 10134659219) (lf 819740902544556060) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1117009264277127252) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1103509464403476536) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 8560118003799113007142) (lf 8121147495) (lf 8121147495))) (node (node (lf 972865490509791368) (lf 954857687458938924) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 1103458883646619656) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 6125039683181291503624) (lf 14832853149) (lf 14832853149)) (lf 3227913)) (node (node (lf 1297089471455658000) (lf 9150639001836842729524) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 11953868503918561476612) (lf 1130504671472320532) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041039229092) (lf 8559955859918876213260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 7896161338824648720460) (lf 15771984035) (lf 15771984035)) (node (lf 8707854107422429315212) (lf 1130507971215212582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 8560081971703559094304) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537312403) (lf 8265105201110486532124) (lf 10537312403) (lf 10537312403)) (node (lf 1387139475112869908) (lf 1117010363788755030) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882133) (lf 1130514570432561222) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 8560118005998136262698) (lf 2039929) (lf 2039929))) (node (node (lf 102265051635858) (lf 9150638997438796218412) (lf 102265051635858) (lf 102265051635858)) (node (lf 12685107357) (lf 1103478674856214536) (lf 12685107357) (lf 12685107357)) (node (lf 105785658223678075989245982) (lf 7231871349203642138632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162391)) (node (node (lf 8338730055520019054755) (lf 918834387998048310) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 1103478675795738646) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 7969759128750899150860) (lf 135805324288199) (lf 135805324288199)) (lf 3342661))) (node (node (node (lf 24740152582149) (lf 1080987063388209159) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119232770189) (lf 1026932873683042380) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1130504672948715562) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 7969822192339821985828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230220957683957892) (lf 1035913684658733084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 8855464099248444571744) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 1130534362850115672) (lf 16711885015) (lf 16711885015)) (node (lf 2056381) (lf 8560181064089500958776) (lf 2056381) (lf 2056381))) (node (node (lf 121506840682651) (lf 837768495193604148) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564855) (lf 1103509461182251016) (lf 1564855) (lf 1564855)) (node (lf 15101304993) (lf 8560081958509419560968) (lf 15101304993) (lf 15101304993)) (lf 3211553)) (node (node (lf 1026915284114751620) (lf 9150593966940080570422) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777863) (lf 1130496975293464602) (lf 1777863) (lf 1777863)) (node (lf 8121032807) (lf 8781695091172493295628) (lf 8121032807) (lf 8121032807)) (lf 3539277)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 7046750217) (lf 8634031091878768312378) (lf 7046750217) (lf 7046750217)) (node (lf 99740291233317385855918090) (lf 1130507970812559392) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 7969687076654419230742) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647199) (lf 8264952078723155656732) (lf 647199) (lf 647199)) (node (lf 1958055) (lf 1008922873220038740) (lf 1958055) (lf 1958055)) (node (lf 117112149942421) (lf 1103503966308384816) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 7305703377987562766374) (lf 2056403) (lf 2056403))) (node (node (lf 14564139159) (lf 819749698637578284) (lf 14564139159) (lf 14564139159)) (node (lf 66524279136309) (lf 1080989263351119972) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 7010438362724686807048) (lf 121510733373595) (lf 121510733373595)) (lf 1729451534196801632)) (node (node (lf 6375612447) (lf 8412724202890844700724) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1103464382010146836) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 5903624713299868942348) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506477))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 9150611983537613340730) (lf 58827831861283) (lf 58827831861283)) (node (lf 182524098150412) (lf 1103500666968145956) (lf 182524098150412) (lf 182524098150412)) (node (lf 16175177933) (lf 7969786158045244817434) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 8412724221582542372950) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1130514569895690302) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 8191246172719034187814) (lf 8523800663) (lf 8523800663))) (node (node (lf 972878685320413320) (lf 8634058105779951190060) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1414162721943142426) (lf 1103464381204840456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 1843361) (lf 1116991672091082804) (lf 1843361) (lf 1843361)) (node (lf 14295802051) (lf 1130522263658627092) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 8560009903114404757516) (lf 1892455) (lf 1892455)) (lf 3473723))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 8265105227498765598796) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1103492970520854566) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 6789149506826970382372) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670547) (lf 8634058096983858167836) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996995749) (lf 1008926171754922074) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549304248486510676) (lf 1103509465343000646) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 66527500640313) (lf 7453313364872084783152) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119859250946194) (lf 1116987274044571692) (lf 119859250946194) (lf 119859250946194)) (node (lf 12685058221) (lf 1103486371437723656) (lf 12685058221) (lf 12685058221)) (node (lf 15034212570) (lf 8191102041038283653128) (lf 15034212570) (lf 15034212570)) (lf 3293463)) (node (node (lf 6778363941) (lf 954863185017077814) (lf 6778363941) (lf 6778363941)) (node (lf 12027736546106338197510) (lf 1130507970141470742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143297191) (lf 7231952416195958210572) (lf 131407143297191) (lf 131407143297191)) (lf 3260743))) (node (node (node (lf 80999653353768227677749252) (lf 1080990361923141643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1053954471447314508) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 1130514568553513002) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 7305793448880598712356) (lf 974931) (lf 974931))) (node (node (lf 10256777044238822162438) (lf 1080949680932519964) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 9150621011627589025888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885013) (lf 1103512766159634536) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 8560181070686570725444) (lf 1941725) (lf 1941725))) (node (node (lf 88521223348365) (lf 918833288486420532) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819341473) (lf 1103463281961631756) (lf 12819341473) (lf 12819341473)) (node (lf 6913040483) (lf 8191183105831576469512) (lf 6913040483) (lf 6913040483)) (lf 3211559)) (node (node (lf 1368103) (lf 8855464076158700388406) (lf 1368103) (lf 1368103)) (node (lf 1777861) (lf 1130507970409906202) (lf 1777861) (lf 1777861)) (node (lf 8121098345) (lf 6494001592850987663380) (lf 8121098345) (lf 8121098345)) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 3825508361) (lf 8043744288718243676218) (lf 3825508361) (lf 3825508361)) (node (lf 129207314784459) (lf 1130531060557086752) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 7010510428015306260502) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 9150395794262824747036) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 1026937271729553492) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406084) (lf 1103512762401538096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 8560081975002093977638) (lf 1728691) (lf 1728691))) (node (node (lf 12416360585) (lf 837764097147093036) (lf 12416360585) (lf 12416360585)) (node (lf 12416639157) (lf 1053968765098475622) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 8559964864919107715080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227907)) (node (node (lf 4228112407) (lf 1008905281033994292) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1103472078591655956) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425509) (lf 6493920523659648335884) (lf 128108474425509) (lf 128108474425509)) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 9150620990736868098106) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980237) (lf 1130534359360454692) (lf 13758980237) (lf 13758980237)) (node (lf 15906480301) (lf 8560145018799807512602) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 918820094346887196) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8855464093750886432854) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 1130531062570352702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 8560262118987189125158) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 8634085127377715462188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 1103469878763061256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 7453223270889304653832) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 11208532131) (lf 8486340043499488362550) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1130531059751780372) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 8191093036038052151308) (lf 57731273252903) (lf 57731273252903)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8412724216084984234060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974477) (lf 1103503965637296166) (lf 1974477) (lf 1974477)) (node (lf 131957436268774) (lf 8781397866791225835556) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14295474325) (lf 8855446047466539712540) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424759956) (lf 1035947769519194202) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 1130522267282505802) (lf 14564384981) (lf 14564384981)) (node (lf 1121531563521802424) (lf 8781478938181588418608) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 8412535051706494795828) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 1103490769484300296) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 6789167505832317108232) (lf 53332690018337) (lf 53332690018337)) (lf 3244315)) (node (node (lf 125905692565667) (lf 9150548930943806783542) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430036163) (lf 1103503964563554326) (lf 14430036163) (lf 14430036163)) (node (lf 9076843046387410583718) (lf 7453367388276404027404) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195211))) (node (node (node (lf 95118293049477) (lf 136347898544135) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 8265105231896812109908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 1130534359763107882) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8781532974780047196196) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 7896017206044386557996) (lf 14429642899) (lf 14429642899)) (node (lf 105015642841239) (lf 1053965466563592288) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843417) (lf 6124949611188743929864) (lf 1843417) (lf 1843417)) (node (lf 8523800671) (lf 8781560015069509140550) (lf 8523800671) (lf 8523800671))) (node (node (lf 121506840682637) (lf 9150539922645040398388) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685090993) (lf 1130493675819008012) (lf 12685090993) (lf 12685090993)) (node (lf 15772459235) (lf 7305793433487435923464) (lf 15772459235) (lf 15772459235)) (lf 3408169)) (node (node (lf 15503515811) (lf 8855473083357955145782) (lf 15503515811) (lf 15503515811)) (node (lf 15637979273) (lf 1130514567479771162) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803303) (lf 6789194534027151147028) (lf 136905372803303) (lf 136905372803303)) (lf 3227993)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 7046897713) (lf 8486484160886587736122) (lf 7046897713) (lf 7046897713)) (node (lf 128657491853515) (lf 1130496975964553252) (lf 128657491853515) (lf 128657491853515)) (node (lf 9224444023324234498218) (lf 8560145016600784257046) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1204243) (lf 8486322014807327686684) (lf 1204243) (lf 1204243)) (node (lf 1974449) (lf 9150639019429028773972) (lf 1974449) (lf 1974449)) (node (lf 9003002018649834291348) (lf 1103490772705525816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007253) (lf 7305739406784581795878) (lf 2007253) (lf 2007253))) (node (node (lf 14563942537) (lf 8265096202707324796972) (lf 14563942537) (lf 14563942537)) (node (lf 1515701) (lf 9150666053121420951658) (lf 1515701) (lf 1515701)) (node (lf 9224371956382669815962) (lf 7231817306008113594376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163)) (node (node (lf 1297054836638056464) (lf 8634112153373526245428) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235375299) (lf 1130496974890811412) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132901) (lf 7305577262904345001996) (lf 130307766132901) (lf 130307766132901)) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 1053944575842664506) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480325) (lf 1130500274633703462) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 6494001599448057430048) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801122309) (lf 8634031075386093895708) (lf 46732801122309) (lf 46732801122309)) (node (lf 6863008549520194945170) (lf 1035945570495938646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 1130514570298343492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 6789194546121779052586) (lf 16577781975) (lf 16577781975))) (node (node (lf 102814874558611) (lf 8634103141776224976940) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227823600260169882) (lf 1103473177297993736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 8781388844198808289288) (lf 69825364451415) (lf 69825364451415)) (lf 3326223)) (node (node (lf 12013854883) (lf 837769594705231926) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 1130493676490096662) (lf 14295801989) (lf 14295801989)) (node (lf 128108608643271) (lf 6789149493632830849036) (lf 128108608643271) (lf 128108608643271)) (lf 3547567))) (node (node (node (lf 221195) (lf 837769590141796359) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 9150593979034708475980) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 1103512761730449446) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 8560081973902582349860) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626117) (lf 9150611967044938924060) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 1080983765792981082) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930391) (lf 1130534361910591562) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056411) (lf 8191210153817619808312) (lf 2056411) (lf 2056411))) (node (node (lf 1279038238836817932) (lf 819754096684089396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1432213954964668446) (lf 1103500665089097736) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 15101321433) (lf 7305703361494888349704) (lf 15101321433) (lf 15101321433)) (lf 3473693)) (node (node (lf 125905692565637) (lf 981884782781349942) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200121538) (lf 1130534358420930582) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129454243941) (lf 8560199054298754662412) (lf 62129454243941) (lf 62129454243941)) (lf 3375437))) (node (node (node (lf 94568470126724) (lf 7822194192156302082076) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450155) (lf 963886876946251860) (lf 1450155) (lf 1450155)) (node (lf 1744981) (lf 1130507971886301232) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8781623046772594769956) (lf 2007267) (lf 2007267))) (node (node (lf 10805764245) (lf 9150395803058917769260) (lf 10805764245) (lf 10805764245)) (node (lf 7010591510958326464662) (lf 8634112179761805312100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 6124985639985762959368) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 8781695125257353756746) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117288054694580748428) (lf 8412679166894570913844) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 104466222612640) (lf 1103483073171226636) (lf 104466222612640) (lf 104466222612640)) (node (lf 15504007363) (lf 8560181037701221892104) (lf 15504007363) (lf 15504007363)) (lf 3195179)) (node (node (lf 3825524773) (lf 1053942376819408950) (lf 3825524773) (lf 3825524773)) (node (lf 1044953874094915720) (lf 1130534358689366042) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175145189) (lf 8191183112428646236180) (lf 16175145189) (lf 16175145189)) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 7046832167) (lf 8486421110491804434490) (lf 7046832167) (lf 7046832167)) (node (lf 58829979607107) (lf 1130496975696117792) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 8781695095570539806740) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253969) (lf 774704906270769180) (lf 253969) (lf 253969)) (node (lf 1564843) (lf 8634085149367948017748) (lf 1564843) (lf 1564843)) (node (lf 1531272257522515988) (lf 1130514568956166192) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 8560054953404329705510) (lf 2023635) (lf 2023635))) (node (node (lf 12416458903) (lf 8486322023603420708908) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 9150639028225121796196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 6051207670890045292552) (lf 122610379350219) (lf 122610379350219)) (lf 991345)) (node (node (lf 2214846491) (lf 8634058110177997701172) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1130525561656688652) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 8781695088973470040072) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3506539) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8855446063959214129210) (lf 1400875) (lf 1400875)) (node (lf 182524098199620) (lf 1103489671851704356) (lf 182524098199620) (lf 182524098199620)) (node (lf 15906726093) (lf 6789149501329412243482) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 8264979100320919928860) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 8412697199984778100822) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 1130531062167699512) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 8781478932684030279718) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320429716) (lf 9150548925446248644652) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 6493974564656153624584) (lf 15101305045) (lf 15101305045)) (lf 3260681)) (node (node (lf 1319069) (lf 1053941277307781172) (lf 1319069) (lf 1319069)) (node (lf 11953940561512599404548) (lf 1103486372243030036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003056068993060733092) (lf 8781316788803793485836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 15772115115) (lf 8265096220299510841420) (lf 15772115115) (lf 15772115115)) (node (lf 5302214727) (lf 1103489671985922086) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291535) (lf 7969822190140798730272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12147925139) (lf 8855401011470265925660) (lf 12147925139) (lf 12147925139)) (node (lf 11363446580124630417428) (lf 8412724223781565628506) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526963769431) (lf 1103500669249847366) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147481) (lf 8781478934883053535274) (lf 8121147481) (lf 8121147481))) (node (node (lf 119857237680274) (lf 1053936879261270060) (lf 119857237680274) (lf 119857237680274)) (node (lf 1548469) (lf 1130500272620437512) (lf 1548469) (lf 1548469)) (node (lf 123710025195735) (lf 7305658325498614562824) (lf 123710025195735) (lf 123710025195735)) (lf 3211543)) (node (node (lf 1351717) (lf 8265096208204882935862) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1130500273559961622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288167) (lf 8560081960708442816524) (lf 135805324288167) (lf 135805324288167)) (lf 3162439))) (node (node (node (lf 42333143965709) (lf 1117015860944044043) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 8855473095452583051340) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107586627) (lf 1130507971483648042) (lf 6107586627) (lf 6107586627)) (node (lf 16175177905) (lf 8191183121224739258404) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 9150638988642703196188) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 9150612004428334268512) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 1103509466953613406) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 8781541992974418231352) (lf 2007277) (lf 2007277))) (node (node (lf 86322065875085) (lf 8265060178308352278580) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325111) (lf 1130531058946473992) (lf 12819325111) (lf 12819325111)) (node (lf 15101272225) (lf 8781442887394336833544) (lf 15101272225) (lf 15101272225)) (lf 3244321)) (node (node (lf 1026919682161262724) (lf 1008906380545622070) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1908935) (lf 1130500273828397082) (lf 1908935) (lf 1908935)) (node (lf 66528037642341) (lf 8781343814799604269076) (lf 66528037642341) (lf 66528037642341)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 3825606693) (lf 8855392020763685584954) (lf 3825606693) (lf 3825606693)) (node (lf 99740291233317385788735498) (lf 1130512368859136032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 8559982887014198624278) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9961593097067841011718) (lf 8412526031313100505116) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1958079) (lf 8486529211176512684116) (lf 1958079) (lf 1958079)) (node (lf 121510599237829) (lf 1130525564072607792) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056371) (lf 7453277330577507614758) (lf 2056371) (lf 2056371))) (node (node (lf 10805747849) (lf 7822257251347178405932) (lf 10805747849) (lf 10805747849)) (node (lf 8120639543) (lf 1117018060370149476) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 7231799291609604079624) (lf 122610245066907) (lf 122610245066907)) (lf 3187075)) (node (node (lf 2080595991) (lf 8634085131775761973300) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1130485979774369812) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 6051198665889813790732) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 1026922978078392378) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980293) (lf 1103503965503078436) (lf 13758980293) (lf 13758980293)) (node (lf 16175177901) (lf 7010591495007622332442) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 837755301054070812) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 8855446079352376918102) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1103500668712976446) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 8560181054193896308774) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 9150566939844758159404) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1130485978969063432) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832803997) (lf 6493992579054663139336) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 1335331) (lf 8043618185729653817398) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 1103503964429336596) (lf 15369543875) (lf 15369543875)) (node (lf 57731273482311) (lf 6125057699778824273932) (lf 57731273482311) (lf 57731273482311)) (lf 3506491))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 8412679180088710447180) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130514568285077542) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 7969741127546529169444) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136283283) (lf 8412724189696705167388) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 1026940570264436826) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549304248956297302) (lf 1130531063107223622) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 13872496543862660726840) (lf 7969822198936891752496) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1286173) (lf 7822239241346715402292) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1130507969201946632) (lf 12685058205) (lf 12685058205)) (node (lf 15034212566) (lf 8560036922513145774088) (lf 15034212566) (lf 15034212566)) (lf 3326231)) (node (node (lf 6778429477) (lf 8265105215404137693238) (lf 6778429477) (lf 6778429477)) (node (lf 12027736550504384708614) (lf 1103490770423824406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266394310) (lf 7969822179145682452492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293511))) (node (node (node (lf 81000833945388945089052676) (lf 126452293746699) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 9150666036628746534988) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1130522265135022122) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 7453367401470543560740) (lf 974899) (lf 974899))) (node (node (lf 10256777044239291965446) (lf 1116978477951549468) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 1035951068054077536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777877) (lf 1130534363923857512) (lf 1777877) (lf 1777877)) (node (lf 1941693) (lf 8560262135479863541828) (lf 1941693) (lf 1941693))) (node (node (lf 103914654638229) (lf 7896161325630509187124) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819308721) (lf 1130484879725854732) (lf 12819308721) (lf 12819308721)) (node (lf 7181475939) (lf 8560117987306438590472) (lf 7181475939) (lf 7181475939)) (lf 3227943)) (node (node (lf 3691307043) (lf 9150611981338590085174) (lf 3691307043) (lf 3691307043)) (node (lf 1908933) (lf 1103489671180615706) (lf 1908933) (lf 1908933)) (node (lf 132506789404901) (lf 6789149498030877360148) (lf 132506789404901) (lf 132506789404901)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 7046897701) (lf 8265105217603160948794) (lf 7046897701) (lf 7046897701)) (node (lf 129207314768067) (lf 1130534359092019232) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 8191102048734865047574) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 810733703289798684) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660481040) (lf 8855473099850629562452) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406036) (lf 1130534360165761072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056518695862450) (lf 8781442903887011250214) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563844233) (lf 8265060173910305767468) (lf 14563844233) (lf 14563844233)) (node (lf 1515703) (lf 9150666050922397696102) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675162) (lf 6493947543058389352456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3252619)) (node (node (lf 6375596055) (lf 8855464075059188760628) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1130493676355878932) (lf 14161600707) (lf 14161600707)) (node (lf 130307497681061) (lf 6789068428839538032652) (lf 130307497681061) (lf 130307497681061)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 1035930177333149754) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 1103475378334548006) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855504637150434525356) (lf 6125057710773940551712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 7896161312436369653788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 9150611998930776129622) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1130534361105285182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 8560289140584953397286) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 8855446056262632734764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 1130491476527284232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 7969732104954111623176) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 11476967587) (lf 8633913996089433210934) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 1130534358286712852) (lf 14295867589) (lf 14295867589)) (node (lf 61029808136231) (lf 8560027917512914272268) (lf 61029808136231) (lf 61029808136231)) (lf 3277119))) (node (node (node (lf 1188959098322862084) (lf 3178881) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351106279510458404) (lf 8486511192379956658252) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16175079629) (lf 1130525563401519142) (lf 16175079629) (lf 16175079629)) (node (lf 1974385) (lf 6789167521225479897124) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 9150593952646429409308) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 9150639022727563657306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043093) (lf 1130525565817438282) (lf 136903762043093) (lf 136903762043093)) (node (lf 9187586568371679461560) (lf 8560181059691454447664) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888187405) (lf 8633895980591412068404) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432179320012849182) (lf 1130512367248523272) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 6510338081) (lf 7969759126551875895304) (lf 6510338081) (lf 6510338081)) (lf 3277083)) (node (node (lf 125906229436579) (lf 963870384271835190) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777987) (lf 1130525562327777302) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 8560172032700990390284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260747))) (node (node (node (lf 112710479093893) (lf 136347898544139) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 8412679184486756958292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 1103483075587145776) (lf 14430134419) (lf 14430134419)) (node (lf 1666396739890462770) (lf 8781541981979301953572) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429905047) (lf 8264952087519248678956) (lf 14429905047) (lf 14429905047)) (node (lf 105015642742935) (lf 9150666047623862812768) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 6493884492663606050824) (lf 16711950553) (lf 16711950553)) (node (lf 8523735135) (lf 8560289158177139441734) (lf 8523735135) (lf 8523735135))) (node (node (lf 103914386137229) (lf 954862085505450036) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685025441) (lf 1130494775330652172) (lf 12685025441) (lf 12685025441)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (lf 3457321)) (node (node (lf 15503646887) (lf 1035927978309894198) (lf 15503646887) (lf 15503646887)) (node (lf 1908953) (lf 1130525562596212762) (lf 1908953) (lf 1908953)) (node (lf 16175145191) (lf 8560081965106489327636) (lf 16175145191) (lf 16175145191)) (lf 3277145)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 7046832137) (lf 8634058113476532584506) (lf 7046832137) (lf 7046832137)) (node (lf 1053962173263995074) (lf 1103478676735262756) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9224435015574619766954) (lf 8560172038198548529174) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1543675923) (lf 8633895967397272535068) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1053958869493825620) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 1130514569493037112) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 7453313359374526644262) (lf 2007221) (lf 2007221))) (node (node (lf 14564139169) (lf 8412670155297269645356) (lf 14564139169) (lf 14564139169)) (node (lf 16711622837) (lf 1080992561886003306) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 7305604282303086018568) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 10625756950164884652048) (lf 8855473082258443518004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 1103478675661520916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 7453151215494289850380) (lf 128108474179749) (lf 128108474179749)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 9150666026733141884986) (lf 129204227498147) (lf 129204227498147)) (node (lf 13758931085) (lf 1103483074916057126) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574823) (lf 6789149504627947126816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182836931262867980292) (lf 8855392004271011168284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 1053959969005453398) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1103509465208782916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7453313361573549899818) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 9150611975841031946284) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548475) (lf 1130494775062216712) (lf 1548475) (lf 1548475)) (node (lf 105784551419033653416149022) (lf 6272640657369000624136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178773)) (node (node (lf 15235080355) (lf 8265060179407863906358) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 1103473178237517846) (lf 15369543813) (lf 15369543813)) (node (lf 128108608643239) (lf 7453232280287582666764) (lf 128108608643239) (lf 128108608643239)) (lf 3178821))) (node (node (node (lf 352267) (lf 1035945568885194763) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1008918475173527628) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1130534359494672422) (lf 5839167571) (lf 5839167571)) (node (lf 16175194345) (lf 8781442902787499622436) (lf 16175194345) (lf 16175194345))) (node (node (lf 117108525670533) (lf 1026906485403975708) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930775) (lf 1117012562812010586) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 1103503968992739416) (lf 15101272279) (lf 15101272279)) (node (lf 2056379) (lf 8781505964177399201848) (lf 2056379) (lf 2056379))) (node (node (lf 1279039888305586188) (lf 8264979113515059462196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732696719070832541726) (lf 1130522262853320712) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123710025179297) (lf 7453277314084833198088) (lf 123710025179297) (lf 123710025179297)) (lf 3490077)) (node (node (lf 125906229436549) (lf 8412724203990356328502) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630405) (lf 1130491477735243802) (lf 1630405) (lf 1630405)) (node (lf 66527500755045) (lf 8781559983183671934988) (lf 66527500755045) (lf 66527500755045)) (lf 3440973))) (node (node (node (lf 112160656171140) (lf 8264916049926136627228) (lf 112160656171140) (lf 112160656171140)) (node (lf 1450151) (lf 8855419056655101018196) (lf 1450151) (lf 1450151)) (node (lf 48933972369477) (lf 1103489672657010736) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007251) (lf 8781650068370359042084) (lf 2007251) (lf 2007251))) (node (node (lf 10134659209) (lf 810742499382820908) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 8855473108646722584676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 6493920521460625080328) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 14093884494345342271550) (lf 8781695136252470034526) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8117414157133615939732) (lf 8634040095779488186420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466222547104) (lf 1130507969470382092) (lf 104466222547104) (lf 104466222547104)) (node (lf 15504007331) (lf 8781541966586139164680) (lf 15504007331) (lf 15504007331)) (lf 3244331)) (node (node (lf 2617548809) (lf 9150666024534118629430) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 1103472079396962336) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 8781478922788425629716) (lf 16712016101) (lf 16712016101)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p35361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113c1028f9b8dba1b6c5ad8f3116ad1c5e3ab828b201e3fe480387171efa0dc45f18c05030e042c0808b3f173601340a88f9a8e2f0a2c8038ff90dba2f0438b8189032e402c602500780be40427fcc09b200e301238bc28b1782013c3ab900f011e1ccc39b870f0e2e1d8c3a4828718723fe41b88c049ff33fe402786dd0db603ac24f81a30aa6152c62b84a70a6e14ec6258ad91e6218246275011850e30e2807c6dd0db6112c227900d989e3cc4625500b9e2a315a804c04f011e3ea407850078132401608d8b3e9ff302740518ff8a0071b7424f84a70aa2315a800c2c31e9e0caa7ffc8510f513ff62d985b7199d3fee04c80951f8a2c9a7fccf6717c53fde36e86db1e62107421a8b829feb16c45884ff38136026459b4fe98dc21b6c34586830cd617447f48c149fe30a1c04d8099180e3fbe08d8b429fdb06240c78bde9fd71b8436d868b0d0619ac2e88bdb1fd319642d98b1096eb093c5ba49f98db627f44fc863f13e51e5e3cb82c29fcf313c2db8cc49fcb21343964fe39f8a2dda7f0c6dd0db62f8c5fa85b71e622fca7efc70114752b5e3808ad69fbb163c7c2c6771f0a20327edc6f715b13f66021807c9faf21343be4fd58e66212c3954fd3807201f27e8c6df0db628dc31e8a309f9f112c2278cc49f9b1c5c7e5c737011d3f2641e87ca9f8f01440298c4a9f8b1b7436d8f829f871b941c14fb98dba3ee27e0c05f1f7f0a1c6314fbd9eda302a7ddc18703122f9c7be8bc69f7312c42a84fb78dba1b6c225844f1f6b321c7988c829f673cc46654793809e1e4a7d8c09d01463d9c5f2471d8e3a023a7d7c6dd1e293eb602780e88f271e4c0474fab907a1d227d4c749107a1cda3c9c71b0e711c7639d82970e3a1e4a7d3c05d00be2f927d1c84b0e893dce0478f730e413e760d383829ecb3e843b147578eae3e7238dc71b0e9603a23abcf650eae1b9437082931eef0a1c1394f659eca053c7ca8bfd1f461d5c1348c970516317c102820316d632a408d8115182e05445db4f6d82c63e527b2cfa30eae09a464b8f6d16d63d9460b8371043632a27b6cf65182e1b743468683023632a41458c5f1eda04140d3811d035a2f74672854d05c233ac25c84a311313db67b28c1702360a2c3478683020a0c0a7b2c28b18be3e9c5b580511f461d5c1348c9701363ddc0cd826518ea017c36e8f93021606745ee87631eda1c3c3998745011e03ac7b8849f1ec93e9e7d187570516317c1348fa5840a325a7d1c75705023de27c6c84d0ea53de637286e11ec70a1c13b4757850e31d47c68281192e3d8c1288b8b049e30d4021807d02c62ff40a78f63050e31d47c68281192e09445c5824f186a010c03e80810dba1d5c21a8cdd09fa3de27d0c84b0f8d1d5e64b825117161d5c21a8cdc8faf213439a4757992e09445c5816d176e028402f84230dba3c5421f8ceb19863dc40c98389026e10243ab882d0fad3e7e3b1819e9f3b0a0464b4f9b833a023c7b987629f3303fc0bf4f8d9f1a3e4a7cbc28b06053e5636f86dd02913e4e3728f7e9f23010c37286e303c201f408a801b1ece05fa7c6c28718ea3d8c1408c97049e30d41288b8b008601f41458c5f063a010c0f0801b1ece3e34102811516d53e3e3a5882d0ee13e3637286e302fe046c1028b6a9f171d1442587209f131d947c3c84d0e813d8e7b1828b0502317c64b820303f632a461a831d03c53e1642888329f0710d420e4f6d813a028c7b64f818e3a1dca410c84f10413dfe14083829efb1b7c36e8f749ef706a42a64f799e2a33aa0f1c1e3002e07aa7bbc6df0dba061c0c48bdd17fa3dd6056814c9ee7212c3994f718dba1b6c22684491ed7334c7988cdc9ec70a2c1408c5f192e081c102820319de2dac65481211ec63daa7b7c019003e07827b6cf6717f93dae7b585ff0bfa3da67b4894c9ed71b8436e86db0d161a0c33d85a30da20ee41d78945125e246420f840319b93da638189489ecf1b7c36e814c9ecb15446754f638e0217f4383894a8f4f1a741db852d09291c7e38f87a69e9f3d3c3d441bf837a06fc34b4f6181ee0c0a7afc13102b13d764208f5b909e1e5a7acc69f05560b527abc6bb0d320c6436a4f559e4e00827a9c34501a63d4a3d0c8510f413d4e34c82ad06420b527a8c69d08d6136429780d5092d3d3e42887949e9b11842434f4b854607c41744837906e19da3adc75b0fd7210c3f54f49835a0e0a7a3c04703c91ebe401880b0f5d3d163f387fb90a21fea7a1c6990bea1b427a0c6990c021b4279fc6770ffe210c41b4f3d8eb61e6642187989e770d2c3794f3988be121279bc1b9036e0cea79ac337050e0cea256c4b1095a02da799c39508313cc61ca842094cf299c2ee85e714d1299e53785df14cd0cee36f833a9e5f12c42a447b390961eca796c3490de53cae3e685c5905a1d2a2dec5bd0b8a1a5a794c341055a0b4a793c1b903761a5a792c6db08413c8e36f8a428db313cc36c4f218d321b6278fc6db0dbe28f278ec0c7097b074c01044b7897a1a1c25b45658aca1bca78dc55b0de53c665ad84fd16c53c5e1ef84b69e270e3c7894f158ac21532789c42f08313c460ef81d700413c3e29886f2901f213c4074f0d8a521bca785c4030a093c2634886871e0f175414685ce9e0b3c1454484c5155d3c1626384c914f13c0e237847100413c0629b846509fd) (ReplayFast.packedGroup 6 0xdbc18486e50cf61a3c37082d704e6255c48482a50396400247dc6db06de0dc44fe8be7050e0a2c1478be50e2e06cc0fd88fb17c127ee36d81ef175a2c444fd4bad8db61c044fe4b118db627f433d86830daa13dc38289e08e3b1b9436e86df17da1c7457ec85506f9267618e89568e3b1b6c0f7832b93fa1c0419189fa83df0cac80d86e50cf61b7434786df03de19045f68c990f4a053405382d48c833e4c140828b0c822eb45f3464185021b9433d868f0e263d9c7b682d5003600547bc81e0852f1b9433d868f17c6310438982d50f4907be195901b063a26741b8836f050e0a2c14787170eae07bc47d8f7d1ece006c00a809d03c2093414b8c0b040a3fa41fd8b36852f1c5c02887570c821c747f9820516862cbc0c482968e3b3f047dd8c631f6e2d1c11880970e39190638b80510eae1b740908641178e3f047dd8c63191608c43bf883d0e9203ac24f84a30aa2323a320c207013619040c483fb1fd5190614b864091f71d5c37286e317be2f9c5f2809b040a2ccc47d803d052e0454126825102fe01f45b8499d863a0cac5f6899d18fa0de43fec6dd0dbe05340a486e50dc6006c00a80a70ffa07824cec6e50dba1b7c149837f10ab069c0a447fd84d2061238bc71718790cae372867b0d1e0cac18e82d28f53031c069814a8657406c19587a58cf61a0c36d8309061e0c2c4d286d509ee17ee382898e8be3213c3fe432ba0361abc154867b0d161b8436d870110aa0cac3d487ab10a2210c3ca87a505860ba40e7820103f607c42f88b07162616942f78703163917c633d86830db61c0c2f886d3196a0dbc64945f18be22bf42fd8b108be317d42f88b0490ab406c38086db134a1abc154868b0d061b6c381832b13461eac3d888430f7a1e9442a82eb05d2039c0f681f1202e267437f85f50c72174280bc6dd0db6261c341868d0a6a14f429c897f202e263a80dc2a90cf61a2c37086db20362c84354830f203a269c19587a90f56214442187950f4a0b0c17481c7039e07c45848b150b4a1c1c2f78b1ea03b0c74372867b0d1e407280dc6db0dba2b6415486e50cf61a3c34186df20360c2418586d5134e139427b82d5157e152c57a80c701a614dc0a58bf6a03b2fac38982d4a0371b6c372867b0d1e0cac3d488510f2a0c8c64c8beb0e260b541458281134e310463c81fb0585405e26e84b8a01b1cec0474bcb97963df45f547e9909e1fa2803c2a505893fee152832a92231b6c36f8911128e0d544844ff18e0e2c7a7f6c2a505853ec6656844b196d3e4636d86df04963c6600d8f66994f029c0a64c1d8e122bd260ac70113f5300636e86df014e059c0a54bf5887e02023a0c741109a1c8a5d8cbe50c122fd2045c28b0116080c10e821b18b60fec59f408b8516022c6208205040e2d2c1fd8ca6975b2f8c1018bea972f3c645994b93889a1124806492d8422306a389c0a71ecd022e045828f0e2d191e323871316de05445b8471382ae054c5c8464797262f7c0aa8b7281170a3c0454607859e0782045c08b0236181c04588fb1ece007436e8f7d0c8e1d5c14386db0e2618242108c1103122f42323c08b0c0e1b7436d86df125a24440fd81330c8e23ee08d810b10b1191e36f86db12220c241a986e50cf61a3c7b3801b002a029c32382d711f61c6e15290008c8f0c740f0408b8c0e022c02882870dba1b6c36f8647125a24441028207167604cc5a18b67166606cc7b382310036005400e809d014e1dfc0f28f25165620f42cf8b5b0e2a2d4c1c480350025191e3038757050e0dc4389871b0c8d21667f68bb9030e2eea38dc60706e23df45d6818717611c4e603818703122f947be8bc28c8f182410286dd0db62cbc5ad818f08422ccc00e8f668c0f1d5c02882870e1e181c60082050e26046c0888b2f16862cac02f81b3013e03a43a5882d0f02191c1188ffb1fe11c4e10382050eae07b41438c150e362d0c80b87128e3707ec1038c151802181c3ab870f00a20a1c08a8859183a2ef45cb805f0366027c38d864690b330041438fb100be016c42c8b79062a3e427d8c207182a30043ab870f00a20a1c8038bc31f6203a43a5882d0e72023c225844f2029401e1038c150c0e401c3ab464780a21ce43b8808f0c8e07ca803c1b3052d30567f9809b07f63052600c6070eae0c741b8828703f6081410381ef18020a5c5a1864187f631ca14bc05100be0a5c31e86410f2308c438ec08f0fae1df214bc05f00a21c7414b86450f2208c43bdc84b0ef5300604a8ff301362dcc7c88c008c0f1d5c0f6830906a61a2c34186db0dbe24544a381fb040e0c5c48681f105520c8c18e8943129a23fc2e882c30f3e1e543de8851102e1ea419487070c0e163c4a585ef12812dd68038b7516f140662ae84baa02f112c2278f9a8e2701443ab805f011e1cd4389877d03661b7436d868b0d0608c43048b5b1f363cc42db85d9128618f438e50158dba1b6c6368f3118d5404e36e86db083a3fdc211802500dd40460d985b703e51dbe41e876ea017026404a8b269fe302647f8860916b52cee0fd82051675401e12a825118391c3e1b882870e1e042c7f9470f9efa3e9c3874ff98ece1c9641e87248e1f3df4387810b175b0814599470f821604040868ff90e1e1d8c5d68bb1840a2cda5d6c6dd033a068c0a88553175a15342aa8bb09ff30144399808f0896)) (q (ReplayFast.packedGroup 6 0x4074012904b00dd1cee27e873b195a0a2c140906c8e7713f439d8c6d20f233747b8819300ba013419386fd193e09fc6438099011e1ce4813c82d0f6e0d6a64fd07909fa337437e873b18da0c9c7b8819300ba01346279027011e025c608906905ca0b7464f506986a61a3c34186df137a0c1c08382fea04f064c39c882d0f6e409a39dd0791ee201740c9804d09fa09f46438099050a313c66e8287195a1bf432d85b31fce0f9c66d465b811e1cec404882f0cb6192a82bc09920d1327e82b8107193d41e683c8283051a323c83dc20518ad41e6146828309fa064c02e86dd0db641bc798841d1f8a10841c2907508aa1b6c32a85ad1f9a41de625902f840a320a7e6c04d089a3f348175075813202445bd502f809a40ba839cc6320e3081461c506f851a0a0c836cc8720d7081462750698502321a833c49f01d5419667584a717b9418e7e28b86a06f32c45bf84fd206d40766388b7909fa4072830cfdb1959417e5e68bd120bb40f4822505b809a41660028056a05b1ce4416880718ce31ac6038c7118ea1bf42a085552059300637e8c008e7b1cf4047503f864e1b6c36f903ea0af2f5c27e8bd0a0ab2f742258bd0a0a740542258c749ed71b7436d8f6aa0a31b7436d8cab19623cc427e8caca09f405427e8c70a09b000c02b4fd5894e03aa57ecfa70dba1b7c7ea8a210276028c57e4fd59faa0c9c5e18c710dfa129c2a2504b88461072824c04d01d5411e3898bb197622ff2822c609081d405e80b8bf0a087127c820c0a301d540fe30486f9147940f6193800f002204ec2038234a0773cc466b4fcf9f9e334c2238cdca0731ccc04750379f8a32b281acc930b82320a819cf31195540c67e28b8a9f673ecc66b502f8f960f32816c3e518dd40ae36e8c6718da1bf427e8ad4a05316dc1e650278dfa0c9c1ad50258c12287a7edc6091fb53fae7f5808e906b213c41a8676a047127c2a9854aa04331d45f58c34a03f013402b501d9f8a31b2600c60919ad2e6e012802716ee30045cd501b809a405e015805697271b7436d8b929ee311447b850018cd233a27f5c739105a1eda7f4cc7d05ca2f1a7efcfab0ea91f5e009808f0fae1c423c1c8090f053f567ea8bfc97d706dc5f54fd5864e31d23e1c83d0f853f060db82769f7709f461c47d18f761f427aecf5d1fd93c7e7ea808e9917010c1328c1d836e078260ac735011d2fee631832718f92fae36d86df04be092a5e5c70116192ef6026809100da015c5d6c7250e5d2e9623285370a012e4629b8ae8971f017c1174797909e1e5a58acf67014e0612389c32b0e26215636e86df10a92c4637089d384f609f413c471383de0cac02a83171efa1c4c0914987809a025c0c4819d01d2255e7d5876692230fa425d47a98dba1542195c1ef06ca07bc347868306560c5c180432b86561ea45c8432b83de0c5c19548cd840e0fec5fd432b83de1b945f5832b062224444ab83830dca1b8c05c81ef06562fac188891112ae05fc1608be10dba1b6c4c384e509ee152c5fb897f0c8e23a4466853911a5261e37286e302fe1b6c473864712ff09a47ec495797d61a3c341811d02122ccc180821b05022f9a488c0b90dca1b8c33d86830db61a3424b86d5153a02ec473871d834e05fa195c0b90d1e1b9433d82d50db60cac4d286418e02269a195c6dd0db6261c4d3867b0d061b5427284f712fe152c29e8bf6852f2f8c1028be683df1b94488819b0dc61904195817f0db60a5c0f7895706aa23a436e8ad917220d4c1be867b0d1a0c744d380bb153e125c27584d915ea152c38e853717ed0cae0f782970c8224444e9819b06552bf65eb86fd17b9274e7be89d306aa1b941a9819b06fe0df436d827f178207c458a8afd063a1ff257ec6e50cf61a3c36d82d7177a269c0e78201161217cc5ed49d386aa1b941a9819b06fe0df4172827f03361b6c18e8323134e1ff45908c1b0396251c14f8ff0933b1e6c3bbc8310eed24460f783530dca255c488837f17be3df45dd82e504fe3012488c64103de1b94370899d17223df47b68b8f16de0b7c1728ba517360de41428ba112222e724cec6dd0dbe21544ce491184ee0944488499d852e07bc1aa864113a626724fdcc1d1641274e371867b0db61a340d388e9063a047c4d3849701762a7a4cec6e50cf61a3c36d82d517d60c2c4d349618d061a3425f81090969255e36e86db0dbe27f44ed832b034e06b40a489e10a723c545fb4909802a00e447dc18502950cae37281ef06a60df436d832a8c831c4c320471d8db6274c1aa8abe8c8307bc1a986e50c820dec088837e8c8307bc1a98641166623ec104871c91f707bc1a987a917722fac19186db11f630544fe48fb83de0b9438ec27f17c51906372810f022a0df214bc1ef06a60a5c38e8bb90c821ea637281010f4b03f41be471d8e26190636f86db0dca19ec347864112c20c7416a4641852e1b6c36f89b71e3e0c2c3d48bca852f1b6c36f89b71e3e07bc1a982df0f521b9436e86df15fa2faa0f7c6db0dbe07bc78f89b70e3a1e9414b88fb19310a5e36d81ef0dbe1c744db8f1f0f4a0a2c14089090c820a5c63c81fb184524260f788fb8db61b7c78f87a986463f7a38ec6e50cf61a3c18e82d305aa1c743208bec8e3b1b7c36e87a883df1b6c0f789fb06121c740e3871b13391c7638e81ef13f623ec14387130db6) (q (ReplayFast.packedGroup 6 0xa3c606cf1518193e9613f898700e6017402682831436113c5b987cb107a1cdc04781871f5e0a046064b73889e0f2436e8551093e01345b9838507163c947f383d09e4b1b747924b73889e3e92519c6df1fa228ca4c3c0730dba1a3c34186db0dbe0d4c4c3809701320244810901d064e2dcc13f8ff71e2a30446078c051f720a0c1838bbb182e0b9430489b696e701cc4c3809701222dcc04c9021203a0c9c13f8fc520512dce36e8f1516e540a61e486dd0d161a0c36d86df0506176478a8c11182e30143048b7aa0431b7478a8c0aa03b1b7478a827d180d3f3613e8c74930f261c36e86db1f9a01ca4c3c19100e6013436e901d0aa2153424f85532042261c6628fb917a2028c075874510961d8c78a81a31821261e0398987203a408436e854d0aa60c9c0c8844b080a40a41469043a06a1d1478a884b182e1d8c0d150298db61b7c1a9868f0d06410c1418fcf2052317c7dc82e5060e26da825c1ad06fd410e1a990378dca1b74818cf1506fd40861e4844720de3f3a80ec987032201cc02e804d0dba023c39b883d0e924074818903f198a3ee48108bd0a063407402e8191009a023c39b883d0e9201cc81a828d206140d636e8551093e01348209028a0631b74039854d0aa2127c02e8191009a023c39b883d0e921b6c813835f20520a0c81784590ca940be102820d206940a66698fb917b90d7e0c8805d06bd40764c3805d032201340478737107a1f2c03986dd203a40fc2a8849f07960f441c385b1197a0fbc66d501da05240741468cdca05340a480e906ca05340741418cdca03b261c02e8191009a023c39b883d0f961cd4426877d0ea601cc81e8fa4930f01cc4c38fe38dba1b6c7e6c54d196f114c20e49878c8e261c65b844f0896414c142900f040a09f46434cb7832201cc02e804d0dba023c39b883d0f961d2465b828518da3f346358fb920422f0a65bc98700e63f8c13e8cb700e6064402e804d011e1cdc41e8749203a409e02686dd18963ee45e09021a086154280ec04d011e1cdc41e874906a61b742a8849f205e3ee41029013809a3fa40778bc6996f0644836805d009a023c39b883d0f961b741c58cb69fc701740c8804d011e1cdc41e87cb0dba31b461c901318d63ee47f18bc2a027013436e838b0b6e400663483d2930f01cc32383530dba1a3c34186db0dbe31d466e828518be40047e784051f720c1c5ee8f1501460b9460b89b70262261a800cc75050a317c0c8805d009a1b740478737107a1f2c7e68cd31f722f747f1c55101460b9424f90089f9b0e2c7d2c04d0dba32de1e58c69893e154239dcc75050a317c0ff90208c8f0a34141828920e50d7e05182e5201101ce83c80730e76191c5c38cb106be31a25c3ccb700ba06445c34cb78122418a5c3cceb0db61b747988ccb089e0134047873310961cac65b8c8f1f8a196c5c34a398c8628e265bc6db0dba3cc46758ccb089e0134047873310961c8439b883d0f9609fc6758ccb089e013462b85b720b20f32323c07318e20a14323473ba0f201cc6758cd70e7602646478281196209f46388609064e09fc36d86df147a02646478ceb18ae327c65b863f0b66400451c4cb78d161a0c36d86df14620f9c2e84c9f98ae33ac34586830db61b7c66585d916f716dc518473b80e6335c39d8cb116f631a61458c5696f701cc1afc28106bd1cee83c807319d61cec142903f18e11cee83c807319d6112c02e8191009a023c39a884d0efa315c39d8c710c120c9c0d982348e7701cc323cc5704fa0d7e1028c8e80e741e439d807306be191c5bd8091051640da5bdc07320f21cec1af86471ee2064c02e804d0dba1b6c047873310961cac5bd828b18fa196c81b4b7b84fe0d7a323c19300ba0c9c13f864704fe3dc4026808f16f61ce437e902696f73dc4026808f0e66212c3958c970dba1b6c818865b84a2412c827435f80e61cec83c835f0cb6024481b82810c8d196e83c873b00e60d7c50d86dd0db610841c28f311ee2064c02e804d011e1cdc41e87cb0cb60a0483b8fcd0b6e30f438b821b1881196e83c8a1b009a41448148c4486bf1b7436d8421070a1a0c798868b0bb2089c7b8819300ba013436f8353064e0a441af808f01223fdc81886fd146e16dc7f1435f8d061a2c2ec81930db61b7c39c882d0f6e196c37e835f146e28f431d8a4103e2312c2d8866918b5196e39c882d0f6e1cdc41e87cb0d061a2c2ec8f71009a317c669865b0a7a0f2a32dc6df146e07c41af407380e6196c142828b18cd196e039865b050e09f46228b75840a31f250dc757196d196e0398c67050241ca039c73b20f23dc40c9805d009a1b9436e86e10db610742108423003e00641c2838f00e60a1413f8c6918c600ac04c901d011e018c399827710961cac3df8071074e2dd42c381e480e71cec36e86db0842007c36f8c9f04fa092c03986479f8a41d2039c24d20f21a0c36d86dd0e763cc434585d9083a3dc40c9812f0dca1b8c36f868d1f4a1bf47e28073147a28dc31d8a4108ae28ac29b8a1b097e12d408481030302191c457407380ba0134047873310961cac36d86dd083a108c098807320262ddc5bd85b70cb53e967d28c5e993f41e463a8c9f01224072827c02500e1327e37e90791ee201740c9804d011e1ccc425872b0d061b6c36e873b1e621a2c2ec86df209e30e42db8a370262) (ReplayFast.packedGroup 6 0x306c02e804d1256023c39a884d0faa1ccc425872b00e61b7436d8b8314362b4c6568fc50cb62dfa5c1c54517f6306c02e804d12562dcc142808f0e6e20f43e58735109a1f543be875300e61b7436d86df064e287c510813b0272003c00680a1029e08bc1268251049e2bf4600864320022e0a57ecbb7171630d4023807c8a8b2fec60d805d009a24ac2a08b73050a023c39c882d100e1cdc41e874900e61b743708c7518ce315c57e8c6b0a8a15445c386fd07ce19ac639865915b9151663a8073093e2f6c2a28b8698af086c6324afd96e60a146338bfb183601740268541011e1ce441688070e6a21343a98073025e1b9436e837f1e2a041c57e4bfb851a2dce4958cb716e6306c02e804d17f6023c39b883d0e92150403986e11ed6317c62590271f26315a629c07d17152dce4958cb700e62fec341868b0792176460d805d009a023c39c882d100e1cdc41e87cb0dba3dac62f8b7318a6315a7b5c20512552fee60d8bfa996f08146224c1b8322061c60689da97f72fec495807300ba01340478735109a1d4c3be8205188a0c9c09d8139001a053c117824d04a2093c5bb8fd918352fee495828920e124ae2a080730dba1b6c5fd8cb7192e0a2c61e892b19962b5e1438c630c122b641048c7906462b5a495c28b187a325c37286dd0d161a0c37086db0dbe0f242db85d915a228747df82270c1208ac643892b1f8a09da65bc28f17f71504039805d009a31f40c88f6b192e023c39a8737109a20f43a9877d0faa1d245fd8c83199632dc142905d18c532de63e8c97032201cc3708c3d196e323c7c9c6fd1f263ed61f3866a9f271b7436d8ad90d161a0c56e863b07ce174456a4bfb8a8231f40c8805d009a3dac0478737107a1f2c0398bfb192e2dcc6374bfb850a2fea7b5c54118fa06441448bfb97f6318a674c32705ca26ba665c6dd0db63ed238bc21b040a1c5c6204cb78dba1544258849f202520d641a881a98df0f24341868b0bb21b7463e8c3d192e323c37e85b715a92fee02e804d0a82023c39a884d0ea61ccc4258721044e01cc5fd8ce89857323c2538bc6981f31f46008c968a8309fc2a04c018dba1b7c19386fd14412f6e24f804d18d612c48208bc2970f1b7436d86df199631c46758f31064e409466b4b8380e601746758c71170e335c569c38b2089276e0c881931961150614080730dba1b6c2a089db05063ec439d903293b71504039805d009a1b744ed8cb1181a061c14185510e76127c0478cab0e6e3ee441e8bcd0e923e4a4edc54100e61b7436d828314361cec6558f31195a09f45ed473b9436311436e868b0d061b6c36f83c90b6e17645688a1d15aa18f413e8ad318ce0a6c115892a8a8301cc36e868f0d061b6c0c885410e76153414185531706261c7988fb9060e4154600900f05ca277432289da98031b7482149878dba153436d898697071b742a686db0792261e65b8fce8e771b7436d82831ee233ac227844b207630122a0c19100ba01342a08283011e1cdc41e87cb0e921cec5b990270a82064402e804d0506023c39b883d0f961d2439d8b730e66212c3b186dd0a9a154c2a8849f06be3c544c38fb903462eea4c3cc0f033e07fc0a78153185625fc5c1473b8dba154424f804d130e40d22a0c0730dba1b7c141854118ae317c37e8a21064e3eea2a0c19100ba0134141808f0e7220b44038735109a1f54399884b0e4201cc36e86db0dbe40a41e48f310e7615041938a1f180228822a0c3c9209a150413e90148a83064403986fd0a8a150413e855300e6017436e868320b6102421183e508b631bc7a084c715bd1cee0c8805d009a023c39a884d0faa1df43a980730e763dac19381b3207a102409c822f084601ac0a7824d01062e2a814c0730dba1a2c34186df0bb2301481485b7143a2b5419390518dfa413613e8c7098a71bf42a28ad5094216c462983f718b540a603986dd0dbe33ac39d8fdb864e1bec5104fc38f923ebe42687d499d3413409d4c058dba1b7c6658cd30dfa2884193827d18d52f6e7ed8c668a8b1bf42a2498787920f2c1e8838507163c947f38cdc90b309f4633470f8e1e16d462b84a717811c3e67484a717b501ce03989870e1e025c04c8c0d05024082387c70f05161c3c60289870dba1b6c6558f31051a3ec47d7470f980a1b74039854d0aa2127c09790290c7241448298f150aba1c3c7dc88591f861c5c82c82051f6d416602e804d011e1cdc41e8749040a2f1c7c9c0a320911c3e341868d1896303c64184bb030e1c3c7c95053850241468148639180a261c36e86db19563ebc7988fb0a053261c50d9029051e286a814c073130e1b742a8854d180a154c24f805d0db631146558c0d1e623ee41448187195a2f346338faf080a028c0d990490e8a1d2c425882d0ec61e040cf813104693f4626f84ba9f5f301403986dd0aa2127c4c3805d009a32ac7dc8bcd0146063c7d4c08f1f5203aa602c0730dba154424f898700ba0134602828d14360a2c2278c0d030e3e9604787330e6e212c41e87210f96015c00283ca980b3e944c3807300ba013436e8faf1436113c5b987cb107a1cdc047818720423c541028c04981b1b746064faf9f5e111c03986dd0a9a261c36d828f196e32b27d7cfa500e61b742a8849f00ba01347d7808f0e6e20f43e583cb070a0e2c792906c9f5f261c03986dd030e)))) (q (q (ReplayFast.packedGroup 6 0x53404e8f7d00e61c4c026806110b2023c39b883d0e92419c2a847d595aa1b7436f814d013a3df41e48fcf00e61c4c02687d500c2023c39b883d0e92216442f860920ca03aa42fc04d1faa31c242cc96117b91f560268c6d17a2335c02f84a71f511d166438c630c12325a323c3c901da0b8c7be8a2101da0b8c36e86831efa0f2434687710b8203b41718f7d142a1b7436f814d013a0f247e7804d0e8a023c39b883d0e9221642e080ed05c63df436e86df029a027450a83c91f9e081432347458d1a1a0c1e484bf0d1617640308cdd17a2335c7f384a710bd191e6438fe9178e30ac03090088b830a3407680730dba0b8c7be85c1032a062c09c8f15177517062e080ed206d1706076874505c63df436e86df029a00743238c3d18961f542e0821f18b5191e076874505c63df450a86dd0dbe053404e801d040a191a3eac6830d1a0f741f284b88c8f03b46438c831fd22f1c3238061201240bc24f83dc8e8b0a341e487451efa28840768a1505121f548364a2180e61b74341868d032a062c09c8bbb0aa215342af84ba942b025c04c8fbd20e91f561c5844700c21b7436f814d013a3df4026808f0e6a1cdc426883d0e221d2483987d510b32f0480180ea8fab1b7436f814d014e027402681b30026009c1028ba08ee315447e8854c8e8b0a3407682e380e60a5a076c0730e261b7436d86df050603b45f68a1b029a007417186090e2f108465642e390b203b613f80730dba1b6c36f82e301da3cc41f0c42117e600740a640ed85c60a0c0398713009a1b7434786830dbe2b5c7be8f95029a0c1c0a7809d014e09f438b8551093e1f1c3ea8609189e33145e88bab036612a4172802719aa03b43a2874b109620b439f8771018207cc24185b3197a0f8466d47d59efa31b45e1819508c51f1e36e855117ba2edc62f8cd3032a009c2548a1519ca1d14425873f0182120c1068cc307c233ba38bc27d0dba1b7c0a6809d1efa01cc389804d02720b9c23190150e2e313c5e881b30dfa0b944de80e904561d2c486882d05361dc4500863b03e5118e36e86df029a02747be80730e260134030844b0c1230e45e182e501d21d2c4168739011e025c0488c071eda2de2173c07302721b7436f814d013a3df40268c7519d6285402f8f710e9620b439c87d5011d0b8e1418073009a1b7436d8a210aa2127c57e83ff083a1084211801d070a0e3c7b38bf117fa2f8c7f0802b089e0f4c3e387c90f9e212c42688090f7e1c443b983a7074a09f403987130ade01347d38be503664044009820d03fe0b9c17184631fb92bf636e8a210aa215341e482830d061a3457e8f7d1fa12bf60398be315aa2fac0ff8be094431a0c141868b07921764039804d0dba1b6c09c8a2107fe108400e83851ece2ff45fb8fe1089e1bf41e6886f0f9620f439b808f01223f145b84a218d060a0c34583c90bb201cc389868f0d1a3f3c56b8f7d060e12fc13e854100be2bf43048fe719ae2f4437e8a2095fb1b7436f814d013a3df4039813917ba419462f82e520121f5604b80910fa92b5e13e8ad580e6411a568c05f201128862538abc8a831a0c34583c90bb231c43a98540942b01345ee892b18bd261e0ca8bdd17a225863048bc292570b9407447d5982e3db45c5475398ea16dc61c454198ea30e45e186fd05ca27da206cfa10e4104e60ca819917ae3df45fb40738dba1b6c0398139013210342a090751f8a415c147875705162b5c61e45418502103609c8099012e01cc20685410ea640846078c8e8ea709fc2a080730272024420680970dba1b6c3a98c0d16fe286c6588fc520c11df66228a1b0dba1a2c34186db0bb232ac2db8ad08ea7150411380730272103404b86dd0db61b7c1938a1f0ea60f24798877d180218245c38f1518211df636e81390dbe01cc2a08327012e10345108c171e2a1bec67547538dbe1b740398541064e103434586830bb2287420686dd00e61b6c36f8a1f1442190c62f8139012e305c3478683041207c465489af020e0c1a2a0c0730272026420680970ea640846318285187a31bc2a0475390b209fc09c8fbb012e40742068fcd00e61914602827d041a0f9c63946458dba1a2c34183c90b6e17648288ad4881b04e404c8283051a30f42068541990604e404c820d07ce324a206c283027202642068c7d064e0a3461e83c90272026404b8c0b204201cc36e86df041231e44b081071856285209cc541027219143a9875705161514102900e8ea70a3c3224647990e112464746458272150403986e50dba1b6c36f86470ea63dc43be8327143e2884322903119d51df609c87531ee21b7436d8fb119623cc44c34753851a150437286dd20621df483d87528efb04e43a9820517251d4e2a081390dca1b743a98ccb089240c4647475382721504223844d190e3f8c64746478272150437286dd0c8e3dc42a2865b089e112c81887178dba1b6c7d9465b98ea0a141028c5e8a8b3edc64b440d8512318a09cc541125604e4206828b0e2d10361478139925601cc02e804d0dba1b6c60d8b73050a023c39a884d0ea61df43ea8bfb0a8a196c09c8a1b19563cc46568609208a10340078011084604dc118814f049a09440418b7e8273306c02e86dd0db61b7c1938a1f027604e400680a10146053c117824d04a2093c7fb8afd20be30043048b871f72331232dc54517f6) (ReplayFast.packedGroup 6 0xb8e31e82e28a8b1b94371854483d70a5c08a867b0d161b8401e83fb07e2168c18e86e50dc61b7436f81e703d6006c13488fa8a8b06147ca44a985ca30e43048c5e880f1a2c34185d50d1a12fc19580e90e9220f43da83570456241c48089050e1e1784667435f93861c044e2432b809e01445e04297825e07bc02b8b5b05062dac304827d168501960328285052e0a341954297852e019413f82850a890a5e2548297080e0d7a14bc4a900ca0a1414680570dba2dac78a82968a8b32b4633828d1436182450d8c7d00ae2d3c34586830dc21b6c1fd83e90cd632d42e78cab0cb23fd2254c6e5080e0dfa231c1b503c9101e13f806481db0f6425d406580ca03b45f18be700ae233459940ed81da01946228057169e31f410383fb196903b636e84071e2a03b2171c6db0dbe0b8c1aa8a3914650b8e4fa864313f10a5e02b8b43172e30045b140ed880e019402b86e506f603b408d8b5a81db0194372837b080e0b8c02b80ed200a118c25480510a8a046c14b831319162cea2a2c44b0952064402e811b00ae2d8c80586fd011e1ce441687b706ba0b6c14bc107052d12a602b811b168d118e02b811b16d510163b1819c85c70a24076c06500ae1b940768b5b08c61012076c065080e0b8c1af80ec88c7046c1bd40ed8dba3c5402b80ed16c50b8e17180571fdd101e03284058dca0dfa1f0c739011d0d7e08d82e38dca0dea14bc0570dba2cfc5978b6b172e2d8c172846280cb09f403241338e0e2b72039cf1f00e1019634586830db61b7c0328283065606440c789db195a31146338a1b179a3ee430485d919561df42db8133146101967d3805700e60a0c19583e1052e01941f48b4e80cb1a3c34183070dba1b6c36f832700ca313c5e88cdd00a206cc05182e5137a26dc37e864319ae07cc2a88773093e20243a680f080cb1a3c341830700c908be1728c5e80cb019417182e5207e2f72032c3270dba1b6c36f885d135e26dc20284fd10b2182420380a318be33ac0d98551093e0d7c078874b0e9220b441e87190f021d54009822f026a008c032824d029e314a14bc3e105060cac347868300e60c1c02b868b0db61a342ec8297169e32b46228cab14362f342db86090efa27cc27e82e11962326409084bb0f510a5e34182830d1617641f0832b0d1e01cc18386df064e0a5c6278bd119ba3f9c17289b4852f0f84141832b00e60a5c36e86830d1a1dc2171d03f18bd0a5e171829687c30a0c347868300e60c1c02b8b4318ce30e45e182e507d20f82231c6fd13b90f8663a868b0d0631ac2ec87530df227da14bc68f0d060c1c02b86dd0dbe2cfc5978b4f172e33a2039c07305060cac1f083e9052d0f8614b81050d061a2c2ec82970dca1b8c36d86df07c232b46228cab14361cec2db8609146204c47cc88e087c31a0c34585d9064e0f846278cc519ba16dc14e8a3287c30c9c341868b0bb21b7436d86df05c615341fd83e10c1228c47fe8c4b0b62316a1f0c6830d16176436e86db0dbe317c6698cef0b6a2874518840308a6281a171c3270db61b7c1718609147a1bf464f42e38d061a2c2ec8cd319d613f41fd82e286572ec419542e38dba1b7c1938c01143a317c2da8cee852f015c36e868b0d061b6c36f8b3f169e2d6c5b583270c12287c5cb8fb90bb22dec5ab40ed89fa015c36e86df1fb62d3a039c05716860414636828318ea112c61c805100ae2d0c5f28fa70dca1b8c36e868b0d06301c039808f01262de401c83fb07d217447fe902b18e215342298f9900fd01ce63a844b1872014436e8737107a1f2c0398fb90aa231ac24f838b0ea60f4a039cc75089630e46338c7109fa1914816405780ae0a2c03986dd0db61b7c23180ed05c501ce02b828b00e61c4c0768057050e0a3c3a2875720e6182483540ed8502015e03986dd0db61b7c02b8bed029a007438b807300ae1c4c0768c45050a319c304828d143503b60768b7500af03b403986dd0db6015c7988297050a0a341f0818b027215345108f7d0ac22f7a1f0c6db0dba3cc403986df07c21b6c36e86df0952118c039804d0dba2f9c5dc8fa717fa0264227808f0e6e20f43e58f25070a0f2c24f84a70aa22fda254c073009a3df45f38fa717fa0264227808f0e66212c3908f25071e405a14bc0ed052e015a231c14d05cf0074210429780e63c9400e8f67052d015e03987130b820b9c1428ad51efa261c2e082e7050a2b5436e86df029a029c0768a151efa191c026805500ae33145d58c6d004e017c254808f1ee2118c66b44a9809a258202bc5c105ce0a1456a86dd0dbe053405380ed142a3df4026805500c2015c0478fcf0892112c67584638aa23c54254812480af01cc3898285009a1ccc425872108c6182402b8b9c88c71ccc4258721009a2edc02bc02700ad0b9e07680730dba0b8c7be8f9505ce06540c581391ef62eea173c0ed0c8e0b9c8358cca85cf1704076864705c60b9c11384630a8a112c32d44639f22093403086dd0dbe053404e8f95029e28547be804d011e1ccc39b884b107a1cac3a48463040a2e6c0368b7704ca24b2231c04d178e24ac61e42e78dba1b7c0a680a7013a3e540a78f7d08c61f1c17346478b8203b403987130c8e0a1456a8f7d142a261c56a86dd0dbe053405383c91f9e01343ea885f18da2eac02f8027011e2586399884b0e42015a42fc6dd0dbe)) (q (ReplayFast.packedGroup 6 0x2f76235849697b70d1c3794bd7868e0b525e8cf4f200d2f3636080f706012f1e2ba861a978706ac1be4bc18a4a2ee25dec8090fb92eee36080f709b212e25dcc1410a2d2ede2bc8020976315e42bb8020975711b428a4ba186861bca5cec0d5092d1eb632387ac97371d7c5cbc0bb02b92e4e3c7825a97170a7c1bf4b87848218725c1c24106692dfe152832c96f71b4c1b7866a9007200c5bb4b798ade183a5bbc4610a091d7621487e10eb92dd6030844b10152dce00a81e0906b20d42dc4b71808a01fa5b5c2cf008e079a5b3c69f0d36079a5b1c57b0c352d7e04a8425006201c25adc52b03092d5e01583cd16a7103480f4b4f807201fa5a5c0ad02892d1e31a84449687012c0f281e3003e03841e342c180da0b040cf4b3f81660ab40a24b37832a0b947d64b3388e6147c2a38514965f029c0b081449657078c1a78b2783c6079415782d4930f18944c347138b061c4a57ec5850d2d2b5e29786f287330e641cb869686ef0ddc3794ad580862b4e1c9885184d6214251ec81f14731ffc27f4a3188c213fa510c78f0ced287e21387e30f3920c60128830943b0aac169437586ea1bca50dd01f142b2eb403749f9804a407a4fbc6270c3d27ce2ba85a293bb199c37949db8ada16424dec4d508d61e9a4dbc387079526d605280fa85833f943b2403380660b0405f401180220f2a4d7c7e1084d261e2ba861e92c3188c30f492d827204da495c2a50651242600f81e6920f03ac7c781f2802703ac2e28012888305dc379417982f2110403f49059e4e0792480c6990de51c6e38d80be91f7129c07848e190163e7a466c4830181217e79b81e090bb03ac7ef813690b314b437948579e4e07a242ac7190f292146221808084eb18a4139427184ea1bbc138484f82e601f2426c19d10971d9c392901e8e3f1c7c33b48438c5209da41ec5c50e4e407a1c9c17302ea1bca1c8c39307221a5a136c26f04d90c163d0879485fb0bf4344830480e7016c039483b81ae3c7241cc061208920de0308ad29067014c808483180b62ef2417c6df1e6903a60c480e8905b0624824482b80b6413a412c057172d181e02386068db31a6436c413580ba04d2038c05b00e108c602f8230826f017409b413b80ba04ea1e7c053079d0f3602983cc80db016c036440b80c2102a1e5c05307950f4e02983d287a3014c1e841f380a207ca078c04f01e103ae02780ea81df013c077440980c21022037c05b00dd08d602f8234881f0184207423380be08ca2e0c6990b81207e4218836903b210c40e4811908620423c3c84f0f0d1c5641e87148feb20f43fa4743907a1d0a405c84b20711f4e425882a8f7b212c3e947b18f7a1ec23cfc7bd0f3d1e3e3de878e8ef31ef43bc47618f7a1d82401c80b10051fbe40587ee8fc7202c3f1475f90161d7a40cc83110491f8641887e0902720c4409471990a21c62404c851103d1fe642888188f771eec3fc47c58f761f12403c809105d1fde41688068fb720b43fb4769905a1da2388c84d0e211f0642687c08e1b215c3864677907619da3eac8390ced1c66419867680271c6400947158e2a004a388c71100251f2e193819106ad1c5e0c387168b4b1a6c2d242d78d3e0b5a30ec6db0c390cde36f83368da31a6436844978d3a125a28bc6dd0a2d187e36d861e8a331b7428c451b8dba146a28ac6dd0a29168e34d85a28b571a6c2d545a78d36169a2d4c69b0b51127634e849c89331a7424c44958d3a125224dc69d0935188636d86208c371b6c30d42d58d3e0b5216cc69f05b10b4e34f82d28da71a6436946d78d321b5a36ac6990da90cf636f833c86731b7c19c43358dbe0cd228ec6dd0a391f1e1ff82e28f73015c7cd47b78d6e3d0a3dac69f1e511e2e02b8b6a8f03015c5b1477d80ae2d7a3b9c05716b51dc602b8b568ea7015c5a9475180ae2d2a3a5c057168d1d2602b8b428e8b015c59f473b80ae2cda39cc057165d1cde02b8b268e6b015c599473380ae2d3a396c05716cd09b613686f28e2f0174050815102691c4e2c080208e1f189c379467b84b6196e3cd864790621e2a0bec34904e505ee0be86f102f5191631a82728b83138435c86d08a8b15842a44541a046068a254c54d0a9e11cc28d440790121ee2195c20306550d76378837a865708246af42e38502019214bc7bb0fb504e6425875080cb1b9409c806506f5023e02d809504aa00bc03640658272019402b829702362d6c5a780611f2a05840a78f6d1efa015c36e8b47165e402c5938b2b009e065401682e300da1cb44268735011e112478a8b6285c7015c12682511f222d0a14bc6e502720dfa074c09f01d104e613f8138845f00741e3413980ca21540328139195a09f40978f7d0d1e1a0c18381ef18ce18241418a1a827309f40328f7d0d1e1a0c18382830dca04e41be41eb814e008209cc2970cf61a3c34586e1022a04840f581c5045e0fc41fd85a305c60a7c09c422f8dca1b8c36e86df121104e609781ef1efa1b7434586830d1a0fc41f48459073e12ec2a5802102720274195822f189e2f441728406845f0cac42c8609045e101a195c54118d50b8e14b868b0d1e07ac0e281151efa0cac09781ef0d1a0fec2a2803907e20fa41cf8021013a0d746278bd105ca0b8a1aec32b10b212a4171c1950d161a0c2e880e90e9220f43da835d05c6317c61a820119dd) (q (ReplayFast.packedGroup 6 0x112c41c4837888e20da865c5271f35423629290ca85df148484641bd837a0bba62fc34f18bd41a601690689fc718a47f150d586463eea62dc34718b50c861a78320a1a7177463640e9809e03a2853c2ad214d2f1e3128bc69ffb034c7fe50d1864613920bcc04102f1433e31786230c5a4322866c41d083611b41c7849a9773107420d801f07362ee412550cb82821462864c081218f006420d50c58dde1bb4861c1412183145c34a833aa17f017402f8b7e90d7096c435842aa17b0cc41bf486b8f1e1f9242dc05b00be216c43590bb83a2096a85cc4ef092942360a0908ca16f15bc79b4b93972620a285ac2b305fd3cde0e78f36a167066c1498382a1631bb424a86870da942be0d68568a15b15a407e8f16a157135424a50a989c612da853c341066933ae2f08cea9f4b0894636880f0ee92d4e00d801503cd00067d2800100162d4a177c2ef03f142960da81f8a1471a4c2ea50a18aea18942d24cb19962187284fc695060542761c383cea13726d40965099836607ca84bc04701c942561d18cb4a127149c24b50918d7e15cc2e7450f816a143a847c1b703c942362368516a1171a5c1c890898afe0082843c58b074d40be288854c91030d348174879a10e21e40e78880a10f072c0e6888ea0ab14ac1a8905485f7174c2e782fb0d7a03ea842c24104e5420e2988184897f19fc33c84bea103058c03f507f88c2121283ec55d20f713ec2a450798c9a174a83bc511028d41d62b186f2a0e715742a7507183c216a2837cf2b07a541b621a807ea0d7065c25380eaa0d3055c049806ea0cf1b041835065884a01ba831c5a320c31a4424d505f8d7a12fa82ec7f10f3e0b2a82dc1d120b30b2c82bcf930b25415631786f2a0a706240d14d079a66341c2528d36a0a3094c6a947c78f8e1dca827c7cd1f9217147e5800701d541362b985a4a0931a4434284ba9a4f349c6a750479f5e1db22ebcf5b0595174e2eb86850ba5411624f854ea0870e2c20450418c5a188c20d503f8f320b0a81ec62b0b4540ee015901f074e1f04391503986920a7c1c150378a462f6a77fc6bb06321b4a77cc6330de52d5e1c38b569def21541614eb9858a3e4c2c64eb7981e31b2756c2a3039e15b463686b31f0935966b28eb71d5a16c475c4d659aca3bdc2d98ef89acb16d42db8efe9a4f07ec6b24c7586a231d2692cd25040e349a71ec20d043e38f281ac33f06fd40ce29286f29bef37dc67f820d1bd940c610281ff1cb540be31981db181a0b4a816c6330b5540ae2b985d48c33185c30c85ce9c8339141028e40a05310e4813c38f0831143e287814c9e1f0d14787502589fa04ea811c18f014603c2810c39d0d2d40762888f32a02f0f1402385a8a02b05a443646158c2a0e7420d501390322002808c8090f29403e19f8c788b131e543cf871910921624367500d835a0492805c56f0ae22982802c6df067e1bca801c46b0d821a5a800c3dd07f93c7e2b7858c8cdb19b43378f1e9ffb0c5463e4ff7851e1d5a7fac17f1fdf01040404edd8ae63b727f4c4271fcf1f8c40a4fe38aea08ec30e4fe18562033c16b4fdf8c7615c43054fdd86a218d403d82769fb70ebc1df8020845f00541174fd5808a02127e8ce851d3e18247534fcf8ade163c607cc0f102d3f3640686b303e21fe42dc4fbf89f23c827dec6b70bf21b4a7ddc4f10da93a5e3048e969dbb17cc2d14ea9868e0b4a70dc1cd0b250b8676e8e1b05c23aa2386c80b0e193ee627c86d49f6f137466d4fb389ee1b527d8c1ad024d37361d18dcc8fab1f543f784849f531fbc3ea4fa78c561bca7cfc64d0cd53e6e27384949f33163c7c9c8130f353e4615182c49ef71af40764f718a4e134c5ee4f6d8c96201c8064f6b839a3d0e2b7858e9e6f17a42c74f35880613fa72cc1cb0456100c72c4f298806183a78fc4871e3b0b146afc79f0fe133ae0e68c6c97b71a7c5ed4ce98a7214025d6c4730a3520ae012901f175a20aa672c30505d533760d3837c99b71ae436a44e58d72139436a4cd7808a02020e0c1c103861a5a66ac05f2019334e040835100fd103e223838b07a63f0c2074ccf8abe153a665c44b071616dc1e94cc580c211244054cc384c2020265eccbd1aca082474a4cbd843a080c10d8d4e996f1c043838b18996b15bc2c849eb8ada15c44f54b5396a60f2a658c6210c4e1062656c4fd081132ae304840a919b00d44664ca98c4e18723a0c483203e1d040604c9f88860204317845a9933013c7d44135831e04d47ef80ea992f15f4649c6bf0d2d323e2d486310c660212127c1b1049e08c2643c44f0b620f32641c0ad01f531f6155834f05a931e61b082b3066931d6298807b030931ce27a856898e331c42f685e9133131c64d485eb132d31be0d68c3498db15b42c74c6b88be130c2434c678ff22032632c80f0b1d318e2b68fdc86430c8462fc0d305a9316e06d8c57863a0b52629c5270de5313e293849490df11cc28b486d814e0512431c86f0e061c14436845910c5312e34885a28f4f11b43d34c4588da125261ec6230de530e619186d4986b0e0c615c28106f9305e408882298232ef42154c0f8f3e0b0a606c6930b51302e3f08428980f1f842154c058a4211b424b4c0188da126a5fdc1db05ad2fc62fe85a297db0c7416c4beb8d820c025f3c3bb17cb11ac24c4be1877612725efc8190c1d) (ReplayFast.packedGroup 6 0x240428f870511190cc61ac815f046e41c41428bfd06621c0447443598a4a0504802867f0a2d0cc611383ff06620d6428f85250bf71c2486f4359a00a19fc28b81410e02221c45a8c1711bd0cc611383310a4a223c44485db0bbe224414485d28663401433f86790cfa145c0a0888f1112176c2ef85d51121057e19f823722ba41c486390c9044e2ff436f83ff029e03941ac85fb01760cc4320851f0a1a057c78f8c11074627f4382893503a201ac43549fd928e27f40358c070f35304652c870514d9190619f86df120240144a2864114d527f64a38c1113f90cc605d82270cae0ffc198851f0a1a3c7c0af8b791046209c3cc87e322ce45de7f58705137e304448b4feb92362714608c1d10ebb0a8c16446fb94ba1c14539415f87fe1c340af8705126601ac6d186fb06c636620afcc11128201ac6d185570eba057a5d3cb0f0e0a2b9a386ca550e0a2992198c227200a3fac33f8ba9175e2db45bc851700a6113402d8829025e0cc43b08159174e155c049818d0df61c327f5c33f0dbe2404802893f14c619060358b6c8bf719044d389a51202147c2fd464187fe1904480851f11e22de441387e311f20e8c215806b12cf23fc38288f691f325b4382896691e3266c382898c8c8323f44cc88f912d50d66864822717fa0ffc32080bb06b21c24380894714da23c457a4f1f867e216e1598361066d0d6605d82270e121c046088b79104620a43cc88110ec21e3c886885b06b2147c49d8a5f03a242521acc325200a19fc5d48baf16da145c029844d025e0cc40ac8ba7031a024c7f58358982325045748a6511e3147c0358b6d2009190632088f10e0225b44cd88f980d60e8c6088b7891e323e447883a316f2208c40885eb1e3d305e2b783a316f2074460b8590972707440358b9316f141c6863841b003e0e741c790708a4717f42d24237868608dc291823922ed0c1617483051f21226e264889aa2ef0a6c20d827722eb006403f517384e645c613b916f808601fa8b6d0951fce10aa8b5d0e122d31c143848aa4a2cf0e8c21351658e0a2bca8b1c58d0d92122a8b0c8ef0e0a235a8afc9ad0e0a264a8aec01d0835456e1c7841aa2b315cc2f785a4a26711ec0a18516a25b073c636511795ce130c55b50e387463ce2444c889111e0e8c871510f8d7a173a64bc6df0566325a5fec3950835148e2928141221d08de11b852297ef131446245238a460d0c36f8f2d0d020d8c19a4b8b86922e2a5f9c39b08412f8e296842f092a11bc236842097431b7c5d049b3a00e0b1415189b2954f1af42ec4a838a7a13fa53fc811196907ae24a8497071e07aa401c53b154d1ec61c782e789e2125211bc2370f6214c41a8807b04720b9c0a681a703011ec67988239050a0a240a491170f62454c8aa852910061c0c4618a83142604c41a489010d061a2c5f98be317fa17642db8a9a9007455455188bf141e29fc098834912022fdc37b8bfc8f63445c11c822707fe1ec487f88030e061c1c5218adf226623ba401c8030e0223ac51f913315b51ec611c911708a6089c1ff914321ea1ec42ff912a900723b456e913314811ebe3d7832c8f63200c87b8b7910521ec48ac870314562b3489688d8a2b3289c46a8ac9225b04c45bf48038e0a1c2c4768add14822c34098880316f1445e8969116a2af1804894511786920a7c21a8421222e44fc13d4a8995121c2c3838a8a95132a243848aa0a2ab455438187011541455655187071549454e8a987030e0a2a228a9caa30e162a328a8d14b229f4534381870115ed45368a58af90e0e2bea8a5c7050e161c2459150f5a1ea4526382870b163d450e8a19147932245163818994a2871c1438589aaa28320645bc513f8032079a89ec45f103d44ee07e84b6a27311d4010513781ee42a289ac6bd0969137626e86b9096944ce0988b770f5e2dfa898c489225f1fbc40a512d8bfa44ae210839d071e168a401c803104d44a613e90f08387070c0db85a4a24f1a4434284b4a24b0ee476e5123815a051a890c8411eb61fa41628675090d447e35c84e10969447631e864315d5446623b86969e8b11847a28b76a0bb41742444f459e8a1212871c56f2232163284dc6790de52f7e5ef8800846f08dc8714411a13604aa11bc411034e08da88dc7050e12290a11bc07b06a2148c63a818106a204fc11b827d0042011c13d4f4f96fe3d3c7f65119982e183a88bc1b7222b0a6c13d50e3a1c6148c28b867f0a461b7479651138e0a269a888c3b90b51443e28b867f0dba2e82886c30d1f21442e3cf8f90a2130f0c6ffc1dd0b5137e66fc8dff0dfa37f2883c8eb01762a827f8cff10e061c0458e4ff19fe22c82882c81f1045440e3808707135544064d68703135143fe87490fd8e061c1c4d650fb95d21c0457350f994561c0451450f795d21c0c57250f595ea1c0c578475b8eb60562879d05d0915438e11c843521c543c6144866aa1c7148c36e90e2a1cf0fdc1f285d2a1c7439c1a486f30d3609f487150ef91d643b638088eca1d70f9c2ec8602a1d326ac38089a8a1c70d2487150e7802a0512872c0a701c9438e13d81b703cd438654587011519437e38088d8a1bb264c86dc7011329436626484c3130139062ee8eb68583024c1604e3d9c7a390286bc097033d42163149084a0630824818502583264092801c69d200504d605181349073))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c530445d88ba117c26e8a4e91f302ec316862b0c5e29940e888f914e6180422c85c114be294c63587f106321e7c7f548f98ade0ffc8ae880d102e20243cf8b791fd6089c80748f182b6224447888f907460ffc7f4916c86330acc80783610d760c6414282fe91f318b4317891b0e0a116448b48f18c5618bc4a0870508b224ca448c15b0c5e18b45dc8891112e1c1422c888c91230ffc0ad862f0c5618b45dc8967112223c460383ff112218b44b68701116225aa478c99b0e022664458c5f51e812246315862f11e223e460388971122305c4118811116123e6316845911f1325e35f86df1e3e403c28990c70382325c010496792ce056a7a0c6b706461b4a4b3c62f08b2259a5dcc6ed177243125dbc96d0e0225aa478c62b08b223c21e1c5ab0b4a0f0c5db4c0f85460b0a5c2cf9305952a1e8828c16943f1a4c41749fd8bf64582459c285216921fe36080f70971056e22a815a8fd7066c09781588a1717d436942378d7a0f6425a41ed88563f9c2c8415f874601ac3f5415b82be27f436f850b02b6230c38087051182443445c415b8a16056c54f86df0e021c1454e833f1202147c543415b846e41c4285815f17fa08dc36f83ff03da21fc4598705201e0cfc50f856f181e07447a0806b02b6240428f850d138e0cec1518689170a1f7c2144b858f322044161858f0612176c369415b8dbe0cfc60787051e8201ac80789fd139645ac151851f21821bcc097815b0c161bdc5c28c2f2043010c042415b904620a43cc87610f1e0b0c0ad825d061242ca7a0ca492042291a607c9232042247250fca9320422a12459c50b07fe08dc5fe815f03da1b7c552833f1202143419d868909f23d0243fc97712ea1c1434c90c912e107b636f86c522d61c04807833f0a3e25dc4928a95139a1bcc2b781d105461aa418686810cf219f416183350f361e541a9881310321e84174858f0c1607b42d986390bb22a6a285c15f13fa142c43f88e90e02239c34c87052192234a43fc23720e208dc0af89fd0a16287c36f83ff181e21fc19f88b32186222481088dca18707441d18fe9212922ce44790211165221637b860a90ff1b7c44288870e0a443443f4c0f93fa1c048078887116a237c45281d105460c345cbcc0f21292dee151830d0585287e44b86df0e022254382910d111927f629283452185142e11b9071046e057c2858b7b01761b7c1ff8b97143e447c03589fd0e0a403c19f915703a20e8c3f5842b0a3e1f7c4f087990eb9455e583902115c527f605d89fca23f1b7c4a389450e0a24d4886c33f2043147c4804a1f9822287c5354b9b873640825cbc0bb0e0229b44fecb09201e0e8c4fe4b7b934e1c0438289a5131e287e34c90c88a1708dc838850a90d7253438289388a172dec05d815f17fa08dc1ff8b9b143e2e5c382886b0de2147c285850d06720cec1a982a10d121a4c159911f00d6443457389df0d5e0c2c162879b0f2a20643d08c1705d22b840f685f50ba9447e3828a5d0e1a26fc8bb856f0d5e1e5438c845f223e2932435c23702be2dec5cb8a1f07fe2e6c05d86df10d601ac886833f120229a622c8ba690d7057c5fe86df07fe455c2b781d1201e0cfc80289010cf219f44e182a305921e6c40988190b1e305c30585db10d629a28abc6df22c6298a5cbca1f07fe08dc0af8b7b173602ec5fe8b970de2147c285850d06760a84159915700d644344f8830b058a459e605879aa2af29cc5328a5f1fd61e743f78c6b223e294a5cbca1f07fe08dc0af8b7b1736455c035910d172e2c3a8abcb9714e5287e1ff823702be2dec5cd80bb22ae459c378851f0a1a0cec15082b3143e1c14499890306160b143cd881322db073c84a4a1f928224341d18a1ea2cf08dc0af8b7b07fe2e6c8ab80bb0dbe459c1d1900f067e240448582a3143f0c2c50f82c4a2cf1b7c49f9163867e24025cbc69920091fae05d842b0fbe1f943f5876109122e5c22e812f0a2d455e48d89190e0a1a648648916973702ec384870122ae458c035910d15d2147c5cd510d83a20e8c8b64b9b8176403c19f89f1218244340978b9b0f39458e532900f0ade07447f5879b102645762f5858ea2af1c0405d89411236403c2b783a3121a44343cd879d10261fbc8b150df898a13245564b7b846e41c45bd50c98a3e401260bc5710c86182a5bdc15f046e0ffc3208c170de2147c286833906761a248af88f111f215bc1d1896700d610ac3ef87dd102220242c6860b0bb618e45bd4c178c8208dc36f83ff067e24044cc896b11fa301e1d1806b08561f7c40881cd21292e4e38490da90d718e42e746418e121c0422c899486b31c044cd415f82be190436f886b06b20cfc46188c10e0a240428f88b890d71c041ac88c28c83057c11b9071044e0ffc198864110d6455c54e486b844e1b7c1ff886b16f220a43c7833f1726240428f891d03a2096c0358a4b0e0a291a48ec9250e0a24725c9c92314920744035825a90d7455c549464187fe08dc113907102be0cc48ab897486630cc43208701153d19063808a4b124a2e4c54a43318e0225da0afc23720e2089c36f83ff067e057c1ac83310c82239c47489010a3e1c14469464186b20cfc36f864110d6240428f888916f2208c408888f116321e484a488f916a1c14458488991be1c14467486b9166237460b88848c830cfc36f8895112e) (ReplayFast.packedGroup 6 0x5967f482c503d60d1434d916b09ba1bec23084030ad61c148a5862b0bfa40140b28a030546183c1d083bf075e070c7d3833b025e33a44d788008c1f18ac5348f3f0d662c6a2b5c4dd0df6100c0f5916b08c20d1434d8afb0e062bdc31585fd200a05944f282a30d5e211c79f9159077e0ebc0e381c31f4e0cec097913d061640fc3ff42c58e121c040f58fe9068a1a6c8b584dd229a24ec52f84610c5617f4802840302ca279c15186a9061a3cfc1d083bf075e0b143078fa7038613142b58571066a2acc577828b0fbb1af43ee4f3fa022168c097856b1e7e3c2a0b2c3451e3e0d840b2900ea2bb15cc2d3515787b2443a7c4c62b22b1287e31585aa8fbb0f642ea460f8e32207c3ca87dd10460b0c21582530c1d211e5768f8912cd0b161a2907f1e8a1fb43f887ef025e1f843cf8847143e10ac16282c30d9e018c05c81c70bb6060c37685a4a2670c5c899513d94ba431c5658f0b15e5419e07b906699d333a45bb8a7308062c82899c361068a3372892c4611e1505960b2827d06fd324e34d8573192533a62308ce8a23f0ecc2d4510d852a095a885c30b1395441615186a905d1431e56584611515056e2a7815a8387070c863498b9f4e0cd24bcc979131614dc4c149798a7614e44bc50cf8e0a26aa864c5ed0bca267a19bcfa7066d431e1a28fa7218b008409e882ea18324bc5d289269f4f0ae415d80209f1315c488249cf8d4e1aa44e740c181823e240cf459b8d363e9a0f5c52f068a1a6c36f86f30c5643048a681eb0b3613c4861c3231e4107ae0f5914ca1831a6c1a286df0a5e1bcc31587030e0a1c0457b83bb03d5109e201842683d714bc0f550b98a5e0354277849c922f035448b50b386c2422e18b90b4a0e3072c1615011943e168a805c28d0ba93fae31891249fd31a6c318888e9e833c9c0f04a8388ca2a0a0f5c4f103d53c3e1ce85a29b6b1b7c01082b9211522ce80783611165325e1c7841e981704bc78f4ba182b6302a22bc6c509b907ae06a849c82b7056c2908ba108da145c22b81ea9743056c5d084f106460cc25d0c1e909b91ec63178ba085cf3e4c63641e983d2056c17387b10839200e29c88028f6314b4210839b0f610b9e0ad846d0a4207a417387b108350b9e0ad81e9085e148423682e6982f09fc33541e983d2302e605841c98232b2c3828ade9817209c0ad4c078d7e15fc34b4bb98a7a14e455849fb850a0cd2444c82f0d121764142828b0671209e34e862d0a5a40122fac52f01aa126a177c53d155907a60ad869d07fe11b429082ef200a18bc315862d111207a44cc889512d623f42b7806b0bea0e8424a84e70da517d60e681ec83d3056c17781e908b227f20f4c88902b6148434e90050c5e07a422c886a83d3056c44485210d3a401431790cf0c5618b42368517177217d42b78bfd025e0ffc0e884590df601ac4138c170c161c1431c86f715da36d42fb893503d206d42e949c18f32204416489c10b2117d6290869d0bea4012413c829104e1d843f189fa9773148423683ff129a29cc58781d100d615bc0f683a121712a1e38088969113222447cc4590da522260ad888905de11642fd488982b61c0422c846d0a42145c34e90050c5a18ac317812f22660ffc47c8a87192e1c2452f893b13ce01ac0e88888950f15bc34e90050c5a18bc3848a5f12762bbc03581d10bbe07b463683a1102a126c3af80b902b929a631585730bde168a530c6bd0d2d293e5c28cb483d7106c00f801909d607aa4fdc06b085605744e0c3a10172126a4d2cf990595259e57d8c1715d925162778496926b1484236804b008e126a499c45f1555247640387ce922f069c0c248f9961e234e3848ae891230c2c161488f8dbe3c3a369cb9322bd13764fd870122c90cc63008f2082b711540ad841c82bf19e433e85ce82b7056c317862d1772057c19888c30e021c1446086d311710cc626e815b02be0ffc198888f1122074446988f10632245c382806b0c02116460589c70f360a8c47c491780d6273430082a318161e6c47cc2c306123efa478c45922d5234e3168a4b14921c143698a46912318bc48e86d31245223e3158a9515261c143698a84866313740af815b0c5a18ac31783ff0e02292c54a892500d60744198900f139a2226151830d22ce0b0a198c227066113760af89770e0a11644b8445d844e2de20afc15b0c5a18bc1ff8bb908ba057c474870111ce1c1436988d282bf18b437684dd1112223c0af8a6d18221c043698a6a911f18ac584870508b22b8a444c62f128e1c0438289450da624d226ec9a70e021c144d286d3131d11761ff889111e2117486184dc8f6f0c8c3008fbe89bb056c317862d177218ac26e88df11121c0436988dc8e1b3c7424546d38dda13dc85744dd9122056c1ff84dd0e021c142fa83191162116431589df15c20a8c3578571182e18042e08823227a2ab22fac62b14d113760ad889111e211741ff806b017618ac26e8b0f0c0211642e08ae9157231ac60587ec89bb056c315870908b22ba222ec15b0c5e18b45dc845d08b2223a22ec89111e2056c316862b07fe02ec47c845d0bea22c438084dc8beb18b431785f5063211643828a5722ee404460b45f58e0218b426ec4590df5117605d8bfd07fe1c343808a630632270415186af08ba13742fa87b70d6e130436984870612442c3f844dda016)) (q (ReplayFast.packedGroup 6 0x2e9a215c15b09ba10ac2ab852f0ade1bfc22e82b305421a540ad871d0e0224ec4f381d1061a10e41d0849509aa2f044e74439a30a0b0a215c5570a5e15bc37f845d05660ab4150869502b60d1449c899313ca07444e087df0ffe208c57d914f0d5e209c3638a5d08722b2c23284031562182c4b386390dee1f54281849b025e0e84215818288731bfc0ad914f08ba0ab44c986950aae14bc49c82a10ade07444e08823068a05045e0851b07fe10e430589670c721f522abc71d0aae1bfc22e82b30d020a840ad870122d6453449d89e7063207441868b9714bd1c7622e82ad02b61b4a37fc71d0dfd22c614e83828e3b1c2438e48898c16404c28147d58a5e1a0480282bb05721a4c344834501be00841ed88890b9e0cbc0b0866506fd1c762ab8f510aae14bc2b7845d05660a8434a815b068a2f043ea890b124e24bc35a8465103e1ffc38e90c08fab0d140ad845d05420ab4159856f0aae1a545e087d50a5e07444e087ff0e0a30448a58ac51e02209c20186fa8fab14bc4ad89810d6a2624232881f0ffe2e9438ec12f01aa1c7221cc52f0936060c21c90cc88bb117437fc15b09b9117622e8f510faa1c042b786ff08ba2b8c5ef88b112752f7e0ad900f1e3e089c097914f15664564413846514be100c5ef8f0a916322c40e887d50ade1bfc571815b139f273c3808ab322b2279c23286d69003069c1bf47d588ba3d4445886ff02b624e40e88ae3159615bc55884650faa279435a86c68fab1bfc0ad845d15c62b2c5588465201e3c7c113812f15f6453c5dc88270a022974400840322811b1e15187d48b131af434b84f18afa422222ec15b09ba155c45886ff02b60d142b7845d15c61c048b591590d8e24ec7a9846103a21b5c27889e688bb15bc2ab88b10dfe056c1a28ae30e0245ac8a7915908ba0c642308ef713ce1aa42c44f53951a3ca62628ab2916322c438086ff18be2652458c6ff02b6317c4c946ff8e121bfa278c3610d8213c237fc5571ea222c40ad86ff201e3c7c142812f21661afc3828ac5129a2c6c5d287ff102233aa37fc7051162056c37f8345105e26b40978ac5174a1ffc59084650ade43545014ce9844e3ca2458c15b15c6304237fc8b10dfd315e26a8bdc91630d140708c568dff1c242abc15b02ca2e9c0ad83450dfe457c2ab8afb15e624e44c9856f03a222c434a86810d260acc4f2914f063233a452e90c7212a0504292851b101a0ffc5fe880912ce182c31c88889163056c2ab893922be264c0e88af30ade2bec37f8345229e2b8c8638ce913ca3c7c09788b11def0d8477b4ce985461abc3eac7d50ced155e0ad855710d510ae031842a91230a8c357881e8aaf1bfc8af815b0aae0a8434082b30da61374382914b03a2280c18c86fb212a205c3eac79f1121155e37f915f02b61b4c26e870503a22b8c608855714063c7c0978f530df61f546744f5386c2056c8a5834506323bde33c84f08aaf056c5718c112296457c36986ff02ca0a8c0d38ef7025e078c18582c30f2a155c3fd8ce88aaf0c645ff85570a9a30ba77bc345105d2b8e1a28141105d27ee149825691630c6452e913d0fab459484a46ff82b645aa2c4c2a3061a1c643ea8589107e0b0c2c586ce8daf0a8c1868ef689e30c5c4fd43198c5a223a0add0d109e21bfc18c8165068a1b7c7c28ae313be2ab457490f7150a117c36b8a551ea626340ad8ac7080614f427f87ff21aa15c44588ae08a171adc2854f858dfe0594382870b0f6e2c3237fc4f10dfd28e638189e28dff434437f48539abe122237fc31922921bfc7a9911d0f6e451c87a9153218615bc23088530e06296c55789e3080628e2429c56f156624ec4f38a5f0d6a07441518f852129117622e8af48dff452418c83450dbe14c48c190f522a615bc8be90c308c23d4c8a18323034e0df41c183530526420c3818937155e278c0e886b50a7a43543c487ff10a6095c27f86090dfd420e559893b13ce420c35a81d105461e2433b825d0f3e018c16480b9030945262789148a31307445545149a1a20c647a987b70e161c148a1914915862a8c4a58a0103a20a8c2b786b508be1c644068f430bb6211a8c3d12f212946167c98cb4947314f451c4ce599ca0b0a88ec69902ca1494802863721a2056a85ac3e10fee14fa4fdc2b313f642d251cd0d5147111765668a5f08ba2a32846c4031505420e4f38ab3230a265203bc077210507ae88e81eb15f1056e0ad854f211913c629784f0a30b119486ac2a30d6a207a278d0d50d0e13c2554c1cf11fd1b5e298918289c3138436b45398a7214ec55444f181aa13c424b51838c5a24028c0c56f0c1945fe32d82caa2fb05041a28bc10d2a20ba5e0c54f178145ee0e88fcea2f315c4359863b22ef07c42dc516d8202041c0bf5167876e42e283fd0130c153d160e88c0e88bb100c1d1907f1e8a1fb4097881908ba0cea8b2c7fb1019458e1cc83dca2c344bc2c94165a07e05948afc2ad18bd45665668701182144962a684b8a1872b343818ac8a07f17fc42350118b46012c0f04fe988be1f527efc0d305ad3cfe23a83d5073d317e18e8c5e97e33e1c3e44af78ff644924d7c0dd03be0b5a423c4f92185183e15181cb112115ae7ed85a2858b100c7ef41eb8c762bba0b2c16522a214941a286df0b3505960b286d2838718ac5f8416582ca304438087091599) (q (ReplayFast.packedGroup 6 0x1f5438084d08fab348468991ef1b010d5e1b48527033648742488569029e024c1f8805b0aa611f402780e70312345c053886d20ee0c9409581a30ece1dac3b187250fea101c4fc83df0faa0dbc13f83571a323604223880a86af351c6b982e506ad1f5637787d49a3735846ab824f1a6d346625284ca9a2f062407381530126487c0d187670e4a1fd44fc84cb094a0f7c68f43698a4e48742488153029e024c1f885530d3a11f4802886d0e6a1bcc1f783df1a2e487c1b490530ece1c943fa89f90996129468f4d17829e21b40a9809308fa04046e78e090e4e27e46918d190d9a13443fa87670346062c68d836b043a345a704c47d0ed21f6c0d184d10996062c24f89b506ca38bc3668e3486d3054c049921f1a0a383c4fc87270ed21f6c0d184d103161b341b48e089b9f054c0a78063033638b46e7436986d204047054e338716111c1e64e2d81263484012901f0e4e1da40d1818b1c660dac10d8e2ca43f024c6908e0d004a062442581a2a43b0fc40cd921b9ee2149c275812d024a125c18b80b101f50e4600f801d057a0e4290cc03d03ce078490bc6330b452b865708a8f09922c0290ac39507b947a60f1846305560c4c1a3804705a9247648e86489c8f18948f4417d8c5e05f2718c33f06c637ee853827d06f5373e6e78e4702ae054c6fd886d1c61484e05d8f90a42303dc09544e18d721382907cd630042031c16a520d81ea12ea48dc91b123147f615591fca417036c277849898fb038463e491b8e02246a402c53f026e3e34402520986ca0dea903c57b0ba148163788496a3ff0d1c8ff520388ee12ea900c317034e0e028ffc313143947662b78813103247642c750378dba40da8fec315229547ee21a845a9dcb16dc2d98ee4a3f3091c11c815aa3ef059c0a341bf837e07e28dcc0270142054404b81372372407a8fac1970946462a8f9c44d136d030e3a38f87018547c6223838b0795286e2128a1aa1af15540c690d6a3df02b483b4741804e1d021b6c36d0de523ee0cb88faa3db0e1c24183a4a3d710d403f8019083147a62ba861c909b062c42651e7a00e39066af8c6a907b073c72040e9812e03a4013883c973b14bc5ce4ba582622e92426c097109947962778ea0a3c714bc79d4e178776070a16fc2df05ba385a8f0c4ef23a9477e1528718a3bb319c2dd51db901e208463691d9a302071c1138272a3af18bc14f866a97070d0c5c15061a0c216a25c3c629170d47561dd8c44a3a718ac8e8c3bb1db9473e0f381e5069a4736155831505a9395e3118e56a0af01ec82b42d9869e0b624d7c34f135d442631a9108a10b0d0c842486f8a3e21ba09fc525027d46c631991b0a3230d048c84c458a4231127d9c6bb06363eca827c04f209d472e0c4918aa39300f47aa51c7a342056a8e2c80f0b25470e2738568a38302ec8034f5f869a1bca79ecf5f1e7a401a8dfc4eb21252b6627590ae957f2afc57a853715b146a607983029f4f1a1c34480b6827b3e9c01080c5027a11dc8d451bd8aee0ed42d151bb8d261a1418051b99f1a1c8a8dbc34b03562d6a8dac6bf0ba946ce2368471029946c62bc81d50b4914ee5dc853b159546be34585a2a35b15e42914337804204f419b51ab88ea0e7a8d4c0f5016d469e0f081b51ec14696115825690df151c43751a3808e0782045c74b01161cda8d0c6df068a3c028cfc79f10921b3a8cec5470ad144661da846f0935395e326861c9b871af488c45238c56148a28ccebd1cae09546e1447b975a153c28c413f827e11ea58ac6f3162a06028cdc27d23330a0c30e51978aea18ac3268ecb84fa1872749c22b065139862ba8e929b973b2c6e582551cc13a4e2d28e93232b012c2d14f9f8c5617bc7cf408b850e022c1288748a32706dc12550118d2606e48085191855a0b525b9c01b16e5463e1c78020a31b107c2bb838f0b51462e04f80eaa30b45ac2309158a30718241184f259e4a01921cdc39b083145f60218080a2cb13ac24e49678d2a1a4c4b3514d9ad63b3c1028ea0a29703dc7b0828b17d5447688e894c9503193c5e34933885624cc54051498d7e2fd434b5147804e407a818c8090c1935666ac8d31206239328a0c1cb044544f60e58feca23b2c841158a42a1f7169434982d2a1eb032c0104e938aea187c60e85a49ac70abc158802097eb0ad46b14931808a2fd2494c93b126214dc4944d59a1ea35626b1c2b700412aae5558e93043e3532555c207041a358a29dc53b15553f867f082d7055e008251dca5f08062b3251aca3b0c8628d287ac21103f6350a866cd6f1da6081475250c7829a060a7b0c6c11ec1430e5098fed12ed430607b82fc85b3034c16c50b38d2a0bfa6acce8920623562000c053000132f665e8221043a082c6a05089815202ac34b50838c521b6c37946f78d461bda7a9cf531d1208346ac50578a622d1a809c1f115d911ee23d85169f0b1c045204f53840e087c6a14f018a561bca77bc77b0ec52f7e31486db0a563cb25e0c4330de52b8e82b82c2939f1c1c50049c18d461a9c56149898d0e12524b3c39f1f4d24be2308adc8fab0d8c1bf471d929207444d446ff95be1c0c56d46f78d5a1abc4ea44f38d6e13cc2fc86d088bb114c0ad442b88c2119453d4165a0263c2a0adc42b02ca11740ad90fa8d8f19d4838445d8e1211722abc4c714ed1176215815b02ca) (ReplayFast.packedGroup 6 0x271c15186a90f2e0bac1a9837f053a2a223cbc7970f4529e6829869d0d3229ec22c8a78a0a7130405c8f07024a1ba42b484b10aa60bb422c84cb0fb61c9c5538c1316ca009c828c097203d2a9e34d867d0dd61a64301905106fe09fc1418aa6a0a31a6c33e86790d320a3c14590ea9e0f1bac783830918693c1e1768f0709060fec1f88cbea02b0fec6524f0785da3c1c17683fb194a042c5ec91cb0e9e1eec5804f959f421fca783c3fb1825247e0e7891e91e707344794ef58d361a7434f8a85039e25c2779c91d07a1103620691f094f31c1c53c4ed3835615a2759c28b06f53ac62a9845a99b31f6c580c4cb0e12133255ac3fd155b10fc5b84a8f87be0f9c65f45af8d361a642d788dc94ef32fc666845b23e210bc66c48bb832a462a43fc6990d3e260434c869d14f602ec464471f91ae02ec54545af8d361a7445d84c9119d0bb634c869d05da120c54785ae85db0bb438f869b0d3221fc55b85e915822b1422c8705156121fe34d84c90bda17ac556845915691c7e34c869d0b5f29dc53d42ed85da176c2f085eb0d3619f433c86990b5e17741ec8f068b5f1a6422c85af15da1a643828b1a8b5f19f433c8ed28903194433542ed89822a3c24085db01721a6c33e86790d321a7c33f8eb1133202ec46e887f0976039c07b8f070d321a6c34f899913de0a8c18585db0dce17745808c1703e21acc62482ed0b5e1c7a43fc6990d36176c26086e70cfe0f642ee8b011d6621fc60b89ef03e20f7c6234eb38962069c1f481249d63179475983d91d613ace33c85db0cfa3c1c758c69b0d321a7457084590bb92a3e2ed869b0cfa19e434c869d1de62a4c2f285ed151e3ac47598a909de7176c33e86790d321a742f085eb0bd22a645508ed387b23ace32885ce9d631a6c34e83d9151d29de34d869d0bd629da755c03523d9231634e869f118a25ec05d8a749d2b12942518cc89113100c4444e5d854a08ac1964e5b87b22a9a72bc6291c6b15ec30e4e2f848209240f24e2d8d6645da60bc28d182d26764ce91409c3b0a8c35981f1061641c42dc8e158ff21e52707c0a720ed2b5e34e835115ad38360e7830b05463f3a705c0410109382615782d29b9f18cc2d242e983e20aa41744d279b82349c69d4dc19b8208140ff8e5c9b83394c1088e9487c3013404c83e09b031bb437781809af7007c00b8345131535ce0da8b6a9aaf11ac69bc6c101ee12ea69ac69d0dba148437940c1813e06240604d338a3e14ac0a34d238dda1bc413b4d21807202025ddc46b1775347e1aa82a90651346e2328f349a2f15ec72b4d158c6216aa689c52f0935341e23590aa96c719345b14d058d0e42ca665c4a523952bfe6658d0515fe3b4c0fd8ea49a0b341410982011d11341672d82071c99332e665821d042e082c7254ccb95fe07f41078e9495ff397472982031cd1236e296849c8fab1f547588ef30b6e3bf23eac7d51d5616c475947d58b6a16cc77a45e7883a106c2a3801d01f517762f385dc8c27072c0e689988bcf17942f585ed15fd17762ee8b0b0bc62c022eec5e10bd22c5a246c9ff061626a21c8c2051b810dd61a382cf07050d5e014901e83eb009403641c58e021c1c476408f814603aa017c08f0aa60d5c04981a50ece1fd43928fc9005e487424883f108fa0eec22c83ef07be27e40e280d5108e07d446d85ed11b907d60fa85eb11d507d62f385dd09a235ec7198d80838b34546c28d191af9023e293819b00c6487424885691e26144468885470dba10bc8ad855306ae024c0d287651fae1d9c3fa8725005e123402483f10d3a036c064812b062e07140fa9215037e0eec1f78375011e07048c743759e4e2daa047c9f9077618142a983750c5221e4683808e86eb27e41dd85270aa61a74796837510f2023c3ea8d1b094a34ca0fac57b07de0f7c78341c5a43a124401783f1033604ac19183170192036c29385691e26151c024869d0d861a143448f130dba10bc8ad918f07221bcc31486250c26078c0fa81c487231a14377824486d7028c09b42458ca6091430e402f8a4e066c90e84910ad21234024835701260fc42a9869d014a06943b387651f921c943fa8fe51a260404017842f1e260e3c8c7915b0a8e160c4da8c6f17ea1bbc34b82f923360e02017c527091a00bc28d8c6f067e4052017c5270922344c2b480a5091a01242a9802f06fa0d2419f834706961a742a8849f096603dc1c880211e4e023e23e83bb13f2132c43c8d36805f149c2488d130ad202941ef848d00921a747bf8347067e0dac682828706ca0a3c14589b50722127c0108f2713f200bc6658d34805f00bc047905100d9332e6968d3d199634ca689c6dd0dca3c4c08087c7070534461a581809a1b13ec0a34d0585f212cc2084c2b8b7e1a5a3b5cf950e690da618f8f2086af0da4377819b243a12440a9809307e2154c23e83570ed60e0c0808c2b1a0a38344fc87270fb613441f786c91c1d30ae0cd83690dde1dac90e837f029e0d8c43647d59a2a34241038d0a8ed7154c04983f1243a12441ab83690dde066c0a9814f00b60fbc1ef876b13f21c9c3b481a3031609fc615810106de38741068e148ed71dac688810118dd1dae293819b0ad2154c23e828103360df43ea876b10da0404682476b864a1daa3eac1011a191dae0c581a30ece1dac3b487f5080e014c1f0835b088e)))) (q (q (ReplayFast.packedGroup 6 0x340e0b68d029a4f12940194d2580960f1a415c0911055340e02080e499fb01240724cf780660bae34c869d0d3e0bac67b84c3098e25d267bc2eb0d321a7c67b8ef485d71a6c34c82eb1dea13140e78ae685d71a6c34c869d0986131c1754bd5894a12845ea4cf9979e331c5d48e950065334667c85b30b6a334267ccc5d0b62312267bc4c5132533d6326920699cb32648278cbb801e0f2a110c2011cd23a940ff8d6e8403088410682011a61088672682191a85085e10b8e53044234b210bc215042e353a16fc30905be0b821c8c391197633dc1038cf49977083410f8dba8723371c1c88cf8997332f47a990cc8a1314240a44cb39c7a34946954c9ba022078a625c201041a34f253acdf714ea340c1028df0816702cc0a24a7594ea081c67e4c039a4e312c4c68c031a4e312c4c68d2e9897349c109821904023502601c2071a592ffe311919b0c9e19aa21bc4370a0e409a5f7c3df0b451b5e35486d69713117c262848697030eec62590ca954f0eec6834a778a4e139c5f044ff880641fc27f4a75841a087c6f649ef8d121a4c2e749dfa34a08ac8188784938f01ac216498d841a087c10c8e4a8cb744f432d91a492fb16d46bf49738d12428a4a7cd3f0c12354248fc153033d0f0e31883c2857b007c00e82bc922318c42d1490988ca100c86a88230c1523d61a190bd04ed21e631983c51bfd1ed603f82788f471ed48c880471c5d16be384870713c502f605e897486e31c244a942ed8e0226aa05ec3a312d500ce176837110f202f43d180f711ea120c08283ef16a2009c019901f0132082463f827f188d00ce26080bd0b5e0dc443c87a301ee069c08288f509060bb41f78b5107ce32e433f8679096a0c2437586e70e421c8c7d08f8723e232ec8f78bef00662e0421a91fb00fe020c14e80431eee0dea019c0a10d361a7c0aa80331062309c12681e285db0dc443c82ed017a16bc3d180f711ea120c26081a7020a0c2437586e716ca009c5478ab51712024480f87211f4229dc14e866b11ef0a3c1bd48f58d321a7434f88f5221625d247ac3110d3a1a7c187894e91e70c4418789528f4702e426083090cf219fc488812886e30bb426080b90f460dc480a812886e302f41bc8370918f026480f437186e221e605e81a710f12316288854886e30dc43d184c10cf219fc1f384ba913329243808a4a86e302f408d87a305da2d945ec8c91004e026480f87211f4622ec1b88cb2911b09fc2e8487f8cd2307a3d1c0bd05da041c65287a3017a041c0828b490d361a7434f887f03c6308448f88f312e521fe375829906f631dc1458205187d21e62d788c50e1221fa3d1c4830f452136141827f21d51e8e1f78c9a8b5f06b405e42eb839e2a4a05ec2ed098202e43748f07024a271c24180bd05d621342b487a3096211642d7827f154e2d940ff8c588f471a6c34f897d039a1e8c47a484d938e02f4175884d038e1bac37382991eee0dfa426c69b0d321a7c42684c91332073447e484d8d361a7c4c681cd11ed0bae4e3848305da1a6c34f82eb03c630c41f78c2685d702f44e384831e0e0bb417587a385322a3c2d7c6eb06fe1a6434f90b313061c044c042eb898202e4783812d017a271c17585af0f461a7c34c90dc8f47120c37586e70f460a647b1837e8f471a7c0a784c10d362ad43d1884d184e25fc0218878909b1a7c0a7869b008a15645ff897f03ce30240da820518051e8e1f78b508b5f120c34c869f0b5e223426488948b5f1a7c05c86e90d361bac34e818518ea01d4426802716a22ce448483c685d7271c1768483151d02f64e38483098202e4783812d0dd21bac05d80bd05d606142d787a318ea01d4426c69b0d3e21346138b5104d221e60f38c7f036a0814623484d8d361bac34e86e70d3e0f1c00f81e7109a0dbc7bb47a38d361a7c0f18931184d16be26086eb0dd2061409687a306fe0a6413f85ae8f470dbc0e386eb0dce0a1c139828b0b5f24c462381ff16a10bae4ef8899098202e47838125025a271c05d82ed0dd2231c17585af0ad221e4258836f216516be05d81cf0b5d0bae26080b9024a0a8c34c812d017a02ec24180e7061227bc2a984c90b5e47143d182eb0d5e23ba175c69b0dd61a7c17549ef8176130405c8125025a27bc151869901ce0c2446b887911de0d4c3578ce493df130405c8125054604b434f80bd0176039c184869b0dd61aa43cb82eb85d60d4c1bf884d0532078a463c9c7017621fc26488c508b21c1c46349df8172130478383170259226e2168fe70b2522664e380bb098202e47838125025a0bb437486eb1136320c8b6889891371a6405c84c1025a1a7c05e80bb024a1ba434d86eb20a60dfc4f788791136463c4ef48798dd61a7c1bf80f50dd21a6c33e86810ad2151c14c827d04fe0a0c72d833514ea05348b6887893df1ba434d86eb0d321a7c2a984c9113627bc8c7c185039e213413481e2909b2ce45ff884d1849414e34c9053099245de3828a02a28319cc161505381721304096812506de1ba48298569096242ca7fcd01f1ff20692859c459154e0a2c5b28c592157081464850538d3229e64f2870113cd226e44d88a2938f130405c8f07024a1a640968a79138e1a748b4491f83961a6c34e891e94eb1a6c34c869f05320a740f186031861271e07383090dd61a6434e869f151629d44b88ef501ee) (ReplayFast.packedGroup 6 0x2d62ba85a88163364c0c59014813b0a0c6ca828d009f3bd46c840098ece1c948284007803a171c6ce80b71b16001c22684471b46367c288841908a640ba003c009009e36442e38d9d0162362404e80b51b4e16dc00381f2813b00240278d910b8e36740588d89013a021c66a8d950f960a0c13e80f11b4e364c3a685b720fd02d6004804f1b2202c46c4809d051e0a246cc8d93032a0b945684009809e36440048da30b8e36740588d89093e12946d080b519aa36542ae87cb050609f42a48da71b2616dc84c9047027502d62e38d9d016236242528da1093e00246d180b50312333c6c640b5809e364405a81f39b320a0486640b58162362424f804f1b220b940048da3016e362c05a80611b3e14442a840b581621e4c6c4404f8012368c2e38d9d016236240278285051609fc1468d931b3236546d3805f032a335439e8297027608d46c680b5093e12942a4855f1b4102d605a85ad01623624027827f1b2a33541428d9300be0a2c6cc81951f963f242e381f2846b00246d182851b260a346d3805f04fe365466a80b11b12013c1458d99032a1cf414b813b10161d8c04e8235193102d60048da3050a364c1468da700be09fc6ca8cd501623624027828b1b32065439e82970276202c3b1809d003602d46c6833d046b06542a0413b816e362c2e38d9d09f6144441b8d9e816b0a146c9805f04fe365466a80b11b12013c1458d99032a1cf414b828d1b4e00246d180b71b16171c6ce80b5093e12946d0855f118a15246cf84fb106d02d613f8d9519aa02c46c4828b1b3206541428d9300be027400d833c801304ec6c8828b027636441e98d990b8e367404e80b11b12002447d8fab027636440cb804f202a241a004c13b1b2209fc6ca8cd505b602c46c481970b8e36742538535016e362c05a801b03f2417c004413b9dea36542e38d9d0276369c2db85c71b3a02c46c4809d04fa0a046c98d9905ca16f447d413b9dea0a0c6ca40b7827602dc6ca413b85ba101a05bccd505ba369c05b8d91016204bc7d38d89031e171c6ce809d051e0a246cc8d9305ca0c9c11a8a370276113427d8da30aa2153423b901885bb02dc6c890cd0b8e367405b8d910b6e02c46c4818f013a09f41408d931b3206cc829832705ca408c24f84a51066368c6d0876d1f1a41f409d40b787a602dc2df801b05ba28da2e4c55d0a9116fe2e38fe71b3902de14580b687a733542e440b78b5a366405b8da50b7e170c1e94a378162362402e818f0f2702743c943d38b8e36746d3844f016236240c7805d009e027400e827f1b2a33541428c150e7a364c7c687d1064e04ec27d8cb10842367c1c5902507a631a46d140b7825e171c05885db051a3e9c4f785cf0d2202da3e5c0b10f9636223acc27f041a36422e3c5c7016236243ac8d950f970a046cc827f05ca36423acc3e919e20f9c10f8da48b8f1d642e2872707d233c42e38d9519aa0f7c80d8d9a8eb302c46c487591b321f2c0c485c71b1a36543258cf10516442a3e5c0b11b1202747d647598162362404e81951f59171e0588d89013a0a0c13f828104fa369c6c88d991b260f9c6d285b321323e043a68b368b7b3e3c84c44ad84fe3642203c2831b4d0cf680482dd85b607e211ac759080e0b943e540b18162369c1418d95051a364410282031bee33c2058d18f015a362c02e80b1015e2dbc5b685c71b2a09fc6c8823505ba37fc678820d1b4a0cf42de8d9c867b3644028844f182a025c8598d8c85bb08d43b685c71b2a09fc6c88051015a362c1408d9904fa364c8c7805d21aa305419e8d9d10660b746ff8d971c5e33c219ec5c71b2a09fc6c880ad1b160a046cc827d1b260c9c057833d003a0f7425683e71b46369437e85b3146d08d60568d8b0b8e36541408d9904fa364c193827f1b2206cc8c7809d003a3f5c7c682350276181430484fb0842367a2e3cef51b2247b4678801b015e02c45b78b6d043e086c6d28d9705e607e42e38c2aa3db3bd46c8828b0526192c0858380a31f02b46c58187032236346cc864b05020a2c6788d95221708146c850d5815e02b4228844f0896368c6ce8d9f095a4852811c4a70b6e408a85ec387089e16b41e687d10e5200ac8288d8d217a364485990cd9dea365285ec02b070e113c2d683cd0fa21ca413f88c71b2942ce3258cf11b2208241bc8d96a1470a046cc504fa09e0f2a83fcf81213141be1f38d9c99ab026c04c8d8d0c9633c22a1c4a123e6150c3fb87cc920f0a146c9480787d236723b7c389081503be83780ee8c97192c1fd8da50236365c10e85c88c9736441fd8da50236082c6cb45c984fe3652004c5ad050a364c02f827f1b2a0a346d3804f19aa405440588071f921d8c004864b0cb236942e481f387a23672004c6fd1b46153c2a9856103463632003c195009e0b940038fcb20121dbc00681f2800f001c0048906a0a709fc1408d911b3206cc172902383e63e3c81142f78312062c6c482f71b312ee63808bb8a063062c405501580be3f2a7fdcd8f042636527f3c44f1e0d3d4e3e889b69e0f0a346d34ef5840e08146d283fb19e13a56217915a9c7b15842a74e2f812e041c6c64dff87f636941058df78216365a5e8cbd11ff537c613489309bdb125c5ce886c9b8f1b4c05d89fc9b77253449d84c9124935fe43587011adf1c2449d4d3f88ca13fa698c387190d)) (q (ReplayFast.packedGroup 6 0x18f631e8ef49f87410c7e191f0a21713bc25641278982049a054c4e301ee049c88580a9229545962f9904ca283236426488c2a2730f7c6ab511587e24842889c01d00320392885c0f7024e484401d80e4871b0e346ab456ba36215aa5f7c3e717dd44161f384b692cb44143b348af92ca22bc05d8a12a20b3eac04750f388d6313a507c0f701d9258e3498300900f0a944034073812a01ca455c8ab141d22a6454898e915722ac05d8962941b03d482448a9915202ec50650e38d1212ea86ac3ed07be41226afcd5f0591433605780faa17b051428d49d78e1629ba351c6a90d46275a859c709215b1c0455950a38e0a2b1284fc6f70d6a280a7afc53b15bd370606480d90041247e0c3891e9b33149c7af488f9b32223a076c6bd01d926360c391b8801300ac00443e1931a370202fc05f07c142660d6921aa087111c82144e98a4e13a27cbc4ef1f2d15f635e857c81173de404542458afe09124fcc09113f105f614f817c9aaf13646ab507f894247ca5f3c4d517cd40963179024975714845d5507d82da2f0a837c16117d927ce31289f296c7188c5b1505f9ece00741408f24a0a7149c8b24337868a0cda823c2bf231140961a49114980f0c348824bf3856a301a0f4c60503d1144e2898bf2a047078c0f381b71a453d560238f54923f024c48f408f831e023a0fac25103e94066343909e9edb066437e8f6c97c313bc5f050098c5e2b5a447c15b0c6a223a4d1c293016d0ba635982e8931f268c889898e9ff718bc14f8b3722293f9e146902a9f5b191c12e4fa9869634d2656c34b19593e5e06c83bd093113a627484968b8f0d2c7bf85c69f1f139c8ea4f8187b21af423584b49da714ac7694f5f89d63d7a4d3c6b71871268e22c89a30e06269a7afcf7108d642b46274ad98a4e2b62629c69d18a516fe1a485be891702ec2454f078176056277cc58f1f263692763cadd026223b2589cec71ba2094476a463d8c7a2c5c3218b1c8c7b18f431f8b129deb2c6c591863b1641265e0e581cd132d3ade2ba83b90385395630f8e2f8512186a6ffc52d09291e4602f87909bef2dcc84b4a618ae629826d3c5e322f1369615282c89b47117c7d48c6a970b2e148694da1839e2e1479b42e7839e178417382ca86033e5c1804d9f9d0a0c9c74c4d9d868e0c7c16986890da9059620181650c15366e69081229b33189c4474bcd86c20acc5e640b58c4a02d26cbc0f71ede21745fa91a69b2b07444078f5b1b2745042c74d91863613926c7c1f30ba1363626190e29b170a7405b4b3783c6079c3178fc092c31c4c4b0420b84162cda6c4c3a315c534ee36291509a3f06240cf4d158d260adc15a8fdb20792b8e1528ae299e30ee468a4cd58bbe3ada04ec44b013932c605d90f2995b0c5c66e4cab8bfa4282634c31d1d511fd626587f30fea3e843b383cb011a02240cf4c65889a155425083cb1f2a132a625c7c90e460f2c044901e8013002486b4c3d81421d02224c449195930ae0c0804102fd060e023804303053036055913897f70d243178d3497db029c0a34bc3808201fa4d2c1cf0bd626925b7c70914bd2db6113900f1455157e37686f10abe303416b42218d3e358c792869681db138c07642178a762bea105c2210416085a59bc221042e08240fe8d3a95a3006c00a81e4946f2ec42d34a1d943a3aec74081ff1b0d28766258d51043239524efc6db18791dd66328774920f0d346b182d68b1b0e8c2c648fb868e2fb246dc34723fe011c8e645cf86a205fa1edc47507b612ea2bec57d07b6173a42ec047007a04a241bc5a50dde2872419c2ab062a3d82403c1cf1f9d1f3e1ec902a8f970d345fd47938dde0dea3b6c53715851d66564853915b91d3619f837c8c971a6c77c45c786962f0a2dfc29f06f516f615281d11cba08ac85d81550591157e1da83c509263f82065c34d0562032c5fd45418d3e3d7a256c3b711b511de1dd84990d22070a203c6330b510f4e051885c867b17dc8eb42fb8456347a17bc4c521c50bce0628c7485bb14bc24b83ed1a250a5e2f58ae8846b18a4120861e83e71a4c34282fe827718ec2b889de81e3029c8fb40ef81363f2a05bc34b06fd02c61a391cc813b0e24655404f8abe2312003c09d009e0a346d3809d000e33c41088d8f043e086c6d28d9707ce0fdc1f78d9d1b3642f405b409d9b2a03c46d283e7095a36740788da507de366c1c3809d1b4e113c09d800719e201341e68fc9050203bc6cc8d8d04fa025c05840ef9b3a03c404e8da7089e369409d800719e208241408d971b320fdc1f781071b42366c6c484a5070e0b940ca80ee827709fc6c880f11b4a02746d385b720dd03c6003875919e1001e1fd8da501e2364400382071b29001e003840681e33c1c003c3fb1b4a001c2d88806800f0fa46ce844f07e2366c1c383cd0f9e3e040038d9101e23bd46ca8dff1b120b9485140f187f6369484c82071b2609f46ca4007800e218c1f48d9d089e0fc46cd8387079a1f44029864b1b1a03c417b83d30e7903c61fd8da504fe42947fd400787d2367422783fb07e2366c1c383cd1f92014c31c864b1b1a001c2e980f1007a06d4010857d05f6362413f8285031236546c98cd5202903c631c83fb07d2174c1fd8da504fe3fea05bc44f19aa02dc6c9805f009e368414590a51b320bcc6c484a5032a339205bc285009d) (q (ReplayFast.packedGroup 6 0xa5c315927aa56f0d1c9074f6d88a23db295ac0d71ac54ace3388590a4bf0cfc92f526fa31e49ba958c4ef18894abe380895c8f9f1af43e752ad80d636c24e8c6a70d5227426ccc5471b311c3605d870ca54f1c045815299a4fe3012936c63510b1492e3808a009d8f3b1c520521d8a5e0d2c7a880d5034e061490e817ea15b01ac05d8006a1231b148b5504d8e0240ae38489e69fcf492c3ce4e2b853a0dea6afc3b31221324e14292a6952f179454b48378086011c0c2477d8d8a4552366c52b1e750e5e11581311c550c563198f2c85234a6414885ed060717949364291852215cc35f83030556176c18a883703ae077c36686e10dde324c90783971fce4242366c3030522176c2b9883703be075c18a86bf255a168c27a929f17ee031c6af4303a53217b42f2926d06061b3495643038522176c181904c8d9b1bbc2b5c31718dd0c0e18b92ad09ea0a4476e83af00962fd42b986bf0d36176c81591b10ad60c0c366877ca0573b7402586bf0bb6078485683df20554ab694c8d3aa557179458c52a9803e4aa2930c5a70b561a4493052a9803a00647b78633253d4a9e13f82729e0b17b47824837862a20da94cc45925314a9678192a39b8246fa3e3c7c700c9293626484c514994a86142828d0c394a7e2ed8fdb1762168a94ec3bb21714a6694c929b8e021c242f28aeea52b0eec2779294a533176c14892978ae61afc328920783ee17425fbc3e3015e40aa546ca8d098e29f2181c0f30d7e0c0c05781290ea2481a3bec0f3060602bc3be9089025122e65fb88b8a52b176c8de85a30d2215e491652938d264a4a808c69320214a4e3428300a02340442d25291818e3c42947c5db251b475c14785bea51715e46e044ff8ae213fa932c4ef180a499462252898a3e1bca570c5e515c14a1e00f801903c94a1600a8080a4d717ac935429185224a02941c70915dd4a062f5870124d5245e1a5891685df0bbc563526b8bca2c0a459cc2b01023442148c291062e1afc4594291852249aa93fc46d0a4249f685e80a70a350a46148862f24f7176c14e8480a4f30a7433542918bb61afc1488cf59a2e0a1467a429186ca1afc2ed829d0ca207dc14885d10afe092a532c8df128201ac5325277808a06127fdc3491ff50a5e3808296a4eb14842a552738d3a1a5c37184968f8f1f1c04542978e120a5a542c5150dd21a5a2abc55715090bfe1b382fea4e317ac4a0526781c6499a92ac27324aa09da937c6ed0cd5215e2368856a4db1c0458c526b8bd62f2a63ec31318f949a614c837ea4cf033c010474d86c21d326c7c36503ee363c1c05265875a37026c7c6bf05020a0c6c751a9856e46a25e5c707179524ae18b85c690af1a7436e893510ad1eb68d287ad1255357e0798128890f117c05d8d5f090d498e1ec8d56a4c31bb424a525f86c6262a92ec309035a40e2269c4d321e540de3169036a4b701ec2988180a4b306ac05b52578a8e42ba2e3c1ab0b8d1ebe11587aea4ab010c0f351e3854633525bcc69d23c51ebe201846502621ebc28241a5a0121a742978345034912f61158b7883b30d3424d923108e211bc0ec84bca4a714bc602849708e2431a928c2a522f5493e0a68d1094ff29fc3d5524d81f604a2925c7ef1711351610d8d44a49304c4035815c810b02147ea80430169491e3898696a48b1364602524381b630121d8c3b11bfd43d606e90f4a4830e1c1d2523f863a0d1c91ec1ad06f92f6e3188bdaa477189c5edc52917b548c691882d69ca308541048e50a47307ec59e41a593be056a0d0c1a5010e068291bc06b04b93c7678e8b889d5b17847564c018a42300291ac4fb083148c634a849aa44b1a6c3198564a447021c80f4f8b9f16023a697c2031a5d487e35b86d48a8318bc2a0518984920cea2dec80d102e3ffc3c7879f0b79418e34986892462175262dcc5b0d2a0c741a39063231148766418d9aa3771c0451551899f2e483c1d69224a0c70abc62d43c18c620f0429690628da313b4368447789de11da856c579036a1692766c28504e1234e38088d2930b1824766497992f246244c2504f8dd60e0a7acc06b000d339649c89ef8e0224ea005cce50016413a351d0ad156115f635386a2859b149c24e40af87e206d401e83fb13de03fc0858f592446487c05782ab059a483c146857d01f53d6608580ff036a00f485280f3239e2ec47ac49ef84fe0a2c4f7810f022a0e024f7c3fb13de42940da828b07e200f48e7831723763d667ac921893df0fec1f881b5007a488c146921d0236043c90f89ef24670f5c6b1521d836a0fc41fd9223051609fc90e5231851a27ba917c48318c948b66e08498a457120c01a83a8a4531c04913c70714e14896781920aa44700f40f3857324314886239854ca43f484416a86ef1db9487618e8380a4372b0c3808ac0a42306d423181e7069a0b52903c0ab018e324c0f34f599eb21bbc2d151f78c6615aa8f9cff700c93eee84b8cfd0b510c6e18d86bb1f7547b60d98230a3ab18a42c1823f0c394736348912717fa14528dcc1eb15e1469e251808e865f0cbc059518f851e0d728c4c9950a7a25ea177c2ef15d116062c085831b813d767ae86ce90b31a7442c5179867e0cd25d5cba117552aa60e68aa8807f00fc1e348a18e062282475c8ef0e0623aa795c4a523e105ee0bd81850a4a053277acf2b011d) (ReplayFast.packedGroup 6 0x4bd61dc80b491030c744404fb189ea3ec2528c92700d62942979c1d725754bc61dd80b4a5df130c4f252bb97624aea976c4c314a14bae85083ef01694ba607d81249d2f235c46084c311912b465688e9693af275c52e4e8783e208ac74352e78bb627cc14b52e595160e8c52e527da25e31aa7afc41b24f92aee7af8a6e945b28b45834a9995762a642618aeca5c70e8486552e188c244c2606c021181a029425c52df8c9e187296ec56d0b7121663138858a5b719342bd9156a2630e8c898858ca4cf0eb493352d9887a18da516ca2d045624fa51aca35148538be1ca8e5493ef189c71789f68e1f1b6c38752898dba4a2242cc6db10b14b5e311861b8c9e186a5c8caa309922be2567cb91159d4b5626a83ad25a70f541fe52d18df64b3e3808b6ea573153c28b4f5f87462a8229dca010e0a278a10bc53b042e3d7c29b8ac49efb0e6425d4cb38826261a4a7c4dd06570cac6598fd10436253a39cc709137d1cd60c381890e6a3df439c455f9aa63da2061c09f0186462a1e2c55f078948c624a86ed0b514536501870513c93b9e64b806522de3de275ecb3b0e893ace2938f2c9aa335442d985b51dcd354674e85b11d4d25f64be8d470b62354274bd08f0e2535360fe8d4c9d1f0a1c1bf47138e26187270cc347063e0e0a4c2c27f05160dfa4bec5b312f925be7268dbd04a63a12195c32b040608144b7432b86563af44c28ed48657082419542e58862106a170d14d05c2080c1048d6085c3352c10d8e9085bf0b7c1708e1905ca3a8a741c3730821392e13f8eb29aa71c1c380894a9a93086c10a82091c950cae1958d670c12354a012c027004a001a659ce831d2e3a3a4a7c94f1a91068e04b81a2805f32cc0178390a2931c0c53951358e162aca3acc70b13cd14e629c87588edb1c0c5014759955e2be429e87588a7314e43b68758a23f3b9c75385b51dd535a636e8d68a23313c48a44fe18a8e2ccc2398fe0924302ec1654883910602ec49050618ce21222483c1db0c6a0b5c4838693223d241e0ed82d7120e1a4c8844b3f967e4ae2819c4d908d637fa716c5710c8638b27f0cbfd226935c62908aa69ad318cc34d90329ac71b748194a47952a131455c4a458de21bbc83043c5a23248c41e28fe092e3291c2638a4492df35a46b886091aa91b26364896f098e25c211ec0d5068608f46e0488183b60d3444082d3075e0efc6b141d383a6241a11ec2b9047a4b365f6833a8f97034c29581a9069e05fc64180d30a5606a41a7818509ea1f2c09284531a412f8629580d517c11f2e0ed80cb0f961a4c1578fdb080d4b2e2938aa6a59317f467852c7839e303a962cd6305a5370e6e18588a587075c7ef523b8be6443a066c0df019a2ec2866c6430c19286e0488a1aa13f1a9c84f41f5812207d21e1cd5f07852e9e4698ba69ff717f47fd47cf8be61f3a730c6db2475357e2bb8d5e85eb0bd486649a58622269250dc031143520160c988048a8711342a14deda36637b268ac6251cc122e62fe8d14916f22e426484c7116d49fe20d927ea4671b143809155237f131456150b99e0646fa471c1ab0a5646dc0538d108bcb179485c45cf81aa14bc2e742978e0e0a5a11bc4db046d0a5e961829711c547363f191b700c610b278ec0db1ee1179606a830387e2426214bc2970bb61794962910f0605179614882971fce17949628f1d01aa473278ecfe70bca1c04365829705221b1488182a322aa2b0c8e680b91e3947361a584f50a5606a42b48453236e05fc64181250f52192c69050f384d20202864c4e70f4f31143d39299075a106a7c0c4d51f012a462f58a909fcf0d1c7a6c31d1b8b48fc1408f489a37176c919906293eb2b0c2328adc92f71e7c30748e385220a5c925423788e6151c11b45e5852e1b1454b8707052e238c2f286c521fe0a5c1dd86c512f61354879915092f70a5c3629151052e0eec36285db09ce29dc6229261062202e40e382cb0f2a1fec3808ff114e22b0c56e8ad90a6a346a437c1ad02591b2626484c512f5179638385e5052e0a443628d3b0e021b2c36490ff22aa252c50088ed14e2484c05d806b0f3a1d7c3f7815d17123d340978ac310de2b72471c70713ea238a54bc45322a1238e471869d0bca0a5c36280830c6e1c0436490ff22a23fc44a58b0d11da29c42738527200a07440358a411b6608ac8c98dc491c70a5c2f288e313eb114c96148e38d8a1c0436586c921fe45544a58b0d11da29c41d181d11961179638392c72586176c3198b8108a60a5c7f384db239a443c864831113ea2a5c2f2921301761e7438086c90fde3d3456e45e58bca238a4fac29113e93f9e14b82910d8a1c0436590ff22aa2b0c50088ed01763f9c90952c78e0e0a5c962c7010bd62c32961c6c5052e45424fac5e513e9473659985470a3e3a548e685a2a21f0f642b987cf051a443a960c12d014a04aa95fc2a31371069636f81a4a2e313545f24ffb8776287a4c4c5d321ce17441ef89889e5301fc7fd4803877a011c24e42ef90060bba4f4c6a90d4a27a2546ca8d09923ca286fc3490c5e45c40be4557a1be155a4e8c6a513a14af634982af05624aee7ed81c29e6b118479a429788b20a5a94dca9b09922bba570c5eb0d8a2b8214bc29725350cbe19792b990da0b5279dc62b0d363cea14bc459052d49ee4f384c9139943d687a82d6852f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f84469870125362aa46364d9b9a4204548db499783e61164383924b0e02252c4d58b0d1632265c8f14d69851e0dfa689c4df215d32ae36288fb01a64ab25f0c6c5102e1e7c380927b1b761b4c7a28ba6967703e41804aa781a249da544c46b09b203dc1dd8963246128ee23584d9245920d62ba8625204e187a125c34b062e3e72066c691019a344a0f9c24b03e624ac362915104960c5c31585fd0a464c0c8d68c170d0a46a47ed41f384960d940f94751a01e3c7c142883489171c0454641f389161b14125831722a218ac2fe8523182e07ca245d2eb04961d441b0848b0776149c55390c9219611bc20f870c8917092c245845917b626fc4ecc70724651d4624584c10ea20eec293930a8ea3122c5ed824b09821d42245d2eb049628ec1dd852709ce2a9c8658c4508de107c24583610e19122e51d83bb2196139c6228527154e092c245855104fe470c1bc8d04891728ec1dd90cb0d2216a4377848b04951d463a889d894772f6c986845913c320fc3964751862e06b43a883f1262e21ba4ecc24b06ca121412549bf862e06b40544953a5323014622838f24fd115e236852108ad037e297801501be431a48bc52f122d240e297834b062e03540d3817f030a3dd46cd45afa50a16ba459c1ab0a560d2c459489da1123eea396c7010d8a1cb241fc6c5062243fa41ad12305f91d461be86ef0b5209fc0f9472d8e0e43fc8aa866d11d91c362758ad92532154233bd18d00c919be94985a48b5f06ac29588e3249d132618b837a89170c5c7a44485835a0c5c1c044579bda4ae21b8c34b1ac5092e1258bdb08ae12141888370890b0c3c125445797b6092c24593188497115c33785af0cee132422b869b090a0d2c3158d63231a46b43378bdb02b6092c384895313c226fc4ec89031cb226c2337c45709164c42264c457099232ac2d744c98c4a1b6c386848488af1b14242845709922f848a844c98e0e1d4444e86331ad24bac24284570cde0a8c986869b0d8a1cb4203868b0ae61b34264472da5d6115c6b48751113a18cc242866f05464c3434d86c50e5a4594264ca890d5213245788ac915d611840f88571237220d2396c6cd07e20fbc3964751890a4bac44e86330d3619bc6b4918d261a1aa4367883f0f421d443668a3a8ea31a2c03284071b9e0d4c1fa8c070ea22cec1b7874a9ad322742428b9186a235a244ec89d1477115c69d489d913a121451d84570cde4c346a9860f233e1e5426087fb1da61c0438385351cc9227622b866f261a2e4473d889d233d39ee5c884570e0e4bea5c8c4570cde4c345c8919f09821c043838aa3098a3f82732ca7115462c7c79a8adc9723115c6a94a3b890a115c44fc87b1a7522763838701172121ee31286db0e1b1a6c36644578cee115a363c4c9233d115e245869b090a32ac315834b1ac61074337930d0bfa115c38489ef0e02072c51d8e7a891712141a5848a8cdf19bc989467782fa17f414491d68cdf2f6c242834b1726122e315869b1e021a2c2914485891612145ed8e6489170c3c242d30f090a122c38089cc891719dc2458485261e495c33b8f89235a07e438080831496230c49293151535121633b8485091740945b89302890b121426492af261e19dc98687010bfa1164041931b2281121624592af263a19dc7c4930d090a05f4113866d113e22742b886a50d9e210441090cd114919b605d866c890b4abc98e86771f124c3424283a1260519b633691210d9d122e6558676890b121442086cf0cde1a94386889c890b3d6c3f4848b090a1b1c43d52af97b64abc98ed31d24af2f6c92b8b92a63b495c3548677261a4c7436788411eb6484c2fd531d89924c342fe930316e240942fd931b8e0224ec52f806b039636da92bc4590ced43b61a98b8a8cef1c1c925930f0cee1df2497c51f09be495a33bcbdb0e0e0bb497587070e022c7c97587071a7643b498687010d52484c3cf88490d9e130405d879d0fde2e24151892f26362c6456e857108c219da98dc4c11fc3147c92b8ac2925f45741d08853125e3f8456153198e0e0c441878958a62f4b0467e48538176214c909531583e2072c0358daea6272f6c88153118e02273a8cec51f23394c3e7fd930ea2bb17cc8ae48f38e1223ca7d6cfad0f35467e354919f0c1d4c3e69d85270776139c985caa7188a154456c4ecf861e399618892ae9ad739946b582111d9d4c0605d88a4a593105472a4bdb91022f6c18e82d88487090c92f50f5869e1a4c2bb857921e92f6e8ff86c5255a4b24980868b17b64542956c701255a0c3c98752ada6161c0438492ad1fce297a956c70126221c2447d831d1fce382c4fe893b039a4ab2988cfe7174d4c2e18e930b1d514c3e7f3902aa61b176c8508296a6173f9c95e9150a6131c1c52053078c9a345c5b182851e66174a982d027178d491e36d9246a60717f450f4e91841a3a42980c63122214bfe3838a5a95fb3c9c57e52c3945228442618a18855f0d3c15792c2816f09fc05b52fd8bd229ba58ec5e916392a4e54985e915410ac61a78c5f01a6069c18e88fb05620e0c0bd90f3808643ca97dc709126d07b620181eca3bb1acc0f885e123ba33aa196c32d16ee4be6113898787fe261a491c923124e130c49c52f78e0e289a704c1f9214a3822976d2ed14b9295e3848a56a5df4bbc4e55117a22e2a4a977d2ef13a9) (ReplayFast.packedGroup 6 0x292c45f8738949722fc857496d8b7a3d0a479c8bf0e0225b245fc5eb117d1ec63d881e2917f3b3c38088bf107e1b145b68a4b22a2078c0e387090d8a413447982a31c1a2fec66a84dd1e8a2bba479c6c5209a45ac1d18fbb11e5292e41f8a4b03c613145438c529e9b0a9495f4c538e0e1b145008e0d1fe12a1e0f184c50692149c14f8bfb0c5e314c3468ee71f35292e41f81c70d8a116452548e98bee4a3245fc5eb150e0c445438701117e17ec41f81c7114a3d341518fcf11d122fe45f830d114922fe41f81c70bf6229460787070f36204c2c983a308b222fa7a6c83f098a078a7a2c5f7260d395e5e189d29a7f14f469f4ded874612226cdc69d08da2fcc9324cab89f63cca5f0c2851cad23ce9098f930b1920fe1318311107e23cc8ff8b9291e7098c41f8be111e6366c362883f22a12f86131883f17c247fc5fbc31117252dbe311828725bd26563848994930713ac88a84d2907f098c4c191ff08b220fa4aac31112a9260e5fb834716de0a644c14bf784c62fdc98c4ca783a201ac6db4955861e25525fbcbe124ba098a5f0c2631d9e2dbe36292ac8563457c1584a858ada47720e9c01703a529b618592c6920f17dc96d434d869a241a532c49f213d0ec623783b094a71b7436d8f3105c5284e1a78fde93f70a7c86f49c587ea2fda4cbc6dd150906166538184916b1a9c36742f7867e412a131c1f305ee098c3d8c70113891b1e3d88ae284c7098c363870119560bdc0f988b511a6073c3628f77054a3f3c26e48b583e6234c3d8c6c50e12454426e8e0d1b9e279a131c2630bca1ec46f68701195611647a647b184c6265c17b426399561c0417b86c71bda22d413186c5039e294c98482a51f9e3fc2131c5270d3a40143d886c50e0e3fc47068a01201e0d841318484916b37b4363870119560bdc0e788b514ca284c4fd82a51f9e2a7a532c8b514ca073c3628a4b93f6455245ac8b5149629b405d856f134929960e789fb153e38346e789cc93f70afc1d18593102e1e7c60789fb26020b2a363c70119560bdc36d862917c21b1c7a28a6515ae2b8e5b78ae31eed3d1636386c522a21b1c3808be119560bdc14f817d210a089c7a28bfb1eee1b140e78f4f0e1217ec09891589eef1c245154f4596de284c571c6c5039e2b8c1d1916a8d8f2f843808cab05ee13147a28f770d8e3d369848f4d24511b1e14f86c69eef3d1417b84c517c21c0465584592452284c7a6c6c5039e2b8c1d1915494270afc4578a13039e0e8c82c4f4594ca0bda5f0c70103e62f8417b823b02f93af620c82349b9f0c5c1b085be938b176c9358297138a19348eb4cab99561b148a882f716da366e812831d11f641f481c4cab96da0bdc1a48f4c938b17ac4e24b6d8d8a39943694a6585324212529c3490c5e0a7c0be902518a60a145a78ebd0e95273e18b874c898b1a74262499785320d8c92c4983863a3d224bbc66b02f20fdc24c46c78c520d247bb9258898b1b6c3148eb285ef1c042628701132e25dc36391ff05ee1a7414886c5130635bc3849151139e0d2c29781a513be28ac9288af4939f25dc4cb86c705221c0482389831ade1c2446c806b139e205c3c7879f21763fb45b649cf8e1223643629151208e31b457785f701064c6a4c1c701132e1b1c8ff82f71b361b1c4cb870112ee411c6e7870701061164476806b129525de36391ff0d8a1b4c36391ff1cc90bde17b84c58e1248a422c8a5e85ef131417b9047052225dc848870907462b8c8998a2a92ef24ac262c2f7052225dc52588b50e1219b452f84c5137e294a4bbd04705221b144bb8983139e45aa4c1c291208e25dc4fd879b1026260a4fdcfed059622bc18b81ad0e99260e70d83a3211125de4928887074602ec82c42f7852225dc47f896d07461c2470d8995102a1fbc17b898312561c244df8994932f07cc36389970d8a24ac5d3499783e61b1c3808a65128247fc4cd81cb0106252e18b8db0860311ac36080f71aae3e5c18083d517e91b1e0f989970d8e32ac4a549c58bda2c324a5c7010bd649c414b85db133627c40e585ed0c1e2c343cd864d1a2e188c323822713f619aa363ccab03e6265c4a586c711a61c046b787090d8a265452f89e70c1e4544706879b15ea191c36d8d170c46089c5bc90bb00d623624bdc6231a6a4c1a363ccab0d8d1aa635489e68d8f252c0f9870111a635bc848897b14be2714363896c92f70e8c3848e1b132a279c4bd8816939f0e8c384899511b202ec82d494b99561c046f68aa912962b646cd8dcf08b248a44e78f450742134c95885509e8b164c44d88171f3a1e7c7a24dcf88b2354a4a5ccab0e0207cc6e7894b08b23f8470d877d074648a27f0c8170f3e3f824a5c70708b2252a857c45924514226362902788b245527f0c6c50e0e43fc7a2924a9f7719c44294e7b8746164a4cbc1f3250239ec4cb81f318b61c0446986c50e1241343698aef208e478a7cec89700d625b2780cdeb1c1636c273dc701132e07cc3628c5b1cf637b45548e6908b2180a73dc99709d6316c3808527093a426405c8ded1cca2694383856d08b22c62732c6c51cb3116487f4ded8e0207cc6e7c70708b22c3224ec3f1022a12726cdc0d50b8e366c84c49979956265a5f0c7071619265e0f99281132e07cc5f08dce90030d2c4004dcf932e1c043628709209a1b4c8cf893a97c3)) (q (ReplayFast.packedGroup 6 0x36da3c6d14914dd121e24387ad0e12121a337c8b92295121e67f84870d820c2407b84e31b2e1e344b18522890f33fc67d83090f1a1a6c2fe862b1066115443587eb0fe218e42438a8b14ba2bb4579899312722ac457d85711a7e2b2c1b888d7010602ec03580071bee4c0c33780f319f9121e43587f10c7211543f588330c561a6c2438371042e24cc38286fb09ba304427f8b1a890f20cc243486b8bfa4a5a3f8c62b0bfa49e23f5c5fd0ec315d45ff44878da621ac38289fd22d6072c56280bb098631ac24387f1054a1d845218f1f0fd61d32419c62b0bfa385c23b91bd25151eb618890da8f4b2a2426c8d968f1b33ec0ac8ba68eb711b43ad47858cae45423adc6dd0d3a24d47a046f98bfe3bfa332cd2d1ca2353210ac8df0cca266a107c20f04291aee31f8b088ccb02ec54a45f582b216f687b87050e162c320acc15901620c061a383091c960d9417ec7a505f905660ac84590d7643fc1848b8302b21aec41983090b8e0c0422c85db035a1aec2c383091b1e1772180c1ad06020ca64c189be860311640e781ad139e3ddc7b488eb12da3fc436d83010652455405d8da50f36204c70d845308272aec3818b2a86532b646cd8550860323ac0e7858703c606b430189a91c7602e405d815722aa36dc7e9909882b31aec0ac86d2843b100c73c4159843a069c4e788330d760564194821d10661aec0ac830922a2092c656928f06020a4c1a981cf10d617d48b584dd0ade104c521911d0f59104e3828a2915620a948d286ad08be288210ec21d06120d8419f86bb1c56454210ec8330d76056410e832986521c142f08be115d90ca65f08412843b1aec0ac85db0612314c33288330d7605640e789fd10d613742de8afb14520874152822b234a1e147ff880906521be48c045bd89ba21ac0e7870514862b1488e821d0b7a095c65a87890f0a0e843cc87fb1b4a2e9405d8adf256245aa332c6bb02b220cc2fac5db22a233d420987050bc22bb2209c5e11635056635d86d319fe056414e824a8603069c4e79039069614bc06a8917120605fc31691b319ae17d20acccff0d7620cc1848ae3082624e446b81cf06023c7c8078361067e273c09782270ea20dec0cd829304ae1e243c688110ebe386c0ac8f07074202e46008a8a860324e446b81cf145225b426e830122d602ec77c856d0eb50c06180893911ae28a44b684dd15f6073c55886ad09de19943adca9715d91996152856d18c63be423280b9180a3042209c1cf13fa1c1433291690176104c5e68f1f139e2b14097819b0eb631aa209c41317ee2a5e2fb8cf48ccb21ac4fe858703c62a5c4138361067e1bec3a8837b010634d43328ca6952f073c2c381e306021c142778d2f152e301405c8bf69a5f1c1452189fd1822085c2a581310292389254ec3a3153933fe35d915099eb1afc67a4cfb89f23d5a35dc3090d763ee210acde9043633ea107c20f042a33fa696ce511a7107f60fe8d491a5e34b20fec20f03fa08546a04f7794861c0c51f49a9a1fe3da40e88bf70e0628fc58b856d13512fde5218bf716353d3e5138703145538be3778382935326a438e8ef88827253459088ef135a25b4521439f8c4e38bc209839e9e93461c6f6496d83a225b25fbc56d1df101de1a581a700ed25d64c990d912e92cae53983a31549293631392c890672fdc6b78bf71656161c8ff91e9106602c414885eb038e02e462d8f4892e329344b84f498e021b14384916b1566297c5c483a322c12fde7a48bf71656161c0f18453107d3d264958bf69207069c4e78fa922ce240a7a2c1e3107d396e31192de9b9b0a3c3894d6f86ca48fa629d28d22a1173e0d3869d122e03542e7807504ca473c78c900f23662fca5f0c0f707b203b4910913681bf01d406f4b8386920a649044b2b96562db6184834905323d22595cd3b06122b8e1b285be952f1b746cd47b189de035492942d985b20ac2365c2250d8e0ac42c382250d8e0b661a580d3063a069c16c807718ea2caa363c6c70d961b1c2c38a870f62098a543c4530bd51b1e76786c694b323cc7aa48b38d06426a03bc0d100ed1b1e36288b322a2115436348b388a61b1e36386c522a222cc2c382630f461b1c1128a590e02314a52cc52b069606ac41b81e723aa0a3c141925891e7007c89f48b38d8e440a19bc8f3066d16be45985af02991b1e11285870d8e14bc3d1829f20122004346828f23ae26561f783f709291b1e52b8a5908b21c04363899494b3089452b829f04c6200452c870106c62b8c4ca4a598db60d2c29581ab20aa20dc5b3864f23a9295e2c387a383c6098a1a0c3410f45292e5f08e5a8f071e0c8f648f38492262a45fc455152d1dd663492b511f517ae362845522a108962f58d3b08a608922f5c4550449177e1b18b82844b161c11285df259d08962f582250bbe1c04187902a861b1d7c0ae42258bbe1b148a8830d0bbe20fc45f870118b60d1c0e3831d1c9623a4362829f250615b43ba904d22d607c41d1822500aa0c7465c83ef1d350cf6326833c917f0c343808c5b061a20fc94390210bbe35bc69286c513fa45ac035831d1b991e8e8c887a3055a4b322efcfe7061b292c45f830d0bbe1ce414b883f150e295a186ca4b117e0c3439cc70925fd0c3652588f3117e20fc0e3873905460c3466a8a57150e1c247e78a58950f193419e81e28e73) (q (ReplayFast.packedGroup 6 0x26da224c3b109220f7c7508e9d07de3a942248e9508b616a439ac6570c0a3a743278ea71aa2113c77945a9893e128439b444987de3a941f88d4307620f7c74e84911d42124c024847d1d3e1124751845b208a30fc620840d1b7a334c10f89dd1d1111261c584a118ca103471f907d1b790ee67ca84cc876f0a5c4c343b189de0ee474e83b7076214b474d8dff188a1a1c348846b0daa0fa41ee83e71a863fac4c484491e5e0a3c7518d0505dd112634386d508d6384c80c85a9089238fa2d4c54505de3a8a1dcc4ef1d4211f42d48e3f0e6a3a6c6ff8c45070e11ac1dc47358b5238fc2778ea108fa10fc2178dbd1d3e0e2c39a80ff1a861034632849f0e6f153c7514735885e3a7c2d48e3f09de3a84211847d1c2612941c58c651f863a8c399c4fb0a991b960478e268b5313bc75085a9087e10bc6de8e9f021e03f46a18e130d8f1294206c40d13f116a67508e9b1bfe3114235854520de03f47518e271c26128c77a907e8a2703f471f83b998ca0ee2224cea1084611f401590510e421c8c7d187c1074a003c41684a30773152c75143b3821e38fa1a6c0a301fe384a199c15309f60c9e5f68e26863f41dc71342f390560af612882891d090abe0c681891d46384c255907284f32ed45d986f283d70564363895481973d8c1bd4077863e3ef2039c68b0c6601cc1dc85a280e71b8c36e86db00ee108c12680cb050a07ac12f859f04ca0a1c1448b4707fe3cc41fd87b91f8e1d4c3b5874b0e6e1e2c2278031183601ca0f5c68f0d161a0c34683b91675032e34591090dca01dc31980cb04f210fc64740cb8dca1b8c36e868b0d061b6c03b86330b3e032c13b8b470cd20a0c79883fb0f161dc413f876b0e920a043a285d90e6616dc1938a328197167c36e8077084609340658fc507f63c5403287530ed61d243b98781051e0a2c1c484490eae1d143ec86090f0506ce38481ea819701dc12680ca81bb1cd439d40cb92fe3f141fd80650ed61d243a5873b0ee60a3c0c3809b0f160a2c304844b03661d1203bc1a701ba17fc03b8c7506a2496c05389c5055e03742cf90570a261654065869b1fd6114c8178299072a31d41a8925b014e3f747b382870702480408090a90d861a5c19982bc80ef0d4431981a718ea496c053807717624442157c5310d360d4438740dd834e0bca065c63303b60d3406590f50b5203741d982af00412dde8e087950ff63ffc5bb92f916fd2e1e8cd917283b314bc07081d8906b17f475b883513e52e0e141917296370a5430781cb1f5918de22c8636962f16443f7906095db100c6ef498796361c0c58b870508b22bb2282c227130e1412272c31f09c92db604b8ff896771a6c2d486e10d2d2c2e40a80b923992c2635986ab14052546188895093030c2c187898095c7144420c4acf97622442558c49f20f52a2e52b815a87a326dc1e88ee30b6e3a6a544ce6b1daa09546e84a63869e148a52bc247201d24fe0f18c310c2724fc30981cf11f91d461b083170ea124fe309893e949315d4884834304822e1c659828f131528860ed8bda933b178c14a81f1133a183a174c35505d1177e311833f04820a7c92a82b90bbd204614a89da8f13073c88687890f32204483886731e6d276e0e5865a939f17f43b049c583ba07540104025804a407a45bc8b71d2d26a69768a488ec318ac3b089a8937f26fc4e28d7d040e351a4e2c21f040a3aba4dfced71aba083474649a988363a547874983838615dc2ba841a92db271476e41fd83fa35624b1c3d720c51e4614886ca8b9f11543658ffd0f22161c0ac85cf04c51e46365815914ad0d3e22a896d03c61a7c1a7845912c6188c6b1845912c625b40f1908f0032106496b869318bd0bbe10b86cb0f220bbc55c496d8d3618ac2fe896d234216324b6d1f90bfa16324b1c15b2325163613e91930c9e188c335442d88be318a0bec56f0746163484a85db038e475c0be90250c72089c0319181177a10b2499c70313fd240e0e889da8beb1a6c2fa48eb9b4e38547c845bb8bc215b42dd44af895e12cc79348d78086334c8be826f1e3521e62bd8eca90df12c4641486b9f463e84253844d197641aa3c8c2ef159d1d362188bc08dff2e6c20d46f9840e35820a3c147105d18c678184988beb18c478641c5838a23aa2eace9d089a3a8a0d9c05103650c062fb85d482b317d41808158872f18f432a8f6911d63ddc7f883970dfd17d60ac830905562f5a1e1c7a50e9a432a0acc5f516da05620d9c1b30f210bce6af82f3078517d60ac85f506121be42fe928c8fe315dc3f846f98bea1be48a843c3a36200840ee83c28fe31b045fa8b3b00411e96319857903aa16a23a6c69110f23c0a2fac5f506122b8c0ac44879aae0f546e043b58a4e13ac9528f03076a12520acc48706120ca40ac8487061224ac229883f03c624ac0d687f11bee0d941be86ef10dd12165b98bb082b3121c18485c702b2121c18484850d821e944df4485890e0c240d6874d02b21fc44358485050609fc13e83651a0a391c1be86ef0de231cc2a8886f22263d7a437c4f51f6221bc079805917620fec1f885a2890b0d94242486b88a6121a3f8cad90f5b47842a844f38776432a194c1ad0b8e0ca20acc48702b21eb42798b0f0fd71c0c22c8b0a8f5b121c0f181591f66266449f81cb1256114c46e808314c601ac22c86030bba) (ReplayFast.packedGroup 6 0x2e1c380310aa641fc1e58ea3011a113c2b08ea71c7e0b0414182bd1d11000661f8c4100023a6c04e8071029e002c21184351b7a00c401d8d43022e0fa407f8ea11d3a384c252808900de1cbc7d5808f1c4e05a43a6408980e2053c0058423013a10d46de80011d3600c401d8d4307d23a7408b8ea101fe384c2528089012626dc71f87cd02c21714372403b93f2024450a400b80e2053c22d80c71b7a002c1fd86691a863a24418824d0075002e038800b1c7e05c40b7810f08b6310461f89dd1971002e752809d08b6031c6de8071029e000474d81031d3a0e1c0058ea1022e350c4fc88310e4209347d08c871d4e1984744803b84aa0944726834f1d09002e0008e9b013a01c422d80c702063a741c380531b7a024c752803100b6053c26083fd1e4203fc70984a50312002c25b902f1c4e028c047813500261d1c3a78f8d1fca1f441b5806d190e13ec1148ea7083a185c742400b873603fc70981891d3a129401d80011d360e1c02980c71b7a024c018805b00e2027406980c501d6054c00980a31c4e23140054153835e072495d81e71c99040e6de814f07ca0fa47508d4313f200243938ea30ed240747138559123d03ae3648974818f1024038c09d00e210d45e1407180023a6c6de80c71a86045c1fd83e91d423a9474e810f1c7e024c0758e4d0b1601c422a93031e4220fc2ac8ae680e339342c583871b7a00c422d8423074e1efc3e18fa10e5e321c0388ea7051225ba075c0c71a860e6c1f48e9d022e3a8407f8e13094a0fec752803b000230fc62080eb08b6040c7828f21158217a42f18ab71fd62a62081c4e1209224442ee89731e12370a075c0c71a8603fc709810f1c7e36f404983e9022e3a84075800b83123a7425285d5001503ae0638d43022e0fec1f48e9d1d420e6c07f8e13094a3a9401d809d18821cd422a841d0836141c00f801d2226150495d9286818f36f40008e9b13f21c847d080c707ee0f9c7508e9d20fe0e1c751810301d6116c32f8ea7089e41144db41038122015472681fd0cd2116c211882b039a40ea075c09d073630fc6208423105609346fb82d10e99031e6de80eb014e389c4fc87211f460294709808f093e00747528fa100aa02740008e9b1972082c06384550cc2199c20d8ea710f234c490a8e9c818f0e6c22d8423105609340638df681d73a946de89f90e423e840488055013a000474d839b1972082c023909701d6040c22d827d084610cc5678e85105640ec126838503ca06ec8cd884724be0a5c5164103808e02740008e9b08aa260c08140eb80aa082c168804719723a944fc87211f4202740008e9b187e31042c380eb08aa040e33086671d4e34c474e839517fa20ec56840eb8e9a116a04ec0eb013a03c60818ea0813b000474d80eb01fe350c01580f1013a36f40a990510a2605b471f41538e461f0404e8dbd01e23a9407580ff00023a6c6a1802b1d3e0e242208bc302a6108c8438e4c888302746de84098082327c0bc8c3f188211020a9c0ff12fe32e204ec0f11d4a03ac07f80011a863a6c74f838913f202442128721105640ec3de824d0b0e162c7268047211e3a14128809d1d120a0c75340f181d603fc6a180011d363a7c1c483e71d3a111c0788dbd13f210942068721093e12843de8ea320f61022078ce9f07ce3a7422380011d3603ac07f8d430056013403080f102da059c71f8e27012e41440c38f7281e33a7c1f38e9d088e000474d80eb01fe350c015838901fa2f0c71f842320a21c847d087bd20fe26dc2048ab11d4503ae74f8e1302a60fdc1f383fb1d423a746a184a501d610348f88dbd0f9a2f0c2e28423011e3f0c71384fb01e1054e7098e9f02a63a842d4803b008e082a0a9c11707ca350c74e8749081a47c46de87cd1972082c2e2815312fd1d261f28e9d093e129c8398ea28e6f0a0c74445a99c2616a424f84a30e6d16a67098e9f00023a6c2d483e91d3a47c43e487cd1fca17140478e270e92053c0b081671c7e36f4018809320c91d261f48e9d23e21f342e2808f1c4e000474d8749084610945a78dbc8e933f0c27d8bec8b5313047098e9f0736350c07585130e423e8c0478e2721ca04ac7188b2e8a27350c4fc8cb9041625fc6de40eb80023a6c015814f143636f40b681671c7e389c7c5905080030e6c02483ed07e20f7c1f78ea11a863a740008e13094a03ac74f840d23e236f43e68aad0b8a054e0b386e481d7350c74e8ea11c2612943a480ea80030fbc024839b000210bc075c38f08b61d841e3400181fa38fc1ef8e9d07e2350c1f68ea11d3e00040a9814f02ce03ac6de8ea3208a10320a9caad1b7a16a420640019d3e0e6c1f780fd1c7e0f7c74e83f11a860fb47508e2700022ab46de840d02a6127c45b8eff0821000607e8e3f1c4e061c1ef8e9d1d3e111c1f88d43012e0fb4750814f01d63a8c822800081d7128428990d6801f3e847d183cb001e03aa3b5cbc31b791d2621f842f1b7a103474f45139eca47c2224c0ff1a850ec607e8e3e8737112474d839b1d3e0e241d8847d09de3a8406a8bc31b7a00c421283a50f7e1f147d0872913f2350c1f480ff1d3a3cac709449187d2350a1cdd1e50762116c224847d0982311420c839b083a3ccc1c2839d092a3a74248849f094a144c709449182f236f474e8e9b17fe0fec32f8d431d4e27e422787211f42)))) (q (q (ReplayFast.packedGroup 6 0x45e04980091bde055c0c3819c820700246f781030a22172424f84ab2396384a081ce9d00a63a8c2ea818d182903c607883f91a8503c60788e9d001237bc08187210e4e3e843b48117029e055c6de807f23d62ab404180190a223a6c20d8ea30baa0e1c43583cb1c26127c5a58c8304820d0c63c411787da3a6c1fb8ea51a623a9c15780c68207025c00491471bdd03c60048def07f2350c013809710960fe46a18097001237bc713818702a2067204ac0091bde05440508ea1012a23340058d4281a700246f78423086a41a46de403f801237bc3aa8717007e3a2413e82811b3d00fe0048def0142061c3aa813709f6031c753809b033e00fc75080d307ca3a72069c18700ba014c22780ee807f154c7898e9b001237bc050803f119a155439f8ea31f421524797849f1d3a113c4db40c7850600947444095801237bc04b8c3d1d363c4c27d898c80db13ec789403f83360024093402581360672008c44d0aa600246f78063005a031c71f85671d42128401f80870332065c74c8e13050e0a3c14080ad1d0a3a24128809500da053c0a28325020a350c01287210ef63e840088b8e812b3a1475080090e5e1cac7e4877b20fe3a6c1c78f131d2a10bc60286051c8e093c6928e4c807f3a8402d800901a6024404a8d431d120a0c13e82811d4e3a6437e85431d360e3c7898e95085e3014723803e81a7128422680531f9642d47e484fb20fe3c4c74d40c780b6113402980091bde0634049815711c103160048def00b6113402985530326055404e8ea10ace38fc04988e0813b00246f780a1089a128440284fb1e263a6c02fd07f17e22332024c11d1a8501068b7883e8013017c74e800900820fa41f3851280831c8c3e0805f1d3a012474d8041001200041f4845308b20f9c6a18bc31d4a3c840158dbd013a0e141ca83d71d3e109453383a6813b017c74e83e707d2027470980a5187e310406286950d123d5410540c580be3a74004800108a62f0c6de87270ed20274709855301fa38fc48f8e2716960314258886f07ba1afc17f40c5813a384c00080a51a66010407e856881570fa474e409d813a06b4000409d8082039c02f8e9d07d204aa037c02b20a1017e02480411d420024000855300be11f42938495015601bc70984a51a321fcc7d08fa310d647c40478ea3063e3a7a037c00100be01240208c4508fa3a6c004855301fa448c71f8e2701fe350c0158097203e1c8c39387c10ed2490448f84230ed5017e02f84530001017e0248e9b00122f0c6de805f1d3e10940378e1301fe350c50d89f90e421ef407e9043066638fa037c05f1d3e111c0048bc31b7a012474d842500823a8425289b71f861f3427d85c5011e0c9a02fc009178636f41e480411d4200042a9806f1c26129402f85d50ac238fc04e8e0f1c4d02764b2891e80df010475080491d36002407f8d4313f21c847d0907f1d4647bc037405f80122f0c6de80411d42012474d80010aa612944db87cd0fa217143ed87f70e52023c26789f91c4e20fc6a180a720ee0fec84b8ea31d4a065c29f829709f627cc1a0814a8093010475080090002154c1ef8e9d00a62ab46de805b00923a7c22383f11a8627e4048840d0e421c9c24f84a10ed23a8c2b08e3f0822247c713886d06ce40c474c404980820fc46a1838f085e3a540048aad1b7a0f7c74e80491d4227e439087271f461da43ed805f08fa0f1c1f790a1013a02940538e131c4e1294047409d9e22039202fc0411d42002400085531a32132c70984a1014a03f475190771c4e247c71f404189ea0002004c05f1d3600246de816d1c7e059c71381870002053c2a980411a8600ac04b884b033d01061f480011d3a114c02f8e9b070e045c7508053001236f40b68e3f02ce389c0c3805d02ee01040a78001187e3104040809d10a209a46618f1b1c9a3a147518037036241fc3e4834d0e2102762a98c3f18823a2404d819f0ece3f2483f8ea311ae0fec57f405f801236f40b68e3f02ce389c0c3814f00020f7c02f807187e2350a02fc553012e067c3b387690e4a017c1ab8e4c80bf24c421f8c3f188237c413288d71d123a142ea805e801301c471f80091a86027400040a387da3a8204ec091029e154c4fc87230e4e3f943b4819f0316022674c828705023a140fa8e8880e306a400040098012002e1f88e9a8013002404880930766350a004c00100123a840058e13022e053c2a98d430ace38fc68f87670e4a27e2005c0f10013002c7098009089201be71380010aa627e43938769123e0ec2004c00b1c2602941d0814f0002154c61f8c4102c205a471f806f1d3a01c421184251d3e03fc6a1800913f23a8c39087271e3614447d08769029a10740cf82470c22023463c83d1093e26d2038c03100761122037c1611c7e002c70980a50062053c0008553187e3104038842300de1cc43b4819f031a062c7518e99096221bc17a82f906ce03448b183990a1e4462038c1611c7e00c40a780010aa601c4037872b0e621ef43b4819f011a06340c58ea31d324074143828f1d3e3f443b74071884a022474f400b8982002c25284a31d3a3a8c00080e707d21584095400b800200c40a780710f9a1cc4005806f1d3a108c2128e9f1e6613ec0448e27031e0f4a044c14f203a05847518e3f00121242038c14f0002154c2e28769011e347c71381611c7d) (ReplayFast.packedGroup 6 0x108c1f483f11d3a3aac74d40258316004474f806110161d8c0248dbd1f961f0c0128e8907f60fc4752804f1d3501260c580091bde055c063400b80763a640c580111d3e01840048def001600366a1804d004e025c7b990508017002c01d8e990316004474f80610092350c006805b80a602aa006c0111d3e01840098ea100763a640c580491a860034049809b1b7a3a241fd8ea5009e1efc7d08d310155013e0088e9f071200246f78483006a48ac1d2858b084643cc726400d80223a7c030818b0092350c1c480091bde120c01a8fcb182a2dd43a187c31fae1d8c1d28423084a36f401c8b4f1a42053c1268025119a3a240068cc323063a12024c04d012e3dcc037403b8026066c004812d00760a3c753403f8142389a01dc03b050e0a041fd8e891d0a004474f86091d363a9432c80ab1a6216c448e403b80e200246f78027050e3a1482887231fca00ec6de815703ea0a04744403b8e463e1c390877b0e4a025c0048def004e01341438e8506a6004474f8931155a0a3c140824d029e3a9c7e88e8923064054119824f001a061c38d401387da004474f83e51d3a111c02980611d360fe46a1809720361c84157880a802300441f280491b7a00fc71f80091bde055c0098e9b006a0044078842301a600ec6a14049886a00fc71f801107ca03c201fc0131d36004461f8c41007e36f421a856707ca116c74e83f907ee014c6a18ea5009e3a9c8738d511a62113c4318b57010e0122027c4350cba193c1c99175083501266a18fc9018a3f2a01fc03f09c6004201fc0090022004c6f7803f1c4e055408e8d431d3600d401d8423020500fe02d8011001237bc0848e13013e013c7518197007e3a742ea84a70092326201fc3e5002100b683584a71ea61d3a009c3ed0023004402e801307c63a6a009c05f029e01741ca802d1c4e00fc7518193001237bc05080131b7a3a84466873f027204dc27d84350831017e0098dbd002200e4836405d802636f4008803920da00fc7518ea11d3a00440048def005a389c050814f00be002a008c03f1d4600b471380131b7a3a841ff8c3f1882350c0088099012e3a2471f8435024e43cc74e805d029e05d40b9809d13ba3ac202ec4a1001237bc556883f1d36120c1dc907e807f004c6de8435001237bc0168e270142004c6de8ea101223a6c01f8083010234840a780191a86233461e84190e7e021c27d892c807f00246f780911d3600d40168e27014201740098dbd049a00fc00c80390086106c6a18e4d0c0a013411d8e85036208c43bf87250e2a407c1c381271d3900fe0488e9b001237bc0168e270142004c6de8ea100fe053c466873f027200fc71f8175012a107427d8137010e063c3a08088807f00246f78ea1005a389c05088cd0e8600fa04ac351187e420a048c0131b7a30fc66b843722b62dc41a890828113384c0828d42805b004c6de83ff187e310421a802d1d4602242868091029e2d3c03f80831a86004400c8099012e106c7448e3f0c520dda048c0890a1a00246028c41002636f421a8ea11bde024403f8083155a45bc00a80191d3620fc0a2841b090623041a18629120102460448c41187e004c6de802d1d4610d475083ff02c604fc71f818d0122106c04a8d43012e004204ac60500723484010824d047606bc8ea8e8504623bdc06340918aaa00246f78385071e0e5474d8e9d090612843fa4089988230fc0098dbd005a3a8c21a8ea1001237bc8f590291e6610640b18e9b1d3a0e149178e3e805b10d42888ae31f0647ac00c816b010218a478d854c80273a840048def00c600b40098e3f0126055c0a98ea30112389c2888f131d36120c0488e130182154c81740918a2247bc7ba834516b640ba044c0131c7e00246f78157007e1d0c04a403f8ece00fa009cea1001237bc0098d43012227e40618e2702aa30f4044806d1d35030e0098d431d4227e439387db07fe04d475180091bde144478985451d36127c2418b0080270fa475083f107f63a6c75281171d3a0e1c0048def0906014c016805b013e12940b089b7213a02346a8918b0186004c14487470e9e0a9c74287c10f7606c49158cd5099905862418cd90f99054e1ff8135001237bc7508093031a055c2aa819f07e21d9c74d8fc920fe02aa09acd4301220042093c43507ce0fa47528d43018b026474490f304010126048804880233a7c75080091bde350c0138011018a116c80f87210e4e3e843e987db024e3a541ef83ef1d3a3a942508734824f116c75080091bde3a6c4c1848320fe3a745fe8f3307ce301475286050cae193c75384510c9216b490a849f15c21332062c0091bde009c61f8c41084610d421884331b7a407c01d8721029e055c0aa87b31f4638fc71391f51c260ddc1b68b4b1d123a6419282f303320d6c37e8ea68023114c6a1812707de32e410583df21e63a746de8011018a389a093c5531d4200246f780271d360b34241901f0e421c9c7d087db20fe134474e8bfd07ce116475289f30bda2a4208bc1051c2502260048def02aa0284390872302723f940448136820700246f78e2702aa350c04880a11d3630f475083e50ace116c74e83f7070e27e475287210e463e8409c8fe5190e022475381370c2a13ec5ff841c811300246f7815503220222069c43501a636f439787311fca016c0498fab0ed2045c71383e90205)) (q (ReplayFast.packedGroup 6 0x12720d8c1df25e506be7db81a98db213dc7d9819f87f610420cec3230b8d066e1918cdc83270d148624189a02627920bbc5fd053e05da0c3c65123ad05de0c3880102ed061e14791d682ef11548eb828913f505ce3808aee82e343740aed1450f6e2642034c3af1db9019e20181311e7a2f44803818b0f361e543ce88190ff63ffc3af8f0b0a062dfc0ae867108ce11a4116806900ce182c22887d682df188c34d857514c60dc441a416d8e16055a0b5c70113e105a60ac830b13fd055e8dd8a2902da288c0b58a2702d226c403b895f0616073c42385f902ae289405c8b8482db46ec81f8a2882d705ac42390f882d7180487c416982d243e43008efe82d34bdc67d8a2882c7069c8d9817e80ef43e403b903f144501de03b8a2509ca285c2b685e119f605a401f845f02ae058c05c9131140905a6512856d0f6e289c4d8815718b602e44af830b1b41058e22a8f4e82c3115c2a5415789f243441918f571872269c4d886870d1228945158bd703e2257c1858009051a09fc145838106ba069c2a78497114e37e40aac0bb007d054e52888c8827f0dfc91e82930612088a071c3492105033e06780e325e63fea09cc5751c2d04d61dd92e6825b0a24982412794ae1b2a08ec1591d9d045e1679096820746542d240f1931e190c4d640d38de20cd419c82bb1a65031e3538f5c818b1aac3588ac4818704c45bb40c1a32e3e7a05fc69b14c102be55489410396266a055c89511ce237470688a281470d8c8bc40a18c2639a204ec6eb0d020cea04dcb95006630b204bcb29167233dc5ae409582b2280c499815914061c1422c89e481271c0c4e4400f8022075c0078fdb25a63c42048c78f246d02261848e4a810f1ffc3d5832c80e34bd40f9406186a6268a02fc69b0629017618b832880b71a442cc849a80931c0c4ac4045982e394a01fd1530f6e45aa01dc10f03f90046008800f1f12148c2bc803b03f20a74601403b80224c0c29183bf176203e486a4027841e37ac6fa82111a0100468878cf103e642842e0863d001e009c601828d0021009e007828304fe2872008c011004e361c1088e80804f087c1098d3c80233b6c6b382191cbd003e1f880110b4e003c271810b0075003e2e0800f00220fc42d586ef0b4e1a4c169869b02b21a148ae868b0d2206fc678902d1a4207cc4c380452142138c02c8a3701ea41245fe8655004d003e02c84e30022003c2d38a370d0a03d41f49202801f17040088cf103e601243e78987001e011485083e30caa00fa024c01100b20fc42d3915d0af21fc40fc404580224c0c29183e3077e0fcc82480f5176100f64c9830b13c900460228011007a2ec41f8903c808b0fc405787cf13e619544f984e3002202bc3e7803d0b822ec456791f70b461bb41f480451e2246ac22d841d0a8e12dc0828568808b45447b7841b007a30741f480af1666497c0a685af008a01243ea404f8d4a2c22024c3970e023fc4383922908062b72013c63d004d011665b8986807f3b9488f401187e203d400d84e3002200f4012921900770fa4824402d9de237942128efc804f009c2f1848c804f3aec7788de51dfa07c421289c2804b007400d92b68023138c1f480108027178c5504011803603d4824831d243100366a586f91b09002e141888c80130034009800f1a8600340058e3f187e31041f38ea504323934004872313f2144c6de8ad5197100260048def004a3a84241800f1a86004474f8389001a009c1f38ea5043239340058e3f0f823e1c1d28423084a36f48b7814f02c600fc466402587ca0032007c3e9001b002c71f800d020a350c0048def004e00940a7800f00223a7c74e838b00a6002c71f8061187e310420691f1189636f43e88f8702c61ca471391470142026438880bf1d1207241c98e4d00862142012c00f001638fc00680111d3e3a741c580091bde04146a18109004e3a842068dbd23e2312c55687cd0f823a6c3ed8eab0906108c02084cc801f3a7424f800f1d421284751854f1d3a003c75084a11d46002c2b08e3e801f002c71f8109001b3a740058e3f1c26003c00684a5023a3a82006c00d1c26004474f8e9d23e200246f780111d3e0e2c22387c90f9a3ebc2e2840b11763a6414782871fa1003e7098e9d00223a7c0048def1a86009c007802523e1003e7098e9d093e129c2528ea31d42002c6678e3e801b00246f78e13013e004474f8e9d088e002c71f8423001a3a6c2128dbd001e350c0168ea30ac2411401ac035136e00963e687d10b8a1ca4911918a801f00246f7809f00223a7c223800b1c7e00e45a79081023a053c7138ea1031e1294466800f0e7d00367098e9d001a36f403880111d3e0fb43638ea0801b384c0088e9f1d3a111c0058e3f001237bc61f8c41155a058c713818f001a3a241f88d43004e026405184a5203e003c390400d955a0114569400b80223a7c00584471d3a0034009c3df1d35003600980111d3e002c2258ea71d4200246f7800d1a86009c82887270ed21c8c3e087210ef602342418389074a108c21284011b7a0a241418e85018e3a240a7824f22de3932006c0111d3e002c22380aa801700ec74c818b00223a7c03080091bde00340058ea70092016c012404981361cda012c00b1d4e00ec74c818b00263a840088e9f00c200246f78fcb10161f0c3b180491b7a00e4012814f00fe) (q (ReplayFast.packedGroup 6 0x6000815c80ef06a403b80270436012479085db0daa1a1434485870ada06bc6ce832118b6024c0e38341149a163c40a87ef03ea454c22f913114b507d63828c6b154506be0d78001228501de00080771b3a024c8a1407780ee06a60d48f21012617fc57241a980023c8486785ff03e901de000807718b60576049815d135501de10d856d0daa009c02486a11eae06a40008077035e05c203bc21b038e1b540138f210bb61a847ab809313c6454c03b845f0552318a114c09315f106a63828a0114822a8c1548da2804f336c56180930351000610d80490daa1a24343921f19b63d5c11483310002009c15f830b02c20a1472581f9051609fc8bc86f10696005c00d8381028a03940d6854f257214e46fe4027812608a47ab83310a75000619880270452086c0248f210bb61b54342868719b63d5c62784991bfe125462290b10de214e42a585ff1c960004087837d06a61a8429d81f106160b42000c9b501b2311415f812b000241f40e381e311e6079c811823d083206dc741861f05be27b44dc89eb1df105860f8830b0011009e198823304520afc10d80490daa1a1c90f8f2119b63d5c1fa81f10616002472581f9214a09fc378834b067e006c0138cfd028a024c95c81610a72399c76882111ad908ce11982291e423d5c2ff89ec846708a41198f5706622804382809313c508ce18582a3043615b41d080491e42176c75c42298e06086c0248f210daa1a1411985ff061608a2119cf570e16024c4f34229854607c41198009051a0a1472586ef069223ac41e861d1279086e049921f1e42086c577870b0c022c6210dc7050e06180457540018cca000473381ff1ad9067e00a80190337106c85e4155852a48da049c1ad1e42336c7ab819e8093012436a868901722f5c90f809313420cc411440938436012490f8cdb03360984049815484c3487c024821b03361c1447280bb153505560aa88d084370cc410d42298e06267a10dc0b90daa1a1c024921f09d2086c577870b1631086e05c86d50d0e012490f84e90e061c1457541a98e0a2aba049c1ad035101260498049035e00fa024cf570daa1a1c05c84970de2392c2748cdb180a152c24c821b00921a245eb8f21061625e42ff83f5249a2d4c332421b80921b5405c86870436125c3788e4b063d086e10d814f0126012436a868901722f5c90f8f57045207c4004828d050a0a2c85281f904fe392c8bc801700360e043c98349115e213c38989250a3208ac54f42298436053c04980490daa1a2490f8f57063e02e45eb828d050a0a2c85281f904fe392c8bc801700360e043c98349109e1c4c11486431dbe2a241aa890e8453263c454888306aa372a10dc09300921b5434480b917ae1a1c90f8f570452066c10d828d050a0a2c0fc827f1c96005c00d83810f260d741a4884f0e26125c43e88bd04c2190c589421b8452066c024821b063f07c4004421b81721b54024868917ae0c2c10d42618616222a114c19b0126012436a868901722f5c34388971186125c0f8830b0de2392c0044093812608a405d831f035e098218fccdb0336232a130c2290176024c13084c303362362130c2290092487c7908f5703e20c2c00490a504fe0fec6b542299e42180436a868901722f5c0d7914284370cc438188928127024c0d7c1ad035d024e381809301760cc40cd870511a9024e36a868901722f5c0ae404984360cc47ab819b0092024c05d88a0812708a4198821b1eae024a114c6d50d0e02e47ab84e90662086c3828a3880933d5c36a868901722f5c10d83310091086e79086010daa1a2405c8bd71eae25743438a010336229405d89cd09d21d620cdc34b0336069c7bf415d8e0a05720fac55306d218042de41218e0e43a206ac4c1008203540b184c10082035462d85e515b207d42938121213203642a8869d0a4e4014622843d107e16840f188f304ce497a0fac04103ea0cfc63741f581aa010426081638bca2b642a881f517c6254a06ac04108b22762065c7a90ad1010624580410d96234c85984c70e0e1c044198af880831c0438387090082115457c40418d8a1374104870902e2056402080b901aa20fc0e382cb0f36204c14b8f4301961b14384820902e2056402080b901aa20fc0e382cb0f36204c14b8f4302c61e547ff87070982254c0ab90bf043620cc43088cf00ce2b1a10dc8d5159221940334163845220cc52a40cb8ea2478446940418982086c26084ad02c61c240ab80410196082441f847703c5032e104870902e20a9438384c1180a1b1455788d515e22b2449b910b0f5e08a2020c7090e021c1c57c816306920c5c317829f0196442c020416389822e74297834b02c5086e80783610436056c48b82612401086e60287508413316c24542038436080c1048d0a8437342410d8e10862b07c415343058096241217fc2ff1ab6082474542ff8406351217cc6cb13c90bd62ba8b8685e7263c14b8f4285a705644a889d485a30a8c18242cd8c560b0634d816f238d0af63828156855f15b453681cf0bc23e62153ce090011094620e8824849f3ff43e542479fd61072119c30b133908c64b69164845b0eec1e140df86a2037a114c73913ad083e34e8eb284174aa44794025863a0092062c6a50189063e0c7836a84030c5c5e641fd8dda25da0fac5e50e19072636e8ee6837f11d47be41218242) (ReplayFast.packedGroup 6 0x66e7b78b730335086e7a6821a858f3904165416982d243a215bc98105a50a9e27a8ed28537036c1dd829b03ae077c2778630853729141e242718bc244b2130c1cb221909064b5889500d623f211fcd65130d08f631991af00bd037e06f823c84672f6c0eb81df004a4aea06fc45901be1c04119423d81be1c04383887284671c24434422186c2403c19f827d099108261208a4905e907f60e5867a81bf037c0fe820389ee00020fec0df10ee1164381887081bf037c0e0c4f90001037e43b870510cd0196348847108da11bc0328ebd01be0082063c0c702f3056436540c7818e1b2c0fe8c7d0d8a07040bc86d283fb05b42fd41c18e02031c362870922a2173c5774179849a1b140e88cd50e120a8c15282f91516055a063c7010d9605b412686c5018e2a2c4fe40c782f22a340e086cb0522056436287090da646ec55981d1018d0706365816d1ffa17ea0bcc6cb23fa05b436289fd0d960a440ac824d0d8a2a2c2f5870117260744384916b2376362452f416d8e121c040a78225052205640b68af51ed6204c422817923fa082445a8ab282f31c24380814f044a0a440b68af51ed6205c3cf856f0d8a45440ac824d0b0e05c40f1913d134a20fc0ab80bb104e45aa0b6c7090e0207340a7822505220564093815702da2bbc3528ceb102e204c3cf88451fda1b3c0b891fd18b62a320b6c6c522a2053c54b8224816f3f0413d402f937a0d242358f97005e341c8b892b124161bb405b841d038205b451d87a503fa05e4811416d8dda0d241ea816d11e607f60bc827a8383070401784d3137a0f9c22d828323ad07064de84d5005e45c426981c101fe0ff4334845a838300bc26a92b109a6153425b40b783820a6c0179171137a4ac403283490b0228ec79f8d07016e185c0bc8842816f00bc0e081391a0e1bb4235920b1f2e0d240fe80b680cb007c03241c984760bd20e0c02f09a603264de845a805f0eb42358f97137a00bc064852100ca008407a852709aa153478b40658c52160c03240c9875a11ac7cb8c570192008401786291ea226f41a4823f170647520dfc62903ce06ec032c23f03e900be7a884d5137a0194000802f0a4e45445b89024805f0d2401781bf18ae00bc26a8001038204445c59150838300bc26a85bf00024542032c02f075a0eec2358f97069201944c581b718b6079a032c065005e0eb41dd846b1f2e135434e81c11e4e008407a8f7b0b0a08840f341c19ea213543d381c101ea03240a48fa6838300bc1d6846b1f2e00840db86b91ea226f41a489fb22a206fe0d69268805f3d444de81bf075a11ac7cb80650d3a00bc35e80ed1e4e03d4010402f87de13541ef83bb08d63e5c7a889bd069200bc0e08c570dda072425a868905aa079c0db828122e507269228f710a99070601783bb08d63e5c7a889bd0692036c0f381b70382043c5a782811c5e09da0e0c4d507be00bc4de81c1096e04ac147856123ae116a0e0c0db077611ac7cb81e71ea201944de869d095e3ca456c845a805f0f7c26a846b03820404871802e838313541dd846b1f2e3d447b88c57248a1534854810b156a316c1b79022805f0eb41dd80650d3a11ac57e86b9051613541ef8f971ea20d2406d8111022a040455a84b705022cdc0178d9922a100be017854c837f0a045b8828704e1019626a89bd069211ac37086830d161a3c37192731a0e3d4472b86db0dba325c0328281039103666ab84d91ea203dc06c8229040606a4360846b0d3a26f407683d515fa1a2c5298f2524e62f0c7bc40d99aae0f7c4de84d91ea203dc10186c1069211ac34e8be5092a036437686e30f6a06fc0e08dc0845308a423586c117ce0eec26a90cb1ae2040489242298406452a10dc2c321d1080e10182b5090e2f9a101cf5104060adc155868f0d820d24235869d09b240cc8b8849514b21bb472b4203877a0ad415b838d004106f607e8f7a835306a415a82b7040606f401083951aad06f60de83490d3a086c2499082843706a43498203056a0adc79f8020840703640dec1bd077a45c20fac4190c3d06f60d482b5056e00841c69170835f0b0c0b841a9835e1b04235869d22e206a41de9246835f1b6c2c09002835303e436084e307be480a0b6c5772355057637b8a65158900061918000827717847d240b7a04609ea049c285037a0a2c8bc407d80fa01fc1a4864480ef073c1d182c70f361e744098b1680930a3c3104027851602da000cf210c02024c09d8027035e36740e38f210bfe0d1c36a868905aa3d5c000821b0092176c342868719b605745748ab313ce15b4869880d0ff2316c41d803f1b4e117c57a913100ee297a0aec70b000104ee01380011eae024c3ac8093035e0d1c36a868905aa367479085ff004e071c90f8f571c12000410d86a119b604ec70c810f01fa316c0ae8ab915d22a5426182e082bb3824869880d0ff20b840f882a70b76080c252913482773d5c0d78d9d068e1b5434482d502ba024c90f8cdb1e4217fc141854f136a011c8478027038e3824000821b0d0a1a0c343869906423a0c8bc82df167e0a4c22d874d1952147455f8929027605b20aec347021e30d203bc3ab073d009e3818001804e086c0248f210bb600046ce8c5b0352071c2b680770e0a2a8c93e858e80ef00046ce81c70352024c03b821b1e42176c7ab8af10452278c7168c671e85))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c09280331c7a2f5205bc69b0d3e2d4c083831700161bac07d837f093e0a2c0198c51040a3222047c2eb0d361a6434f8b5516a22d941c383f716a6180c5ae85ad011e2cb40808b290066127c18b80fa811f1a6c34f8b5303c6002c375869d0dce129401983cf16521f345b581170b8a02dc04781671661012e025800b0d361bac34e86e70d3e078c4798b67078e10fc05b42eb8d36002c33e86790dd61a64725828321d632e2141c00b0dd623da015c02b0052309a0f5c557222d002e005869b0cfa19e434c829d1099026e34d86990d3a1a7c07582eb039e155c55b400b83d6026c34c837900160a0c13f815f19a2261a005c67d0cf21a641ce829f0506002c1cc41eb83d60a4419443798cfa0e5a0f5c38d0d3e1a6c229829903d5026e33e86e72336026a194c159062e32920a8c15117f1026e04d832901aa0a5c1f28ce086531a6c33e86790d3209fc00583290bba0e6a194c69f0d36026c1ee88f30d320a7c309839d07d230641068b3885df1a6c34c82ee813700ec04d430b8fa20ca2140c67f072903b61bc837317d5026e140809b0cfe283a04dc69b0d3e0a640f180ed05021a6404d87010c25026e04d8c2081db0a64185409b893e19fc07684e30202026a185c29d0cfa1a64373869f06160e7c4d68b231406253415185e90f1245ec113919916410e7e34d8699161d0c2e34d830a872b138c69b4281872a1a6434d82810c050e56140869b0d3217741ca8299073b1a6c34c869f127d0e6e34c8655073318f467643958cfa0e541cbc6e723350e3e1c786430c762c321cac281052e19546768cb70d361a7c1ca86430c762c344d586cb008221044078270872b1a647f8438f8d762c121c4c3330c250a0634d869f053e078c14082930d320e241c7861310fd0e3e22c838d8d961a6c34c8ba6871309fc34d869f053e078c34c866108aa07ac4c38613183230c42d98c32870b2cf45aa85b716d10a0613f86810502419a1c0c23b2336210a1a1ce4b02c108261a1820886fb00ec89e87951ffe0bea1bbc06b16350ae615c918886e325c44d440a183c602821b7c3fb07e227ca1b6cf5b035f1c240d7421b8d8a086a0f5c1eb0f450dae5a98262830b0d2c0c28d1086d305c47f6815686cf0a0c6b4435d8e12071c0d7421b84360bb20cdc52108da066a169c97d05a50d6e147866a86af07c44ad434fa09a453219bc345066d0b7e01d8f4a801b0b7c00641658ae205921a6c17115e624e432d8156868315e48d1433b88aa3d12199c701015d01ce294807300bd07de18b81f686632ba4063893a80831b14020915106620ccc0208707052205644e08fe70d9e276456c855108a647843d14333869215aa198d1fd00b9010622c80410e121c04362816d1276031c5d383170cdd05b614f8349062e092c19085be80830ccc19887090522056438086c508b22acc35386cf00822a3418b86db0c46316c5bc883302e217ec57482a502da24ec1a48bfb24da23a48ac883f15de11940e38c6286730c4c474433394ae0ccc10080d486670a440ac86cf0d42403c1b0828521150cc6380870902ae1c1c22c8a4081bf1a6c44e406781be019a196c0df1ed903be06f80ee8653037c39e42e185c23282187ca6b123208ac50541f783ee0c3c2e685f307d20a0c65c430f8be615cc35f920683ef17cc2b981f723690b5e90282d685cb0e8c0e78095807601dc33986750b2244bc6f6403d9ffe1fec098850516fd00ee04a803d05ca00ec18781c122010bfe0e0860285cb00ec0e08044847f18cc36d80730ced047619f90a719360cd2044c4e30fba0f6450684f0808b3f9c8a8403b8f6e01141a38089008a00ec1848059868e38aa01dc045023a116416c834706120c8402c828111620a1c147803b01fa04149438bd708aa1a4c72d841b129d016614080588247108481b841a80b30c240228095061e0ca41968347047e016408e82d906422c9c84786ed08b2316c012926f0706463c0878dcd08aa0b941f786fb06560bfc54e8b0680b3035c02c885d02460dcc1fb926e865b0d1c47d80d725890ca61848045068e047416c8321250e0a0401dc34700760e0a190c29f050e0cc211fc29d008a047404a830f05b20c241a3838306f60a2c01d8329051e0a1c1988fd9250e0cb4197869f13be116422a841b08f6153419983210cc6085c2e9823e86671bcc33583fb01150cc6317845522e500ee01d88fa8643138c22c86e120822eb4254913b06410cb6022834706120dec14583e707d232f2194c045061238c2188c3471bf5011601e80450c0223e2022c45906120114285803d0da5011604a803d023a0c3c1848fbf1332261c94685e103e2078c30980451ca61bbc725411d88b200f40e086d3061217f43158347004a06c487d40958382025408e815908b24132185c6cb179504760e091511fce00f40ac811d0382256a01ec3110382056418582bf007a0c2c0ac832908b227fa194c30b02b21db20aac1cb02a900f68bb803c804b0054012432795b60704099870508b22b2a192c6950d1212ec07e8c3486430c245eb86890d2a0c842a684b486430d1c1848dc4863f1c0c099413f86a606b409f413382662b7c000813309f22b7a099c709159a116409942f980662ea2170c03317450b7e16f8205043e3ad216fce911db10b561ca839d0bb10b4e6a78d7d0b6e361a168c267211d) (ReplayFast.packedGroup 6 0x12e1f3804b16ca013404f8b3c809700ac00586e707ce19ac0258c91041a0a3461d404d801600ac373804c809700ac00586e707ce19ac10f804a809b0a34335404b840a0a3462c403581de03ac005804b07ee03f41fb83ed07ca043408c804d043e1ba437586e7199a32fc5ec803504f101360058c7f19022f145cf8035889a129c01a404b8056115422c80eb00161a6c33c86990d3a1b9c33f806f096a03ec02981eb06e2012c33583ef013602dc0268c7f18f6320464a83a309421bf453e404d809a0264102808f1892311c04b8c42811f0a140478c27184a025c61440b7801632346178205016e3152025c02b0cfe19e403784b500a61164075865f07fa002c025809b183e087c6184053805603ac0058c8900a6197c074405399be01bc66380fb195e002c64480eb01320134015865719c60cb42db8c51050a023c02940fb8cfe19e403784b50056115422c80ef01d6013400580fb07420ff432f810919be32246638ce308a202640898bd3094e065c18589b682271ba433f82f11906145c17741098d3a1a6c34c811281f700ac075800b0dce0d6c00583ef18fe08141458c4680df002c1ef80eb01f600ac1f3806f0cf219fc25c845508b21a6c34c869d02123384089c1eb06e20e8c01f4109805603ac1f3806f021219e433f84b908aa1164005869b0d321a740898bc51912128c0f5837107461e4453d4113843e03aa084c00b01f901be00583e701d601bc07ecc8d043e339a037c0eb00de0f9c07780fd020e304a07ec0eb001603bc10f8107181101be1f383df001601bc07dca8f043e31fa037c00b00de3224074c21f19c101be2aa806f0e4e1da407440ef805603ec01d8ca300161ba433e86810dd61a6433f837b209e11641438e5b014603bc0d3810905c22d2c650849f0a2e049207dc6790cfe03ec07e84b881f700ac00586e701f6044c0948cde822703ec651800b00561b9c08981171991044e5ea811281f703ec01d8bc8822f0f9c08b40fb81d600ac00586e701f6128c253812b1912331c1028c51051a3ed2095c00b0dce04a61fb8117850619aa07dc0eb005619f433c86810d3e19fc07d84c1025604a422a907d02262df44fc87211f4621ac8d38c9d17d20f9c8378b2f132e2ffc5d041138d321a7c15b40fb81d61a6434f82b70016328463b83f7043e3292075c6790cfe2d8407d8b2d02262d7425c84a3006600ac34d86990d3a1a7c22c845503d603ac1b882e5007d044e5b080fb165a065c00583e507da2d545a884a7089a26dc3e685c523162ca40898119209d03f61f284be81f703ec5b086e90d3a0434083810116ba15a45948033007e12842418b5507be2d4207dc0fb16ba03f424f803301de2ca207ecb4902b22d8407e89b5165103f601580fb16ba2d240ac800b0dce02e4019924d094200745aa83dd07ce120207dc00b0212413a077c00b020203f482740e9831a068a073c701042902b605680e701de2ce2073c211247102b60058b45015a307a047c00b0d361bac373869f036a045a015c00b011e00ac0738b4504262ce2073c02b011e002c0738219183d039e10f802a80a7059c616402b8056023c005805301ce002c0778c1e81cf0844056c1ff187500ae5b2802b0d3619f433c869900a60a3c8754053851600ae01580e70cfa19e41f283f701f500ae07385ad011e002c0748053183e2ce46188c2907de00ac6138387015a1c847d083cd089e30cc2e180ef840a3062056c00b118e307a04bc199089a0c2c83f405381d2039c2d6800b0cf219fc0b38207168a2d945a68b5507de014c5a8838703f62cf42e18b69089e0f347e4809716c212d40cc86fd0136154c2a1409780162d14047867f015a03bc59a8561013606f404b40ad811e1ba434e86e70d3e062c0ca8191166a2cb45988f150ac202b4288845b012e340c222420781d2002c10382111901081e07380e90cfa19e410383ef01f5081e07380e902ce002c1fe8207042231fa103c0290b5a002c1c38211007607fc63b8c3b0b86325422783cd0fa21ca48288c0902222e7c67b80330ac21284646416780162d741088c8881d3023c1f380e882a300cc5cf412581aa085a073c08f0016039c34c869b0c0500ae0158b51006e2ce2074c00b01cf2d9464882111861023e025808e816f002c34d86eb0dce1a7c05b408f80161a6c37586e70d3e023c05bc1b50652078a04fc00b016d023e047800b013e02de10682071689027e0058c3b043e2cf2047c2eb00161ba434d86eb0dce023c1f38b651922027c13c8d73040a316204fc08f05d6002c1f383e519c200cc24f8a8f01722d946488099013e1d0405b8bd9024a128c71e8ce6816f0c5c0838c8302a2304a04fc09f016e2f62047c2eb0dd21bac373808f01ce0ff408c827901d204345ec4117a4aa078a074c11705b603a408f8c12822f045c0b390a518b1059e00590aa822f19f433c80fba016057a073c69b0d3219fc1fb860301f6039c7bd869b0d3e078c175800b0dd61b9c08b8167036a0ca6142925482cf039c005867d0cf21a0437586e70cfe17641478307201a0a242a7827719f247ec4cb82ef19be349c5d741178d36002c33e86790dd635cc0888d690bb103ee34d82eb001603ec6b98101177e08145e240fb85d6002c37580fb171a2e7c083837f040a0a2c5cc40fb8d321a6c175860307ee19fc05b8f7b17a6)) (q (ReplayFast.packedGroup 6 0x18d403c8c9304f60dcc8604057804e0c5c028834923fa069c0f3883f0c6a324c1b290c080a31c2438083308053009c07b86c1034e136406c846b224a490c42b89bd107d009e0d681a7044a234a002c34b0dc2009c0028273034e3a3a002c0270db60d2c588807b0009009e371868f0696069c62f802704d21ff40c04027834e1b8c36e86db0dbe000c1a5814f06fe0a2c0c2854d00f61074013873b01ba1d2c3a287810ee63fcc0288cc50809009e0d386e30dba1b7c1a5837f030a0994001824b07060c8c3478c5f0d061b8436d811502fe04bc78c81ef24aa0d9c0bb82310eae06cc31e40238dba00cc36d800306960e0c1bd808b00ea01ec840854d04a1001636e841d05c5000e0ce81330a56116427a8ed30006176c14b80050c66017c5c8912b0f5247cc91d863c800b067429584530562179422c800302660a5c0028c711526064458e92fd039e0b945858cb4800b176c1d0823d032217a455d400389ea3b4c295845302660d2c00183a1000a18cc02f8b9111661a34345868f0f52107459d8bef1e7e48344e24005800613d476985c7061214ac22982b1125606ac22c85e5033a04cc1a58023000a1b2c1b5826311e620dc20d8021037606e40da80271e4a47cc341828f071e43ac2e892a6804f0d2c29581ab106e04cc07d80e905a2497c6c081850a1e027c0cc87010d4203545178f5d1335008e0e382630322073c05e400588260642001c453056213d4769852b035611642f281330aa609341a5814f03d606843b387651f923e34013805500ae20c45b680fb00be008c0028003005202341f783c711e626146db826b07c102360e982ff07ce16b40468e6d01d2374a046ce33079a02340858e6f01d23752085c41d083613ec28888f3026e388a013c14f0aa607ac0d087651f1a1d9c7e484f51da6171c495852b08a606ac22c8133004e06fc08581d300be0bfc1f385ad1aea38cc6bb841d0bce13ec2888d0f031e3472013c1ab07e23a541f783df1afa360c71985ad004e195416941eb89ea171c0d58553029e07ac0ff83f107de34aa0ffc10b1a5107ae22982b10bca06ac295824d0696053c02b883101f6017c0f58dab01d209ac71c82111c8507ae0a7824d106214ac55383ef078e36b4479826b1c76084472241d3849a39246bc883116da375c01480e91ce5042e08a810b07d20fec7008e1f1dda39247778ccb12ae06820dfc75307f633020deca7f1d2506de16d803b062a261a00fc0db2172007c0e941a3803e090a0cfc62d015906660d584db2339065e1a5811a832b18bc05b4191961e1fac5d3418d863a0c42095c3490c5e04aa0c5c17722a1059e31a852901f5057e0e882ca8017002c182415180161bfa099c00b17bd04b600592888257002c6b1412980161c3a092c00b0d99047e00585888237002c4ef411780160e4a089c00b2391043600591a08213002c58a4107801636d2082c00b17e503f6005907481f7002c79640ef80164012075c00b13b903a6005826c81c7002c78d40b780161592056c00b0de5027e0058696813b22fc27680008137002c07140998016223a037c6250aea01ba04bc1f5036e0ed2047c7010d9e1c24354402b8b9600aa03fc625051a00aa037c12d03e9014e47981be809b002c18c4033863e00ca025c1dd03aa0ed201ac3a3256637b2019c1c1064e1c04099402b850a38d2005c02b009a04540258033006a00ac00586e90d361bac34c86e707f60fa4335815f0bba33345ec8d2704f101360258033098200d4015800b0d3619e434c86e70d3e19fc1fd83e90cd6057c25d85dd199a2f6465284a5056d012e005802b021604148274033806a002c37380330cd600ac34d869907f20fa4670815f0bb900d6141802b0236002c3758d6880670fec015c02b08b2023c01a806f00a600cc026804b0056002c374869b0cfa19e437586e70d3e19fc04b845507ee0a1c25d809d0c3a02648b6854d033e01fc59b80ac8133002c04d8099007631da04dc03b1691026602682050076002204bc28f00dd023e037802b00161b9c1ad406f8dd6014c025800b0cf219fc1bf837b023e041c25d4033806a00cc0158459205d00ce019804d015900ce015806f012e023c01a804d00161a6c375869f19162cdc023845907ee153c24f8099040a31440198b98812f00ac00586e721e1023e037802b0cfa1b9c30d804d167a012c5aa802b0cfa19e41808699012e2d941f7802b0d32012c33e8679009a0c0459e8b55012e2d945ac8b51015a00ac0258b5500162d1434d86eb0d3e322c0f18b25166e09345af8425008e1cbc59487c31d560fdc5ae406f8056012c33e8679009a0c0434c86e70c3e01bc0478b55167a025c32f8b648133002c0a88c88811f00ac025867d0cf2013418086e70c3e01bc00586990cbe023c6408c911876025e2da83b6811f0134102821f18b101be015800b0dce116401a866b07ee013402586790cfe153c2a6849f097613ec0378097011e31841028c36811f002c026808f190a081462640978096331c17c810100763272047c00b009a0e2c8f887c91f5e20e464a820518b901be026804b16aa2d645a08b69070a1824207404d809a00ac22a8459006a002c374867d0d021bac373867f0a9a0a1472d828d051619ac19a85f703f2006c00f841b100242f2029c02b08b2153c01a404d8056116401a854f0502) (q (ReplayFast.packedGroup 6 0x2c0c0ca90ed05bd021e013807d008200bc0734017809601040d4807d002e0c5c054407180fa009c1ac807d00821c1c0bb82ec808301f438380410c820bb2020c041004e2f2c03e833b00831c1c03e801b009600ec3128575011a072c04780af00e23dbc043809d017a010410d89d10f3e0eec09a88490d9e34ec2608527188a200c04b4041807601044208f5b1fda3e1205ec0af010e4b2c69d4087809602bc038808f011a072c383807d007637dc05e879f0f3221240208f4d010e1c0481088ed154642b45384087809615d438386c5149a00cc380915514823b1c04340bd9fda22ac16540af88aa012c4e78a80811f012c03e808f08aa17f43b08d14811f006c0258a57067e02340e5870700761c0450092ab16322dec15181f10f361e5c69d8c070eee04fa046cd53011a20fc0e3804b0aea00ec3628459011e070c1d087011b76221c6588924811f04e4025408d88aa354a00ec01d03624a1a03fc34723fe02c48f482fc80fb3f9c03c8bdb004a06c469d401b8036009c3628ba7003601f2037c57b149501a6013816a80cb009c5e5401b80de006c032804b0af618942f980691fd6459403f8349025a07d412f84f506de0032037c04b0af601bc31291650be6040c12281e08037012c31291d10be601fc2d680270e0e1c0400d406580ca34ea037c04b0c4a01a476e8feb00de012c31280650d8a0d1c096915080cb0304025c04b00f21b140c5807900ca02740f9804b1a7611dc023c3bb0386011c067848480cb1c0402586c522a201e4046857300ca012c2f78a690742023c8ab828d0f9d023e14b803b0d8a035404788410e1245ac3f48f3915650236046804b0bd502360468065009601e40f990a51a7605dc2fe91930e12055c0b982970d8a27bc8268e8709b9023602580790d8a062c02586c522a201e431584550bfa07cc89483630239019602586c500ca4542045c31701e64a4a032c079046601e40258455008221047ad803b03e6071c110870906d1016e5b9868500b61d6c37881468097114c03c804b0a3e1b7402f8fe708b21b1487f808b008221047ad804b00f207cc0e3870108b200ec7f6892f01aa02340329308811b022c025807903e6116414b89e1126a066c60e900e811711647f392290096147c03c86dd00be07cc0e3870108b20a5c01d8e65011624bc06a857d0d9e21043c38f5b181e229448681551401022e025851f00f21b7402f81f3038e1c0422c82970076019449780d50afa3d74984404b80f207cc0e384590d8a00cc0458a21011a012c05781210e0201e422c86c50e0e3fc48aa8a0108c21b5c91d8571196d02be0f9804b00760a5c06a800314421164396408d80f2022c510803303e6071c38084590d8a01044208821011a07dc91380af21d2263c16289a0815f00cc02088410be23d6c01d8fed0e0e2c7c4fa8a4118163c2a046c07903e6022c0e38079045201044208f5b14421c0422c803b0d8a000c38390ff22aa2484476408b811601e40f9834b0a5606ac41b85c70102238c0c091b7029a068c303408b8e0201e40f981c708b21b14045804110821c1c9148d531fe21e1c476806b04b6089c115900f1481022e380803300f207cc81084590d8a354c38392291fe223b4500840300d6022c65b90a503e210746df408b80f211640f98d53204200cc380807908b20a5c362870724523fc4476840300d617cc1238ddc80fb009c22c8bca80f3009c5e584590d8a009c5d340658a4a05041a2818310bd00a66fb8006804f05e403c8c5b0d960a440208841101e2a1c032883f038e163c3398f5b00f200a401384c5035d009e3658291008221044078a8700ca20fc0e3802680cb1b2c0208841101e0a4403c807d08da11c4543802906a214bc032808d015e164c1d081d905e6175c05c808b04ce09bc80790c6815f071c045408d805201f43468ad700f1022e543826280fb1b2c03c8c5b150e01e413182910082210440781c70b260e84865858f0ce60db2013cf5b004d01ee600803280f31b2c03d8079008221044078291150e00a4362807d1cf6071c41f80898006454203ec079150e48a203dc77d00f32a1c131804110823d6c4078291150e071c7a1807b00f21c0454f8127218501e6014829f06921b14058831306ea41f42df8f79032a01e203dc1c70052010442087e9101e0a4403d80b1067202e45c4870123fa31b455e407b80522a1c1488041108247141d1880f1e863d6c03d82f31fda373c504407b80522a1c1488041108247141d18f5b101e049c19e8c6d140e3fb44b440798e12438203ac237006500a6380802880af0d2c29881288053015c365804110823d6c0ac858700ea251c0938915005202bc7f688fe805300a402b8075128e188c36580411082203c148858723fe236c0e38ad10c9a31b44a140758052116406340578d960104420880f0522161c7a181c723fe0cca014c0291aa5014628a803280531b2c1488159008221046ca80c70fd2203c36287010e0e43a48ff80b1038e02e47b58b1f1cc229c462d80351545009e6c982f28037006c5238b0d120e2c0a00dc6250aea040c00d845925360224546401b96322a8c3e791be802f06b4028802723fa00a407b81a7062e015c00b801b056a03947b080ed050a484403e8ecc80af009c18b805123fa01044208f5b02b2069c02b914b05420d7418b8349107e) (ReplayFast.packedGroup 6 0x1c0c2af82fb00f905fe2af806b0309054e057806b0179053638180ce81c3023405d80708033038410190271fce006405d82031cb1006600c820308b207120a1cf350095041e38180c6807307bc6894019854e02e422c855d002b06ac295834b02fe14d409791b700020d9c083837f04fa09fc82f812510a2110c00a801900722b8c806892b190621bc0f784b3029a028c34985d90c42062c09a804b0ae222240c24107a36e14ac0d5834b02fe000c1b2836308a634840408015029a07bc97440e181720c0c82940b3816600ca027c143020d007e2ed800d04321adc368400d877a0eec0c885e903220384006815303ca007c02741e5801a03840c883f102a600ec1d0801f21d213141114153801a027408583f1032203841d0893101e607340a985e521dd054e2ed89c700d61f943c792370526087c1c8846319e50386006915080a307840284091a46a2d8c025856f0da627f46bf92d100d607440f6400d800a08641ef85db1e12086410d83ed01220ef468d81e50afe0f7c0708aad013a11641f885db044a118c3ee85d30cc226fc1c88cb9001a054c16784a1128a49d4555422584320fb404883bd1a36036c16b41e5877a3c0c93381e505ad00ae5b18d170c4641e4015861881230e8410d809d08b20fc41128aad045200140f189fd1afe4b4403589c719e61f9410f8090845306440e7812b0711089622c8005034a0d2c49887b081c3176c78480e08447012c52780b92131086e8e982198432062c1dd85e1032108661f6800081c3038416e4217817201040f08496842b057c7c9890284272ee406a853701b908460fa89f6841313ec299420789f61542102c4fb083907fe27d841e829313ec0a4414d89f605320a5c4fb029500ce28d803283ef147401941f5882a00ca0f9c417006507be2a380328287050c0194141828200ca0f5c4790065079e292803283c3148401941d98a3e00ca0e9c4730065070e36e803280ef00ec03b413b807604ea0dfc33f105d06e601d8da0836f18a41c041b58d660b7a065c6e3019506ce01d89da836300ec408418d80760ba20c3c03b044505ee35e83da82ef1b7411f4175807641c20b6c03b227904e62a78bad0a9904ae00290fe823b3e3c019411786c6362a081c363031902ae66b817a812f0a94151809680a702f404b89090239013e2c381cf18e1008e073808d05ca031a002c005009608ec01140438e0a005a011c00500960d2408d829f02ee18bc42182750086008c02791730256014a027c04308762d4c4b0402388aa0a7c1a4862f056245ca002c455000a008c18e804e8047475c1fd8349053e18bc2df90390642008c143811704ed013e14f804f06c608e440089fa809f061c0c580050c5e0a7c22c91d702da013c18485db02ee06441a480ab026e04ac8ed803310364b7408181a081570a7c1a4862f000a11640c391d702da0c242ed860502ee0644055813723b21e6c09c86d2826f062c3028137100e03c209cc1392382484c04b400586920a7c317828f171600141449172800b0d2400280ad02ea0a2469141038272118408181770322061c0c58ead03471c1406741878bee061a081c4fb02ee064453c81a30d4600bc8c28ead03160cf402580d508aa15bc4488103028e1f7c21341a382ee06442328ead03160cf42fb804b23ae11542b786391212040a09cc8f117f600bc22c803302ee06442b781390d4629e423286b505462154536413991e200bc0d184230271068e0d1809d08b24b420d1c455113105f62b78ce88273154c9688177032215bc0d881590aa618140be8bfb0066107409c854b08060c5c774417d82ee06440d191691b1a44bc0be41b182ba06c40198bfb034605dc0c8870522d2060c06784c305463fa20d8c55309f604e40d8840325a106c60ae870501ba033c23282a3147906be29a8bab0271005e00b871e8353005c0db4191802e06420d1c0172145068600b8356833b005c1a6419b802e248a0ccc01725dd028600b80a0832b005c187418f802e09020b4c01702d1057600b815c8313005c0c44153802e054a078c01701e1004e00b80128157005c055418b802e261a0c2c0170f19060e00b8b2a82f3005c7bb4173802e1c720b5c017220d053e00b92c2828f005c972413f802e2aea09cc017042d04de00b8a34826b005c31e4133802e4472096c017085504a600b8f22824f005c43a4121802e275208ec0171431042e00b8a6e8207005c52e40f7802e272a079c017129103b600b894c81d3005c59140e7802e29ca072c0171485037600b8ac481ab005c57d40cf802e280a063c017154902f600b8a0a815f005c48940a9802e28fa04bc0171375023e00b8a10811b005c4d64087802e242a03ec01713fd01e600b88ac80e3005c4774069802e249a032c0171145012e7f8801700961164579404b802e1c14590404188da00ca013c5290251005e013807902ee005c44f804a804f1c1c020801700961b6c0138701161a188c09288d28083005c025887b02de34ea00dc28503f20a2c6bd4017802e01040bb804b002e01c4020862900761b1469d822d04121c1c3809155148223b41a4812d018600ca00bc01700e2012c020862900361b6c01d80270e02234c46f926b041e2a54523866c802f005c02080270076021c038807d00960d2403285df136601a43ca87a1003627a436d870111a6)))) (q (q (ReplayFast.packedGroup 6 0x226c4e3818f0eba0192017c35f0eba2eda00fc0051afd002e15e80e4800300bc00f800105362f9c70b83411ff5000626a800b1f0200047b880a317b9000602e800b1f0211ac26a8f7b003e17dc48383d90d7a3d440008191013a00bc05280ff1f2e116496a83fd1d2a0e8424980910272013c0a2405d81b6002c00f85f700b9002e62d803b0002007c0c5800b005e06441c488f9014e0cfc05b808181021c141578a78816f000426985270032046c1d08a4f0095029e1c4819111f2025c161879b102609c200fc0c92596149c26980a7005e0274000846b1ea2382c78e838903c607bc4ca801f1b6d02b601d82ca814f00047b8915080bb13545ee86e317ca0ef423583d91ef6418c07a811e8003135c000400b9776002c14d805d2272341c051c73303c1002e05180db0015028e6c880d903c602b405181e10a5e1b0423582010a12052c5a584b9014e123c8b840ad814614b406c852f015a3f547059170815b028c297852713fa028c29380b7032202b40e886d2816f03646bf40ad814614b406c81e10de202b442d815902a6252a056c15902620c5c71040a38636028c02e91508147064462b80b901b2056468383a124c6062c22c86d3042a35fa005c6c101b211ac1558c5709aa45c4371800b05ad023e72e804a80cf006403380fa804315c40c54015802a1894010407980f202ec04740998bfa0042036c91b02162edc0d880bc809b100c0ca404980920ab400a89af0116008406f862502b60d14509882f0b42165c0eb81410326081479f824e8093005494e834501160054010862502b6037c37681ab00923fd46c04049802a0084315808b0c4a056c00c804b01be034c0978141030a43fc01fc03b03960b2c8aa8af70f29008601086df024a4542010c08b0582005200dc3092439005600a8099004200fc00a819101a6013400d808b1516056c0d28623014602dc10981a3054601241ff8b63055e062a024ca310ffe1e640ba403f802a0644069804d03a20afc00d808b1516056c35180ad034a188c01f81470146117c83d821303c60124738818b00da2d8a056c015229d013600a915f0da5006e045801502b6006c8a886bd0c46013468b8b630c9a028c14282d52469006e00a8f51034e457c0458a8b02b606440c580210c46028c05b84610092006c0d0870501030abc067401b832200540c58f510116056c31180b701461184024801b0712078c71b84e30ab2393a024ca791d5a05c2010d151002b022c1a2852b021a037c056811b004201542bd81ab0a560d1408d8d1309be171c00a80d1020202040bd8181027a2b8c19b82490091008608680df015a008429581ab006615741534033840e15a2010c345028220bc1a28141057214ac01982bb004206ac61540ad811614ac1a286df0c6e02b206fc08b0c4e1172069c08b0abe034c0d5811681a7022c6bf40b7821a45aa051c6df068a026e0f380ac806707ac0f980328117000c0454093a01e295c0be408b800a4542039cdf700e5014e02a92eb08a6014a039c1ef000d014e02a887b002602142ba86251caa0064029834716e63dbc91a81ef000e047484b40538aea189405b836723363a3c723401380aa000c1a48073013645bc0098575036d004e02a809b03b601cc31980fb0316006402580a302762e04009820b08c2022c0298685242e0e8424487ed0fc2109c0c2408b82be3c92029c0a302760154319809b03aa077494f800303b601cc06980fb03162e0400984610416012c102812b038e0d2400c80fd01c6053409a8093031615c406f8c0d0116031402980970e321e546d240d381a603ba051c0550c6603ec03982050006026c8b781dd0692167c1f383fb0f8e48940a48967014606fc12f88f482930154319834901c6489410783f707f6026c2ca81db01f6000c0a4909701be4b040528317220a1b0a04dc0550c6603ec03983490006026c11685630ab64bac025813502ee16ac20383e70d26449c09681651cae05220b2c18b037e04bc0b2818482ef18cc1a48b7113a5026e1a4864b013605dc0afc1351fed03ee0e180fa81a70d8c11c80d281f7076407d40938126380a0a4c05500060d24039814d003205247f18135040a379c70284fd1c050536319865505120bd209dc05500e618cc1a480030392015403986330006006409a865519de03ec10781d902762204095413b9c0e012c15f911303fe3bf4049c403030901562298185032201540c5809318b600ec00c82e70255024e0c886030bba015401d8019012604ac09d81d9013604d432a831d1dd504ee0c5856d00324b848aa409385ca455202ac1910316024c02a81cd01e618fc076409382be17740c8818b1ade024c0a68347063a06a2049c56d01e601f47e68cea80ab062c2ee819118da205c3c78779101a1e840af83470c0600640c180e91ade086403e85b70352063409d818701520154149809314ea0b3c72941838076064431f80ed01ce0a540c3923703e201c40678c5b23fe02c4189818316863b820afc0190322062c2b685dd071200ec0af90fd0ada2e140afc0f302be43a210cc0f3150a01f2101d0ff06aa1c0c020855f03b200640b4837d0c1e2f44025879b025e1f8401983ff03ea05fc2148184811b03a40768fe708a602341bb80e683df05fc0e241ed85961e740bf830c82fb05f4025415f83a23e640af41e58096) (q (ReplayFast.packedGroup 6 0x4554001865722a2114c001865722a2001c38182bf00ba049c0e281850046064431980fb00ce030c02540078006195c044834b057e000c32b91510e06157c00c852b035600ec0e5829505961e6c323826104ba018c6888109000e04cc312802700460642003c12f0006195c8a88019002a037c0a0804b007e0612001c03d22d60044001803d000e00d4007834b00120c240028317012e00ac0e181e7032e3cec0cf804b03220e245cb92d08057004401e8007006a002418b80970006069c0028d7f02ea1e547ff8043009605bc0c8808103162d8c02b8cab0bee00aa021c035012e009438280e503660184749402581aa29e41be8156800f00f4004800f0006001400380b9062e04640888df7002235fc8b580251c164b4401081cb1b5236cc1728559032246b47c481f9031236ba003c007004b115400140078006001401e8083004a00840034025807a003c369803d00b100866bf89fd00d64b42004c00f0006001400481e30042000c22c862b00220cfc0778221069e0d0c0c585ef053a49ba010c009001e000c00280251bee116400881c700e21e546bf916b1b8e27f401d8043150201bc0ab802103ea02147ac92d080df000c22c800f000a009400880091bee45ac6e3803b0086030431585752542062c0b080790e0a037406788b91ec1010e6bf804b232601d46f94025802200240e3800f000600141a581e308b20b340b7804b034e0e0c1498d7f007606cc88d819c8023000c00788f88013003c01e86d3007a000c0028009039635fa004c00308aa00f401d800f000600140048d7f22d64b444fe8dc700d63c02004c0110076308c01e8003000a4b44012862b1f1217f40b78043031639a460b804b025a084c27f85b300110096001803d25a245ac01a834b007600140c882e5074602e473181a700dd004601d803d0006001400880251bd601641a58099032245ac96881a70746398c037c22f015501660078076804b02e48b592d105ca02640c8401d86fa02f2007c003063a007400291ff1d524af40c882a1001e057402c80250ee901661a3818b0352178407b8121010e073421640258bee258a00ec003063a0d1c002801d004a075c0ef920e804b000c18e803d004a0162024c70519c900960028d7f068e01bc725803b0012012400783471c96153c2fb803b00120094002801d05b20d8c197858d1a2e012c091807300eb04cc11582bc80e700ec7608e291d8a3b0c75f84fd041a07dc6aa83eb1e110096002806f003a0d1c007815d038e06640cd802503523c442fb81911c560d4c1b1858d029e345c154804b037a3a4c2b7916b0f5611fc40f406f800a02c400e929106ca01fa024c1890352068a007c02509c601242fe800e8093138c1a3804911f631a43ba83d5064901260028025068e4a1c725806f0d2a1a3c344869302260d1c715829d16de0a3c143804880df0d1c0028e4b250e2f5c06b8f47211e06ec7158c351cb60a74087828f0093012c091832a807b1164001c00322a100867ff8461026200f4047400388a645447f3800322a200648aa90e90042004c3198169007303ec23091651dba071c1d0905c804300e4339867101e643a40019151003245540ba87950f3a3ffc3f784890742012403780b522ba0084025404981d221ec024892b03ca02a2037d02100e500e607990e9039643a48a8801900720a9415180a900fa44cc0ac8f1f21de04bc0f640398216455407990e90006454400c80e905921e543ce87fb0ebe01bc90d8011007202a4230924923be071437a887b028501be22f86ad0e31000e8a8801922aa042c0c8813f0006011487481730129000e8a8805503220064074810b22aa0b94874809b1bda1fb43f388190ff601d4001804b0ade100c4428f348007454402a810b003206448aa82e521d203a400190ef013637b43f387fb00ea028c90d865300dd028e846853d1506012c28083ff0af604c411a80a880eb064400c8055013637b43f380e900ea03ec90d86290d5a012c7a4856f038e1c648ff801700fa0aa4054409b88be118403a921a8123012c0d890fe8117076408d4079858e479c0e580ae80e300ec7f680790595013e0fe816c80870d2c04d4035802a022c0ad4029800a004c8a84017800a0a641b182f722a10046024801708b2024400086df009e005c19f82bf22d600442cd8191071201dc01a40118122000402780170052010c02782bf0122000410486ed22d600440c88389006b02b43cd879d10261fbc01a92d08023074c36f804f0402005c19f834f057e17f48088011017e071c894818b015a0cd43ca83530f4206d2014c2bf000203b4038805d01ce008c03581910bfa004404180288123115400b40778086017200bc201002e01f48a880e90d5e00048aa803908c2013c151816b057e01dc02581691f221e5438c85710ade062c91d819080ef000400b915522a200e4230833f040201f40278027030a0a8c877915502d60afc0b4885300ee0e840c880b5010a01ca00bc01705661b0432b8f1f201e0d841429151060e00e407c8d0c802f013c36f833f002e1c0c076803b0cae1c0c06781c522a23e443cd86470122012c7c8879b1026195c58d90b702fe17d40c840918cae4544013806582aa061200bc04f00020064385801680bb0384063404f820623e487f403983b200e2017c593102a205c3f1879f005e) (ReplayFast.packedGroup 5 0x2c00d801d0da6004e0128013223500765db80e7003a0d7a005d2d100060014004800f071206442978197009600d400f86d302b2002c009c16d054a08ac3cd8439009e206421284bc801f001c8e98002800f00a40078003000e004c023800f000e3fec0014013801e001c2fe8007001e000c00480130776000c1e0862b202246f422c8001143e40f44f9807b2252033402d804b03fe084c83d8efb009a3b22009c0030c564a52003c00f000600041dd80070bb645442738a7709e62e0423786ef2002045463740078006003c1dd809d0012001c31c81350c4a15d49788e47178e3dbc0164007800e195436d805322a1001e001800f000e454404e8fef14ed001e009800707ce009a018c04100a1001e001809d001e00247b785950b3a00c402591510a4e13cc00380ef024a1a1c34a804100da07bc0a88aec80633dbc00183bb013a391c5e3802d983a405c91a807a804f000c04e800f03160004978804b0ae2009c0768069123634fc02084f30091009e0c58003001e4bc402585710002031400480270c1a208c414881d0f1e16e4016803121fe072c12b40318006003c978804b031615c430688230f32002412a915121fe0064056402d80961834414878f1b7200b40fd8dc8805b0a4c12c40278776161c23e80271b7237646ed8037070e0ea43df8fa10056378c83f84ef1bc100ae00087ac804f0eec2c3800108fa094c73a8e7700620e1c1d487bf1f4213bc73e907f0f5a39fa009c003001e0eec0c589f30caa04d400984ef24c1004e0258571000602740048f6f00263b6c879827d083600b45db891b00da3874807835e8027000c04e841b002645f401640138006027448d82950215003e007805522a1003e0c8800f002600240028389031606442b6858f102e1e7c47c80ad00320202009c013001200140f1838900061b6c3118b790047000c04e8159000a0c5c22c8083004236c2009c1590012000c0028389031606442b6804b062e0274277800f0b1e203440b88090f3e004c32180f1026e039c1658093042d004e00480050712056405081e30cbe39aa007c5e10315002662d8002800f139c04e80010d1a070c065909303fe043c3e34003800e000c32b8044800f001c87e8002800f001c3c28002800f002400187030252006432b8179067e001c07385f5004e0644025856f0371001e00186570e06003c00381c50026056404680ce8027000c32b800f0abe001c0e280190023072c8bf8154801f002400187030252006415f86570026059c0119155032200ec3198038801300ec00180070cae00240079151038a157c8e0879b0c8e114c032400f820e000a004c0030cae))) (q (ReplayFast.packedGroup 3 0x2c0028019001e084401d86570abe0714008818480370024009801a8003000427581628037181432b855f012205e2009c003001601040e180050a4e006400483490256131402f804b0026064400181cf25c6293a009c30918dd003e00185e50009002e00180050a4e000427581ad006500168a88003013a000c00280070012000400785f70712078c005833f12f6012c0d792d10026153c10e80308027153c0f4400b80360014004800f0712002c0c8801f000e4b4436980970076004c0ba804b0f36345c3238227004242ea00dc009001e00140f183890046002e001852f032e012c01a8009000a003c0c8801f0712) (q (ReplayFast.packedGroup 2 0x149c00080ef067e002c02081c309d62b6424a800701d600ac96c4007800a00040d683632069000600180050002001c2bd8003001601040e180050a4e004435f8105013e003c05981f32545004600284590022002400980030016001407480a9001e01f410190ee8023002432b90ff000e006c025857b0026) (ReplayFast.packedGroup 1 0xe080090006001400c852700160104000833f01de001c52b8629002a022c42c862503220e242758495001a0e84017855e800f000400b80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35361 : (runProg 6 (evenMask 217) (s35361,get4 s35361 0) p35361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h87 h96 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s35361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z974 20),(R Z5507 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1874,Z6296,Z1874,Z1874⟩,⟨(R u100 Z2709 100),Z7150,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4931,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5766,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2140,Z6506,Z2140,Z2140⟩,⟨(R u121 Z2953 121),Z7566,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z575 76),Z5213,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,Z5855,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z6738,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z702,Z5388,Z702,Z702⟩,⟨(R (R u96 Z1657 96) u128 128),Z6070,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2550 121),Z6870,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3522⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3803,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u20 Z990 20),(R Z5565 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6362,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2771,Z7310,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z392 1),Z4963,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5786,Z1235,Z1235⟩,⟨Z2194,Z6554,Z2194,Z2194⟩,⟨Z3018,Z7593,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z592 76),Z5273,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1436 76),(R Z5871 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2380 126),Z6775,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3351⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5411 u127 127),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨Z2605,Z6897,Z2605,Z2605⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,(R Z5585 u127 127),Z1058,Z1058⟩,⟨(R u104 Z1965 104),Z6412,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2833,Z7421,Z2833,Z2833⟩⟩,⟨⟨(R Z462 u12 12),Z5019,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1302,Z5814,Z1302,Z1302⟩,⟨Z2242,Z6624,Z2242,Z2242⟩,⟨(R u121 Z3060 121),Z7648,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z635,(R Z5302 u127 127),Z635,Z635⟩,⟨(R u126 Z1533 126),Z5982,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2425,Z6807,Z2425,Z2425⟩,Z3413⟩,⟨⟨(R u65 Z854 65),Z5458,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z6184,Z1755,Z1755⟩,⟨Z2645,Z6969,Z2645,Z2645⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4649,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5738,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6450,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2914 104),Z7522,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z485,Z5047,Z485,Z485⟩,⟨Z1349,Z5838,Z1349,Z1349⟩,⟨(R u100 Z2276 100),Z6694,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3197 126),Z7746,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z679,Z5336,Z679,Z679⟩,⟨(R u96 Z1580 96),Z6018,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u104 Z2489 104),Z6835,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3458⟩,⟨⟨(R Z911 u84 84),Z5490,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1847 100),Z6240,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u20 Z2670 20),Z7033,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z978 20),Z5538,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1893,Z6306,Z1893,Z1893⟩,⟨Z2735,Z7178,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),Z4941,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5771,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6518,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7578,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z579 76),Z5218,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1394,(R Z5859 u127 127),Z1394,Z1394⟩,⟨Z2325,Z6751,Z2325,Z2325⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z710 7),Z5395,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6094,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2563,Z6884,Z2563,Z2563⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z5570,Z1028,Z1028⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6374,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7333,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4975,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5793,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z6568,Z2220,Z2220⟩,⟨(R u57 Z3022 57),Z7602,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5284 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5958,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6785,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3359⟩,⟨⟨(R u76 Z797 76),Z5415,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1736 u36 36),Z6142,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2611,Z6932,Z2611,Z2611⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1067,Z5715,Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z6422,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u23 23),Z7466,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u76 Z470 76),Z5027,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5820,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2254,Z6642,Z2254,Z2254⟩,⟨(R u64 Z3088 64),Z7685,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5310,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5990,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6812,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3425⟩,⟨⟨(R u20 Z866 20),Z5470,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1765,Z6194,Z1765,Z1765⟩,⟨Z2649,Z6991,Z2649,Z2649⟩,Z3644⟩⟩,⟨⟨⟨Z265,(R Z4671 u127 127),Z265,Z265⟩,⟨Z1114,Z5745,Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z6464,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u104 Z2923 104),Z7529,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5053 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1363,(R Z5842 u127 127),Z1363,Z1363⟩,⟨Z2280,Z6704,Z2280,Z2280⟩,⟨(R u126 Z3205 126),Z7756,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z684,Z5368,Z684,Z684⟩,⟨(R u96 Z1633 96),Z6026,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2503 u128 128),Z6842,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3472⟩,⟨⟨Z915,Z5494,Z915,Z915⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6254,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u20 Z2679 20),Z7084,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),Z5549,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1902,Z6328,Z1902,Z1902⟩,⟨Z2748,Z7216,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 Z1177 87),Z5776,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2177,Z6526,Z2177,Z2177⟩,⟨(R u121 Z2961 121),Z7584,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z584 76),Z5231,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u20 Z1409 20),Z5863,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2336,Z6757,Z2336,Z2336⟩,Z3319⟩,⟨⟨(R u7 Z719 7),Z5400,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6108,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6888,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u23 23),Z5577,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u104 Z1952 104),Z6394,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2815 126),Z7358,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5005,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5800,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6592,Z2233,Z2233⟩,⟨(R u57 Z3032 57),Z7621,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,(R Z5291 u127 127),Z609,Z609⟩,⟨Z1487,Z5966,Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z6796,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3376⟩,⟨⟨(R u1 Z817 1),Z5424,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z6160,Z1743,Z1743⟩,⟨Z2619,Z6949,Z2619,Z2619⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5723,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6434,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u87 Z2858 87),Z7498,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u76 Z477 76),Z5037,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1331,Z5828,Z1331,Z1331⟩,⟨(R (R Z2268 u12 12) u36 36),Z6650,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3118 u128 128),Z7694,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z653,Z5318,Z653,Z653⟩,⟨(R u126 Z1546 126),Z5998,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6817,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3441⟩,⟨⟨Z882,Z5476,Z882,Z882⟩,⟨(R Z1790 u36 36),Z6212,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2661,Z7000,Z2661,Z2661⟩,Z3651⟩⟩,⟨⟨⟨Z270,Z4723,Z270,Z270⟩,⟨Z1123,(R Z5751 u127 127),Z1123,Z1123⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z7543,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨Z1373,Z5847,Z1373,Z1373⟩,⟨(R u76 Z2284 76),Z6713,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3209 126),Z7817,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z691,Z5375,Z691,Z691⟩,⟨(R u96 Z1638 96),Z6040,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2518 57),Z6847,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3503⟩,⟨⟨(R u20 Z926 20),(R Z5498 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6264,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2694,Z7105,Z2694,Z2694⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z986 20),Z5557,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6350,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2764,Z7254,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),Z4957,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5781,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2186,Z6536,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7588,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),Z5266,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 Z1427 96),(R Z5867 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2345,Z6769,Z2345,Z2345⟩,Z3323⟩,⟨⟨(R u7 Z725 7),Z5406,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6118,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6892,Z2596,Z2596⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1051 87),Z5581,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1957,Z6404,Z1957,Z1957⟩,⟨Z2825,Z7403,Z2825,Z2825⟩⟩,⟨⟨Z440,Z5014,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5806 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6602,Z2238,Z2238⟩,⟨(R u121 Z3047 121),Z7631,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z623,Z5296,Z623,Z623⟩,⟨Z1497,Z5974,Z1497,Z1497⟩,⟨Z2404,Z6803,Z2404,Z2404⟩,Z3386⟩,⟨⟨(R u65 Z845 65),Z5428,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1750 100),Z6172,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2635,Z6958,Z2635,Z2635⟩,Z3611⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4195,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5734,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6442,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2885,Z7506,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z481 76),(R Z5041 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1340,(R Z5834 u127 127),Z1340,Z1340⟩,⟨(R u76 Z2272 76),Z6666,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3123 u128 128),Z7728,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5324,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1576 u32 32),Z6006,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u64 Z2473 64),Z6829,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3447⟩,⟨⟨Z907,Z5481,Z907,Z907⟩,⟨(R u100 Z1799 100),Z6226,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,Z7015,Z2665,Z2665⟩,Z3668⟩⟩,⟨⟨⟨Z292,Z4921,Z292,Z292⟩,⟨Z1127,Z5758,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z6496,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2949 121),Z7554,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z535,Z5202,Z535,Z535⟩,⟨Z1386,(R Z5851 u127 127),Z1386,Z1386⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6729,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u64 Z3220 64),Z7831,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z696,Z5382,Z696,Z696⟩,⟨(R u96 Z1649 96),Z6056,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2542 121),Z6861,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3515⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5503,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6286,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u100 Z2700 100),Z7128,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z975 20),(R Z5508 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1879,Z6298,Z1879,Z1879⟩,⟨(R Z2714 u84 84),Z7162,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4933,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5767 u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2151,Z6508,Z2151,Z2151⟩,⟨(R u121 Z2954 121),Z7567,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z576 76),Z5215,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1391,(R Z5856 u127 127),Z1391,Z1391⟩,⟨(R (R Z2319 u46 46) u61 61),Z6746,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z703,(R Z5389 u127 127),Z703,Z703⟩,⟨(R (R u96 Z1658 96) u128 128),Z6076,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 Z2551 121),Z6872,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3805,Z35,Z35⟩,⟨(R u20 Z992 20),Z5566,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1924,Z6364,Z1924,Z1924⟩,⟨(R u126 Z2800 126),Z7312,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4964,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5787 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6558,Z2196,Z2196⟩,⟨(R u57 Z3019 57),Z7594,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z593 76),Z5275,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5872 u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2382 126),Z6777,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3352⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5412,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1729,Z6130,Z1729,Z1729⟩,⟨Z2607,Z6898,Z2607,Z2607⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1060 87),(R Z5586 u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u104 Z1966 104),Z6414,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2836,Z7436,Z2836,Z2836⟩⟩,⟨⟨(R Z464 u12 12),(R Z5020 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5815 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2243,Z6628,Z2243,Z2243⟩,⟨(R Z3069 u127 127),Z7649,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z644,(R Z5306 u127 127),Z644,Z644⟩,⟨(R u126 Z1535 126),Z5984,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2426,Z6808,Z2426,Z2426⟩,Z3415⟩,⟨⟨(R u65 Z856 65),Z5462,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z6188,Z1757,Z1757⟩,⟨Z2646,Z6972,Z2646,Z2646⟩,Z3635⟩⟩,⟨⟨⟨Z247,Z4655,Z247,Z247⟩,⟨Z1106,Z5741,Z1106,Z1106⟩,⟨(R u57 Z2093 57),Z6452,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u104 Z2916 104),Z7523,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z486,Z5048,Z486,Z486⟩,⟨Z1352,Z5839,Z1352,Z1352⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6698,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3198 126),Z7747,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z680,Z5337,Z680,Z680⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6020,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u104 Z2491 104),Z6836,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3469⟩,⟨⟨(R Z912 u84 84),Z5491,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1848 100),Z6244,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u20 Z2673 20),Z7035,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z979 20),Z5540,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1894,Z6308,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z7179,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4942,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5772,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6520,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z7580,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z580 76),Z5220,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u20 Z1396 20),Z5860,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2326,Z6753,Z2326,Z2326⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z713 7),(R Z5396 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6100,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z5571 u127 127),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z6376,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z7342,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4976,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5794,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z6576,Z2222,Z2222⟩,⟨(R u57 Z3029 57),Z7612,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z597 76),Z5287,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5960,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6791,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3372⟩,⟨⟨(R u96 Z800 96),(R Z5416 u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1739 100),Z6148,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2612,Z6938,Z2612,Z2612⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u69 69),(R Z5716 u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1993 7),Z6424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u23 23),Z7490,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z472,(R Z5028 u127 127),Z472,Z472⟩,⟨(R (R Z1314 u30 30) u58 58),Z5821,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6644,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u64 Z3089 64),Z7688,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z650 u69 69),(R Z5311 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5992,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6814,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3427⟩,⟨⟨(R u20 Z875 20),Z5471,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1787 u36 36),Z6196,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2657,Z6992,Z2657,Z2657⟩,Z3645⟩⟩,⟨⟨⟨Z267,(R Z4691 u127 127),Z267,Z267⟩,⟨Z1118,Z5748,Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z6468,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u128 128),Z7530,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z5054,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1364,Z5844,Z1364,Z1364⟩,⟨(R u76 Z2281 76),Z6708,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3206 126),Z7768,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z686,Z5371,Z686,Z686⟩,⟨(R u96 Z1634 96),Z6028,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2507,Z6844,Z2507,Z2507⟩,Z3473⟩,⟨⟨(R Z916 u84 84),Z5495,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1853 100),Z6256,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u20 Z2681 20),Z7085,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R Z5550 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1903,Z6342,Z1903,Z1903⟩,⟨Z2755,Z7217,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z336 7),Z4949,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5777,Z1182,Z1182⟩,⟨Z2180,Z6528,Z2180,Z2180⟩,⟨(R u121 Z2962 121),Z7585,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z585 76),Z5233,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u96 Z1421 96),Z5864,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2339,Z6760,Z2339,Z2339⟩,Z3320⟩,⟨⟨(R u7 Z720 7),Z5401,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6112,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6889,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u23 23),Z5578,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u104 Z1953 104),Z6398,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2816 126),Z7366,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z5010,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z5801 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z6594,Z2234,Z2234⟩,⟨(R u57 Z3033 57),Z7622,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,Z5292,Z615,Z615⟩,⟨Z1490,Z5968,Z1490,Z1490⟩,⟨Z2396,Z6799,Z2396,Z2396⟩,Z3382⟩,⟨⟨(R u1 Z823 1),Z5425,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z6162,Z1744,Z1744⟩,⟨Z2620,Z6955,Z2620,Z2620⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5724 u127 127),Z1082,Z1082⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6436,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u87 Z2864 87),Z7499,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u76 Z478 76),Z5038,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1336,Z5829,Z1336,Z1336⟩,⟨Z2269,Z6652,Z2269,Z2269⟩,⟨(R Z3119 u128 128),Z7695,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z654,Z5320,Z654,Z654⟩,⟨Z1553,Z6000,Z1553,Z1553⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,Z3443⟩,⟨⟨Z895,Z5477,Z895,Z895⟩,⟨Z1791,Z6218,Z1791,Z1791⟩,⟨Z2662,Z7009,Z2662,Z2662⟩,Z3661⟩⟩,⟨⟨⟨Z271,(R Z4727 u127 127),Z271,Z271⟩,⟨Z1124,(R Z5752 u127 127),Z1124,Z1124⟩,⟨(R u121 Z2121 121),Z6488,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z7544,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z522 76),Z5198,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1375,Z5848,Z1375,Z1375⟩,⟨(R u100 Z2285 100),Z6717,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7821,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z692,Z5376,Z692,Z692⟩,⟨(R u96 Z1640 96),Z6044,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2535 121),Z6849,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3505⟩,⟨⟨(R Z943 u23 23),Z5499,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u100 Z1859 100),Z6268,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2695 100),Z7108,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z987 20),(R Z5558 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6352,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2766,Z7262,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z342 7),Z4959,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u87 Z1212 87),(R Z5782 u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2187,Z6538,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7589,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5267 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1430 76),(R Z5868 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2346,Z6770,Z2346,Z2346⟩,Z3324⟩,⟨⟨Z758,(R Z5407 u127 127),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z6893,Z2598,Z2598⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1053 87),Z5582,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1959,Z6406,Z1959,Z1959⟩,⟨Z2826,Z7409,Z2826,Z2826⟩⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨(R u121 Z1280 121),Z5809,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,⟨(R u121 Z3048 121),Z7632,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R Z5297 u127 127),Z625,Z625⟩,⟨Z1498,Z5976,Z1498,Z1498⟩,⟨Z2407,Z6804,Z2407,Z2407⟩,Z3388⟩,⟨⟨(R u65 Z847 65),Z5429,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),Z6176,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2637,Z6960,Z2637,Z2637⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5735,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6444,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u64 Z2887 64),Z7512,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z482 76),Z5044,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1341,Z5835,Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6668,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7732,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5325,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1577 u23 23) u32 32),Z6008,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R u104 Z2482 104),Z6831,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3454⟩,⟨⟨Z908,Z5484,Z908,Z908⟩,⟨Z1805,Z6228,Z1805,Z1805⟩,⟨Z2666,Z7021,Z2666,Z2666⟩,Z3670⟩⟩,⟨⟨⟨Z293,Z4922,Z293,Z293⟩,⟨Z1128,Z5759,Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z6498,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2950 121),Z7555,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5204,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1387,(R Z5852 u127 127),Z1387,Z1387⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨(R u64 Z3221 64),Z7840,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z699,Z5383,Z699,Z699⟩,⟨(R (R u96 Z1654 96) u128 128),Z6060,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2544 121),Z6865,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3517⟩,⟨⟨(R u20 Z971 20),Z5504,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6288,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2703,Z7133,Z2703,Z2703⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z976 20),Z5535,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1885,Z6300,Z1885,Z1885⟩,⟨Z2719,Z7171,Z2719,Z2719⟩⟩,⟨⟨(R Z298 u69 69),Z4935,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5768,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6510,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7568,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z577 76),Z5216,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,Z5857,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z6748,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z704,Z5390,Z704,Z704⟩,⟨Z1659,Z6090,Z1659,Z1659⟩,⟨Z2556,Z6879,Z2556,Z2556⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z994 20),Z5567,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1931,Z6366,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z7317,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4965 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5788 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6562,Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z7595,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5276 u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,Z5954,Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z6780,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3353⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5413,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R Z1734 u36 36),Z6132,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2608,Z6899,Z2608,Z2608⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1062 87),Z5708,(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨Z1975,Z6416,Z1975,Z1975⟩,⟨Z2839,Z7442,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z467 76),Z5022,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5816 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2245,Z6632,Z2245,Z2245⟩,⟨Z3071,Z7650,Z3071,Z3071⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5308,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u126 Z1536 126),Z5986,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2427,Z6810,Z2427,Z2427⟩,Z3422⟩,⟨⟨Z859,(R Z5463 u127 127),Z859,Z859⟩,⟨Z1758,Z6190,Z1758,Z1758⟩,⟨Z2647,Z6978,Z2647,Z2647⟩,Z3641⟩⟩,⟨⟨⟨Z259,Z4661,Z259,Z259⟩,⟨Z1108,(R Z5742 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6456,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2917,Z7527,Z2917,Z2917⟩⟩,⟨⟨Z491,(R Z5050 u127 127),Z491,Z491⟩,⟨Z1358,Z5840,Z1358,Z1358⟩,⟨(R u76 Z2278 76),Z6700,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3199 126),Z7752,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z682,(R Z5339 u127 127),Z682,Z682⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6022,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u104 Z2495 104),Z6837,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3470⟩,⟨⟨(R Z913 u84 84),Z5492,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6248,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u20 Z2675 20),Z7036,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z980 20),Z5547,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1895,Z6316,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),Z7184,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4945,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5773 u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2171,Z6522,Z2171,Z2171⟩,⟨(R u121 Z2959 121),Z7581,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5221 u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1398,(R Z5861 u127 127),Z1398,Z1398⟩,⟨Z2330,Z6755,Z2330,Z2330⟩,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨(R u7 Z714 7),Z5397,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6102,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6886,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,Z5575,Z1041,Z1041⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6386,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z7349,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5796,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z6580,Z2226,Z2226⟩,⟨(R u57 Z3030 57),Z7615,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z598 76),Z5288,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5962,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6793,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3373⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5417 u127 127),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u100 Z1740 100),Z6156,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z6944,Z2613,Z2613⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5718,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,Z7491,Z2852,Z2852⟩⟩,⟨⟨Z473,Z5032,Z473,Z473⟩,⟨Z1319,(R Z5822 u127 127),Z1319,Z1319⟩,⟨(R (R Z2266 u12 12) u36 36),Z6646,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3091,Z7691,Z3091,Z3091⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5312 u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u126 Z1544 126),Z5994,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6815,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3428⟩,⟨⟨(R u20 Z877 20),(R Z5472 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1788 u36 36),Z6200,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2658,Z6993,Z2658,Z2658⟩,Z3647⟩⟩,⟨⟨⟨Z268,Z4699,Z268,Z268⟩,⟨Z1119,(R Z5749 u127 127),Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z6472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z7539,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5055 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1365,Z5845,Z1365,Z1365⟩,⟨(R u100 Z2282 100),Z6710,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3207 126),Z7801,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z689,(R Z5372 u127 127),Z689,Z689⟩,⟨(R u96 Z1635 96),Z6030,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u57 Z2509 57),Z6845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3500⟩,⟨⟨Z917,Z5496,Z917,Z917⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6260,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u20 Z2684 20),Z7096,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z984 20),Z5551,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1905,Z6344,Z1905,Z1905⟩,⟨Z2757,Z7218,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z4950,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1195 20),(R Z5778 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2183,Z6530,Z2183,Z2183⟩,⟨(R u121 Z2963 121),Z7586,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5234 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1423 76),(R Z5865 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2342,Z6762,Z2342,Z2342⟩,Z3321⟩,⟨⟨(R u7 Z722 7),(R Z5402 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2590,Z6890,Z2590,Z2590⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u23 23),Z5579,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u104 Z1954 104),Z6400,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2818 126),Z7368,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5011 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5804,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6596,Z2236,Z2236⟩,⟨(R u57 Z3034 57),Z7628,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z5294,Z620,Z620⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨Z2401,Z6800,Z2401,Z2401⟩,Z3384⟩,⟨⟨(R u65 Z840 65),Z5426,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z6164,Z1746,Z1746⟩,⟨Z2623,Z6956,Z2623,Z2623⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1088,Z5732,Z1088,Z1088⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6438,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7500,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),Z5039,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1337,(R Z5831 u127 127),Z1337,Z1337⟩,⟨(R u100 Z2270 100),Z6660,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3120 u128 128),Z7696,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z657,Z5321,Z657,Z657⟩,⟨Z1566,Z6002,Z1566,Z1566⟩,⟨Z2461,Z6819,Z2461,Z2461⟩,Z3445⟩,⟨⟨Z897,Z5479,Z897,Z897⟩,⟨(R u100 Z1793 100),Z6222,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2663,Z7010,Z2663,Z2663⟩,Z3663⟩⟩,⟨⟨⟨Z290,(R Z4729 u127 127),Z290,Z290⟩,⟨Z1125,Z5754,Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z6492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7545,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z523 76),Z5199,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1379,(R Z5849 u127 127),Z1379,Z1379⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6718,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u64 Z3217 64),Z7822,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z693,Z5380,Z693,Z693⟩,⟨(R u96 Z1643 96),Z6048,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2538 121),Z6856,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3509⟩,⟨⟨(R u87 Z956 87),Z5500,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u100 Z1860 100),Z6272,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2697,Z7118,Z2697,Z2697⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z988 20),Z5561,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6356,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2767,Z7263,Z2767,Z2767⟩⟩,⟨⟨Z387,Z4961,Z387,Z387⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5784,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2188,Z6542,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7590,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5270,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5869,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2347,Z6771,Z2347,Z2347⟩,Z3326⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5408,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1704 65),Z6124,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2599,Z6894,Z2599,Z2599⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,(R Z5583 u127 127),Z1054,Z1054⟩,⟨(R u104 Z1962 104),Z6408,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2827,Z7412,Z2827,Z2827⟩⟩,⟨⟨Z460,Z5017,Z460,Z460⟩,⟨Z1282,(R Z5810 u127 127),Z1282,Z1282⟩,⟨Z2240,Z6608,Z2240,Z2240⟩,⟨(R u121 Z3058 121),Z7633,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z631,Z5299,Z631,Z631⟩,⟨Z1499,Z5978,Z1499,Z1499⟩,⟨Z2413,Z6805,Z2413,Z2413⟩,Z3390⟩,⟨⟨(R u65 Z851 65),(R Z5430 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1753 100),Z6180,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2642,Z6961,Z2642,Z2642⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4313,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5736,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R u104 Z2907 104),Z7520,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z483,Z5045,Z483,Z483⟩,⟨Z1346,(R Z5836 u127 127),Z1346,Z1346⟩,⟨Z2274,Z6672,Z2274,Z2274⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7738,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5326 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1578 u23 23) u32 32),Z6014,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u104 Z2485 104),Z6832,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3455⟩,⟨⟨Z909,(R Z5487 u127 127),Z909,Z909⟩,⟨(R (R Z1817 u67 67) u103 103),Z6232,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2667,Z7025,Z2667,Z2667⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4927,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5760 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,⟨(R u121 Z2951 121),Z7563,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z573 76),Z5206,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1388,Z5853,Z1388,Z1388⟩,⟨Z2310,Z6735,Z2310,Z2310⟩,⟨Z3231,Z7842,Z3231,Z3231⟩⟩,⟨⟨Z700,Z5384,Z700,Z700⟩,⟨(R (R u96 Z1655 96) u128 128),Z6062,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2547 121),Z6867,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3519⟩,⟨⟨(R u20 Z972 20),(R Z5505 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u100 Z1868 100),Z6292,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2704 100),Z7134,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z977 20),Z5537,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1888,Z6304,Z1888,Z1888⟩,⟨Z2732,Z7172,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z304 7),(R Z4936 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5770,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6512,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7576,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z578 76),Z5217,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,Z5858,Z1393,Z1393⟩,⟨Z2323,Z6750,Z2323,Z2323⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z707 7),Z5393,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6092,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6883,Z2560,Z2560⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5569,Z1023,Z1023⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6370,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7322,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4972,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5790,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z6564,Z2207,Z2207⟩,⟨(R u57 Z3021 57),Z7596,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z595 76),Z5283,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6782,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3355⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z5414 u127 127),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R Z1735 u36 36),Z6134,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2610,Z6900,Z2610,Z2610⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1064 87),Z5710,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u7 Z1990 7),Z6418,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2842,Z7449,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z469 76),Z5026,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1312 u58 58),Z5817,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2248,Z6638,Z2248,Z2248⟩,⟨(R u64 Z3077 64),Z7651,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5309 u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5988,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2428,Z6811,Z2428,Z2428⟩,Z3424⟩,⟨⟨Z864,Z5466,Z864,Z864⟩,⟨Z1763,Z6192,Z1763,Z1763⟩,⟨Z2648,Z6990,Z2648,Z2648⟩,Z3642⟩⟩,⟨⟨⟨Z262,Z4667,Z262,Z262⟩,⟨Z1109,Z5744,Z1109,Z1109⟩,⟨(R u57 Z2100 57),Z6460,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u104 Z2920 104),Z7528,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z493,Z5052,Z493,Z493⟩,⟨Z1359,Z5841,Z1359,Z1359⟩,⟨(R u100 Z2279 100),Z6702,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3204 126),Z7753,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z683,Z5366,Z683,Z683⟩,⟨(R u87 Z1590 87),Z6024,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u104 Z2498 104),Z6838,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3471⟩,⟨⟨(R Z914 u84 84),(R Z5493 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6252,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2677,Z7067,Z2677,Z2677⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z981 20),Z5548,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1897,Z6324,Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z7186,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4946,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5774,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,⟨(R u121 Z2960 121),Z7582,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z583 76),Z5225,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u20 Z1403 20),(R Z5862 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2334,Z6756,Z2334,Z2334⟩,Z3318⟩,⟨⟨(R u7 Z716 7),Z5399,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6104,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6887,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u23 23),(R Z5576 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u104 Z1951 104),Z6390,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2813 126),Z7353,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4978 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5799,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,Z6586,Z2228,Z2228⟩,⟨(R u57 Z3031 57),Z7616,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,Z5290,Z599,Z599⟩,⟨Z1485,Z5964,Z1485,Z1485⟩,⟨(R u126 Z2393 126),Z6795,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3375⟩,⟨⟨Z811,Z5423,Z811,Z811⟩,⟨(R u100 Z1741 100),Z6158,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2616,Z6946,Z2616,Z2616⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5719,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6428,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u87 Z2855 87),Z7497,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨Z476,Z5036,Z476,Z476⟩,⟨Z1328,(R Z5827 u127 127),Z1328,Z1328⟩,⟨(R (R Z2267 u12 12) u36 36),Z6648,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3095 u58 58),Z7693,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z652,Z5317,Z652,Z652⟩,⟨(R u126 Z1545 126),Z5996,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6816,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3430⟩,⟨⟨(R u20 Z879 20),Z5474,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1789 u36 36),Z6206,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2660,Z6997,Z2660,Z2660⟩,Z3649⟩⟩,⟨⟨⟨Z269,(R Z4707 u127 127),Z269,Z269⟩,⟨Z1121,Z5750,Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6480,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z7540,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z5056 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R Z5846 u127 127),Z1369,Z1369⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6712,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3208 126),Z7813,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z690,Z5373,Z690,Z690⟩,⟨(R u96 Z1637 96),Z6032,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2512 57),Z6846,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3501⟩,⟨⟨(R u20 Z919 20),Z5497,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6262,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2693,Z7097,Z2693,Z2693⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z985 20),Z5552,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1914,Z6348,Z1914,Z1914⟩,⟨Z2761,Z7224,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R Z4951 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5780,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2185,Z6532,Z2185,Z2185⟩,⟨(R u121 Z2964 121),Z7587,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z587 76),Z5261,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5866,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2344,Z6768,Z2344,Z2344⟩,Z3322⟩,⟨⟨(R u7 Z723 7),Z5405,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6116,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2593,Z6891,Z2593,Z2593⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1050 87),(R Z5580 u127 127),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1955,Z6402,Z1955,Z1955⟩,⟨Z2821,Z7398,Z2821,Z2821⟩⟩,⟨⟨Z436,Z5012,Z436,Z436⟩,⟨(R u121 Z1277 121),Z5805,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z6600,Z2237,Z2237⟩,⟨(R u121 Z3046 121),Z7630,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z5295,Z621,Z621⟩,⟨Z1496,Z5972,Z1496,Z1496⟩,⟨Z2402,Z6802,Z2402,Z2402⟩,Z3385⟩,⟨⟨(R u65 Z843 65),Z5427,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1749 100),Z6168,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2632,Z6957,Z2632,Z2632⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3887,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5733,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2070 104),Z6440,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2878,Z7502,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z480 76),Z5040,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1339,Z5833,Z1339,Z1339⟩,⟨Z2271,Z6664,Z2271,Z2271⟩,⟨Z3121,Z7716,Z3121,Z3121⟩⟩,⟨⟨Z663,Z5323,Z663,Z663⟩,⟨(R (R Z1574 u23 23) u32 32),Z6004,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u64 Z2464 64),Z6825,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3446⟩,⟨⟨Z899,(R Z5480 u127 127),Z899,Z899⟩,⟨(R u100 Z1794 100),Z6224,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2664,Z7014,Z2664,Z2664⟩,Z3666⟩⟩,⟨⟨⟨Z291,(R Z4731 u127 127),Z291,Z291⟩,⟨Z1126,Z5755,Z1126,Z1126⟩,⟨(R u121 Z2125 121),Z6494,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7551,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),Z5201,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1384,Z5850,Z1384,Z1384⟩,⟨(R u76 Z2287 76),Z6720,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 Z3219 64),Z7830,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z695,(R Z5381 u127 127),Z695,Z695⟩,⟨(R u96 Z1646 96),Z6052,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3512⟩,⟨⟨(R u87 Z961 87),(R Z5502 u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6284,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u100 Z2698 100),Z7126,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z989 20),Z5562,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1922 u69 69),Z6358,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2770,Z7270,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z389 1),Z4962,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R Z5785 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7591,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),Z5271,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u96 Z1433 96),(R Z5870 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2377 126),Z6772,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3339⟩,⟨⟨(R Z780 u12 12),Z5409,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨Z2602,Z6895,Z2602,Z2602⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,Z5584,Z1056,Z1056⟩,⟨(R u104 Z1963 104),Z6410,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2830,Z7413,Z2830,Z2830⟩⟩,⟨⟨(R Z461 u12 12),Z5018,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1288,(R Z5813 u127 127),Z1288,Z1288⟩,⟨Z2241,Z6622,Z2241,Z2241⟩,⟨(R u121 Z3059 121),Z7646,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,Z5301,Z632,Z632⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5980,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2423,Z6806,Z2423,Z2423⟩,Z3412⟩,⟨⟨(R u65 Z853 65),Z5457,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1754 100),Z6182,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2643,Z6965,Z2643,Z2643⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4603,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5737 u127 127),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z6448,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2910 104),Z7521,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z484,(R Z5046 u127 127),Z484,Z484⟩,⟨Z1347,(R Z5837 u127 127),Z1347,Z1347⟩,⟨(R u76 Z2275 76),Z6690,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7740,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5333,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1579 u23 23),Z6016,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2487,Z6833,Z2487,Z2487⟩,Z3456⟩,⟨⟨Z910,Z5488,Z910,Z910⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6236,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2668,Z7026,Z2668,Z2668⟩,Z3674⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4930,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5765,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2138,Z6502,Z2138,Z2138⟩,⟨(R u121 Z2952 121),Z7565,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5207 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1389,Z5854,Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z6737,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3237 u61 61),Z7852,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z701,Z5386,Z701,Z701⟩,⟨(R (R u96 Z1656 96) u128 128),Z6068,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 Z2548 121),Z6868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3521⟩,⟨⟨(R u20 Z973 20),Z5506,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,Z6294,Z1871,Z1871⟩,⟨(R u100 Z2706 100),Z7136,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35361 ok35361)
