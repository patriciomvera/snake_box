import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s15584 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 3691405347) (lf 6510288977) (lf 9150503889449974857772)) (node (lf 12013756563) (lf 34638576148527) (lf 1859795) (lf 954868681233039424)) (node (lf 18143888187405) (lf 58829979639883) (lf 3391835) (lf 5903624711100845686792)) (node (lf 30239724216359) (lf 122610110881943) (lf 1026943869403299936) (lf 6494001601647080685604))) (node (node (lf 13221601413) (lf 12684927125) (lf 15369789603) (lf 7896071254737473241142)) (node (lf 10671546515) (lf 869299194036617376) (lf 8121032793) (lf 1026926275002662976)) (node (lf 10805829787) (lf 8117504253868195217548) (lf 3441003) (lf 7969741112153366380552)) (node (lf 57727112241161) (lf 14564384981) (lf 9150503880653881835548) (lf 6789167522324991524902))) (node (node (lf 95118293082253) (lf 9076653868811560468630) (lf 66527500755045) (lf 1008906379203444790)) (node (lf 14563942549) (lf 55531042021381) (lf 3195139) (lf 1008922871609426004)) (node (lf 10805813393) (lf 1728595) (lf 3506553) (lf 6125039685380314759180)) (node (lf 102266125508770) (lf 122610245066955) (lf 954868679756480552) (lf 102266125508770))) (node (node (lf 5435957257) (lf 855787295844221098) (lf 1941737) (lf 9150593969139103825978)) (node (lf 120407194837147) (lf 1630279) (lf 3359035) (lf 9150612001129799385178)) (node (lf 12013854883) (lf 1531272257522516036) (lf 1008911876090232839) (lf 7969714097152671875092)) (node (lf 103915728511117) (lf 8265136760400524181660) (lf 1117012562409111592) (lf 103915728511117)))) (node (node (node (lf 1597573) (lf 1466531) (lf 123710025113761) (lf 8265105209906579554348)) (node (lf 1220755) (lf 12819325111) (lf 2023543) (lf 8412679173491640680512)) (node (lf 88521223397525) (lf 14631403723) (lf 3514795) (lf 6493974564656153624584)) (node (lf 100066766635142) (lf 9076798002144061571270) (lf 1117018060974129252) (lf 7674593222366639472676))) (node (node (lf 73735) (lf 103366039732372) (lf 1603336999258325028) (lf 9150449851752004452406)) (node (lf 14429905047) (lf 14161584323) (lf 136905708208312) (lf 1116998268758081600)) (node (lf 12819095707) (lf 8707854109071898083468) (lf 3482023) (lf 7969786148149640167432)) (node (lf 31338833158153) (lf 1777879) (lf 9150593952646429409308) (lf 7969786164642314584102))) (node (node (lf 112711552966797) (lf 66524279136297) (lf 1908965) (lf 1116992771199942710)) (node (lf 12416458889) (lf 117111747289283) (lf 3227913) (lf 9150611997831264501844)) (node (lf 123705863938193) (lf 14430150867) (lf 1008892087498440732) (lf 7674584201973245181964)) (node (lf 12483649698) (lf 990912328639266970) (lf 1026926274868150312) (lf 12483649698))) (node (node (lf 14026940557) (lf 12953559227) (lf 1712305) (lf 7822338327135587500096)) (node (lf 102815008776339) (lf 15638143173) (lf 3522875) (lf 9150612004428334268512)) (node (lf 8338730055520019054755) (lf 117112149942421) (lf 105562176798784) (lf 6125039693076896153626)) (node (lf 8707709976289488486540) (lf 15101321435) (lf 1117015860944044072) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 12550824099) (lf 1013431976714698912) (lf 9150593961442522431532)) (node (lf 1286293) (lf 106115691389089) (lf 7986798679) (lf 8265123235300205346880)) (node (lf 103914654638221) (lf 44535388921925) (lf 3457381) (lf 6789140484234552836104)) (node (lf 31338833174565) (lf 9076798002144061472918) (lf 9150359765465805717532) (lf 7674611236765148987428))) (node (node (lf 1368199) (lf 93696104730989123407855654) (lf 1062977070778040516) (lf 8265096208204882935862)) (node (lf 12416376981) (lf 15235342531) (lf 15839494332) (lf 9150593979034708475980)) (node (lf 14966841503) (lf 1712333) (lf 3473779) (lf 8560289124092278980616)) (node (lf 57728186064937) (lf 16711950553) (lf 1116987273641295912) (lf 8560118003799113007142))) (node (node (lf 918828892453732493) (lf 12953526455) (lf 199018786078762) (lf 9150449853951027707962)) (node (lf 972865490509791368) (lf 15369609413) (lf 3490077) (lf 8412724221582542372950)) (node (lf 15101075617) (lf 14698602707) (lf 136348502523944) (lf 8560036924712169029644)) (node (lf 1351106279510458380) (lf 14832853197) (lf 1008918473160097832) (lf 1351106279510458380))) (node (node (lf 14027202705) (lf 1581245) (lf 15638077617) (lf 8412634137495366893632)) (node (lf 837756402579759250) (lf 1044949476048404616) (lf 3490125) (lf 1117018059967348836)) (node (lf 11611185315) (lf 972894631594852500) (lf 1117004866834595916) (lf 6125057710773940551712)) (node (lf 35737416605737) (lf 14967070935) (lf 8264961094718503436332) (lf 35737416605737)))) (node (node (node (lf 4630585349) (lf 12685041813) (lf 6913040483) (lf 8264979114614571089974)) (node (lf 1745045) (lf 106115288670369) (lf 2023639) (lf 8412724209487914467392)) (node (lf 8117414157133615939724) (lf 114912724033677) (lf 3408231) (lf 8560027915313891016712)) (node (lf 26940786663433) (lf 66526426882133) (lf 7822284264148849655836) (lf 8560081973902582349860))) (node (node (lf 1187977) (lf 9076653869361651925158) (lf 13208400238713586335814) (lf 9150548930943806783542)) (node (lf 14563860617) (lf 1613893) (lf 16510599358) (lf 8412679184486756958292)) (node (lf 106113677910173) (lf 1843409) (lf 3375481) (lf 6125012663782550487052)) (node (lf 89464347826477860678565896) (lf 1558297154224275482) (lf 1116992771199516712) (lf 8560289140584953397286))) (node (node (lf 1302673) (lf 1414164371814629418) (lf 1941677) (lf 9150539925943575281722)) (node (lf 972878685320413320) (lf 117111747289221) (lf 3522861) (lf 9150611998930776129622)) (node (lf 11476967587) (lf 14698569875) (lf 1008906381149601846) (lf 6789095454835348815892)) (node (lf 97318390292621) (lf 15101304989) (lf 1117009263874179112) (lf 97318390292621))) (node (node (lf 10403094675) (lf 1548445) (lf 1666396739890462770) (lf 8043735284817523802176)) (node (lf 981886983952621714) (lf 1663051) (lf 3424597) (lf 5682227753418909384712)) (node (lf 15369347237) (lf 52232775721031) (lf 1008923973335646294) (lf 7969741125347505913888)) (node (lf 12953460881) (lf 1008928926708973726) (lf 7822284272944942678060) (lf 12953460881))))) (node (node (node (node (lf 1106053) (lf 3691405331) (lf 53332287299617) (lf 7896161321232462676012)) (node (lf 14161240211) (lf 12953575611) (lf 1859763) (lf 9150539929242110165056)) (node (lf 1279039888305635348) (lf 120410282221763) (lf 3440987) (lf 5903651732698609958920)) (node (lf 56628540153895) (lf 122609976631495) (lf 123154362843232) (lf 6789149506826970382372))) (node (node (lf 11074183301) (lf 103366442500260) (lf 125359560868002) (lf 8265006136212335362102)) (node (lf 12282159251) (lf 869298094524989600) (lf 8120901689) (lf 1026926275271098432)) (node (lf 12819112095) (lf 8707800064226900869260) (lf 3457387) (lf 8191102041038283653128)) (node (lf 31339370061861) (lf 14564384981) (lf 9150539909450900865052) (lf 8560054953404329705510))) (node (node (lf 112710479126669) (lf 1515577) (lf 57731273498665) (lf 9150593966940080570422)) (node (lf 12416360585) (lf 13758931139) (lf 3547567) (lf 1008922871877861460)) (node (lf 12953329821) (lf 5839167571) (lf 3219847) (lf 6789122472035066576908)) (node (lf 11544125602) (lf 999920078253867210) (lf 963875879145439272) (lf 11544125602))) (node (node (lf 9731940489) (lf 855787295844221082) (lf 1941713) (lf 9150611983537613340730)) (node (lf 102814874558611) (lf 117661100425350) (lf 3391803) (lf 1117012562409209946)) (node (lf 15235080355) (lf 1531272257522515988) (lf 1008911878707740736) (lf 6493974572352735019030)) (node (lf 103915460010125) (lf 1826911) (lf 1026943867054456872) (lf 103915460010125)))) (node (node (node (lf 1204359) (lf 1466515) (lf 123709890896033) (lf 9150548925446248644652)) (node (lf 14295408787) (lf 12819325087) (lf 8121147495) (lf 963875880219361344)) (node (lf 88521223397517) (lf 119860459299010) (lf 3375461) (lf 8560009900915381501960)) (node (lf 12215181446) (lf 8191327264458147414166) (lf 136348502524006) (lf 7969741127546529169444))) (node (node (lf 188423) (lf 103366442385556) (lf 128108474425509) (lf 8265060179407863906358)) (node (lf 7896026205551422750854) (lf 15235326147) (lf 1941725) (lf 9150539935839179931724)) (node (lf 14966579355) (lf 1712209) (lf 3359091) (lf 8560081958509419560968)) (node (lf 57728185999397) (lf 15101272277) (lf 9150611967044938924060) (lf 8560081975002093977638))) (node (node (lf 774704907479523460) (lf 66524816023593) (lf 16712016101) (lf 7822284280641524072506)) (node (lf 14564139169) (lf 125907840311491) (lf 3211535) (lf 1117009263874326612)) (node (lf 123708011454621) (lf 14698586323) (lf 1116978478555529244) (lf 6272640659568023879692)) (node (lf 26941055131661) (lf 999919527894007962) (lf 105559961894952) (lf 26941055131661))) (node (node (lf 11879456905) (lf 1548475) (lf 15906709713) (lf 7896125303430559924288)) (node (lf 120407194820755) (lf 15637979273) (lf 3547567) (lf 123152416686176)) (node (lf 1351717) (lf 121510330671253) (lf 105562176831552) (lf 6789122479731647971354)) (node (lf 8707709974640019669132) (lf 15101321431) (lf 1117018059967332392) (lf 8707709974640019669132)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 1013431976446263456) (lf 9150611975841031946284)) (node (lf 14295474325) (lf 106115691323553) (lf 7986798647) (lf 8412697187890150195264)) (node (lf 6936696433977169445004) (lf 44535388872717) (lf 3506533) (lf 7674584199774221926408)) (node (lf 22542605918217) (lf 9076798001593970114710) (lf 8264961085922410414108) (lf 6789194542823244169252))) (node (node (lf 1630343) (lf 93696104703966975552176150) (lf 1062977070778040484) (lf 9150539923744552026166)) (node (lf 14563860629) (lf 14161633475) (lf 2023615) (lf 9150611993433217990732)) (node (lf 1318945) (lf 15101206733) (lf 3506547) (lf 6124985642184786214924)) (node (lf 57727649128457) (lf 1843417) (lf 963870381587218472) (lf 8560199068592405823526))) (node (node (lf 918828892453707908) (lf 1581241) (lf 1630361895557480490) (lf 9150503897146556252218)) (node (lf 972878685320429716) (lf 15369674949) (lf 3408169) (lf 1008923971389489238)) (node (lf 123708011454609) (lf 14430134467) (lf 1008900883591462956) (lf 7453367388276404027404)) (node (lf 1351104630041640972) (lf 14832853149) (lf 1117004865827602472) (lf 1351104630041640972))) (node (node (lf 7674638256168252833928) (lf 12953559213) (lf 129757943038128) (lf 918839884214009920)) (node (lf 981871590655615122) (lf 1044953874094915720) (lf 3244369) (lf 1117018059967381604)) (node (lf 125905692565667) (lf 990909030104334484) (lf 963886877550231636) (lf 6493992592248802672672)) (node (lf 26941055115281) (lf 122610245099679) (lf 9150404810258172526636) (lf 26941055115281)))) (node (node (node (lf 9463472261) (lf 12685090981) (lf 7181475939) (lf 9150422830154240180278)) (node (lf 10537312389) (lf 869299194305118384) (lf 2023607) (lf 1008911876493148224)) (node (lf 8117414155484147122316) (lf 121510062301325) (lf 3457383) (lf 6494001586253917896712)) (node (lf 57727649128487) (lf 66526963769431) (lf 8265006121918684200988) (lf 8560118002699601379364))) (node (node (lf 221195) (lf 9076653869361651925142) (lf 13208400238713586335782) (lf 8265123229802647207990)) (node (lf 14564139159) (lf 46734412128323) (lf 991329) (lf 9150548947436481200212)) (node (lf 123705863954589) (lf 15101206673) (lf 3408249) (lf 6272586616372495335436)) (node (lf 1400875) (lf 1558295504352788506) (lf 1008908577555300392) (lf 7231952432688632627242))) (node (node (lf 1302663) (lf 1414164371814629402) (lf 15906676941) (lf 8265105217603160948794)) (node (lf 1269787) (lf 125907840311429) (lf 3359031) (lf 1117010363385954390)) (node (lf 12013838499) (lf 8043744303020015894674) (lf 1116992772206690358) (lf 7969687075554907602964)) (node (lf 95119232770189) (lf 14832804045) (lf 1008923970718318632) (lf 95119232770189))) (node (node (lf 14161191059) (lf 12684992669) (lf 2023651) (lf 8265096213702441074752)) (node (lf 18143888236565) (lf 58829174317131) (lf 3473749) (lf 5903588682303826657288)) (node (lf 125905692565637) (lf 48934106488855) (lf 1117010364392734806) (lf 8560036935707285307424)) (node (lf 105564995944592) (lf 6510338137) (lf 8265006130714777223212) (lf 105564995944592))))) (node (node (node (node (lf 1204357) (lf 1499315) (lf 6510288929) (lf 8265096202707324796972)) (node (lf 7748434236364146507923) (lf 12953575607) (lf 1728691) (lf 8043744292016778559552)) (node (lf 1279039888305635340) (lf 119860459299010) (lf 3473755) (lf 6051252706886319079432)) (node (lf 100066766635142) (lf 122609976631447) (lf 123154362876000) (lf 7010510435711887654948))) (node (node (lf 13221666949) (lf 103366442500244) (lf 1603338648727339076) (lf 8412580088802280210486)) (node (lf 14429642899) (lf 13356277955) (lf 13872496543862660726840) (lf 9150611986836148224064)) (node (lf 14966595743) (lf 8707854109071898132620) (lf 3506539) (lf 8560036922513145774088)) (node (lf 26940786647049) (lf 15101272279) (lf 9150548916650155622428) (lf 6789194543922755797030))) (node (node (lf 112711552868493) (lf 35737953558569) (lf 66527500754985) (lf 9150611981338590085174)) (node (lf 14563844233) (lf 14295802051) (lf 3383707) (lf 9150593983432754987092)) (node (lf 15100813469) (lf 6107603027) (lf 3416479) (lf 7969714092754625363980)) (node (lf 12483657899) (lf 999920078253867162) (lf 981890277923356712) (lf 12483657899))) (node (node (lf 10805715085) (lf 855787295844155546) (lf 1908945) (lf 1116994970223165498)) (node (lf 120407060603027) (lf 15638143175) (lf 3440955) (lf 1117012562409242714)) (node (lf 12013887651) (lf 1531270608053633044) (lf 1008911876090232843) (lf 6789149499130388987926)) (node (lf 130303739076749) (lf 53332690034775) (lf 123152148201512) (lf 130303739076749)))) (node (node (node (lf 1335431) (lf 12550856883) (lf 1013431976714764496) (lf 9150566939844758159404)) (node (lf 10537312403) (lf 12819292319) (lf 8121147479) (lf 963875880487796800)) (node (lf 121506572230805) (lf 14631395522) (lf 3391845) (lf 6125057697579801018376)) (node (lf 100066766635142) (lf 9076798002144061571222) (lf 136348502524010) (lf 8191102056431446442020))) (node (node (lf 1122439) (lf 34638307581975) (lf 125909316706469) (lf 9150503894947532996662)) (node (lf 10805764245) (lf 13624729795) (lf 1941693) (lf 9150548943038434689100)) (node (lf 12819095703) (lf 1513262256791076880) (lf 3391859) (lf 8560117987306438590472)) (node (lf 57727112224777) (lf 15101272277) (lf 1116978477548748828) (lf 7305739406784581795878))) (node (node (lf 918820095555379332) (lf 12953526455) (lf 2040041) (lf 8265006138411358617658)) (node (lf 14564139145) (lf 125908377182403) (lf 3375389) (lf 1117009263874359380)) (node (lf 12953329809) (lf 14295916739) (lf 105562176487464) (lf 6789149493632830849036)) (node (lf 24741897609229) (lf 15101305051) (lf 105560230330408) (lf 24741897609229))) (node (node (lf 11879587985) (lf 12685107373) (lf 15906709681) (lf 8043699256020504772672)) (node (lf 120409073901723) (lf 14564335753) (lf 3440973) (lf 1117015860944093280)) (node (lf 24741763391523) (lf 990910679573217476) (lf 1116998269764829248) (lf 7969714100451206758426)) (node (lf 8707709976289488437388) (lf 123710025162911) (lf 136347495743528) (lf 8707709976289488437388)))) (node (node (node (lf 1597603) (lf 12685090995) (lf 1013430876934635680) (lf 1116987273641771052)) (node (lf 1220741) (lf 106115557171377) (lf 7986667575) (lf 981890278997311552)) (node (lf 8117288054694580748428) (lf 1495239061920104516) (lf 3539301) (lf 7969732104954111623176)) (node (lf 57727112241189) (lf 1777753) (lf 9150404801462079504412) (lf 7674638258362913259556))) (node (node (lf 1122313) (lf 93696104730989123407757334) (lf 1062975421309026468) (lf 8265105215404137693238)) (node (lf 12416458903) (lf 15235375299) (lf 16577716415) (lf 1117004865827815500)) (node (lf 53330676293661) (lf 123709085556881) (lf 3539315) (lf 6789068428839538032652)) (node (lf 57728185999369) (lf 2040025) (lf 1008906378532012072) (lf 8560226090190170095654))) (node (node (lf 81605370723245044590002182) (lf 2039993) (lf 1941733) (lf 7896161328929044070458)) (node (lf 972878684649324680) (lf 14295801989) (lf 3375405) (lf 9150593984532266614870)) (node (lf 8265006124671624773776) (lf 14430134419) (lf 1116987274648551468) (lf 8560199054298754662412)) (node (lf 1351106279510409228) (lf 15101305045) (lf 963886874261880872) (lf 1351106279510409228))) (node (node (lf 1812127763) (lf 12953559197) (lf 974899) (lf 9150503900445091135552)) (node (lf 981886983952629915) (lf 1044953874766020744) (lf 3375445) (lf 136347495776358)) (node (lf 15369281699) (lf 990910679573102740) (lf 1008922873824018516) (lf 8560027928508030550048)) (node (lf 12953460909) (lf 14967070879) (lf 9150422824656682041388) (lf 12953460909)))) (node (node (node (lf 10000375941) (lf 12685090965) (lf 7181492323) (lf 7527136373262611120182)) (node (lf 14295474325) (lf 869299194305118368) (lf 16577650871) (lf 1008911876761583680)) (node (lf 8117414157133615890572) (lf 121509793800333) (lf 3359083) (lf 6789149491433807593480)) (node (lf 31338833174537) (lf 66526963769429) (lf 8412580074508629049372) (lf 8560226089090658467876))) (node (node (lf 1155085) (lf 9076626847213796245654) (lf 108203214755541699262988326) (lf 9150566945342316298294)) (node (lf 10805747849) (lf 55531042086981) (lf 991297) (lf 9150566961834990714964)) (node (lf 12953329823) (lf 1712273) (lf 3449251) (lf 6789095450437302304780)) (node (lf 58827831877675) (lf 122610379350171) (lf 1116994970222805032) (lf 7453367412465659838520))) (node (node (lf 10604380294) (lf 1414162721943142426) (lf 15906676909) (lf 9150548933142830039098)) (node (lf 50031738724379) (lf 125908377182341) (lf 3408183) (lf 1117010363385987158)) (node (lf 15235063971) (lf 1744981) (lf 1116994971229945914) (lf 6125039689778361270292)) (node (lf 130303739125925) (lf 14832803997) (lf 1117010363385823272) (lf 130303739125925))) (node (node (lf 10403111059) (lf 1564735) (lf 2023635) (lf 8412670166292385923136)) (node (lf 18143888236557) (lf 58829040083011) (lf 3490133) (lf 6124949611188743929864)) (node (lf 15369281669) (lf 52232641372183) (lf 1008926172358901850) (lf 7305703374689027883040)) (node (lf 1466419) (lf 53332689952801) (lf 8412580083304722071596) (lf 1466419))))) (node (node (node (node (lf 1335429) (lf 1532083) (lf 123710025179297) (lf 9150539918246993887276)) (node (lf 1220629) (lf 12953575583) (lf 135255098540210) (lf 8265105220901695832128)) (node (lf 1279039888305586188) (lf 13691871426) (lf 3490139) (lf 6125039683181291503624)) (node (lf 11208507526) (lf 135804653068487) (lf 1117015861950873696) (lf 7453232293481722200100))) (node (node (lf 13221798021) (lf 101167016476820) (lf 1603338648727339044) (lf 864791191127326774)) (node (lf 12282224791) (lf 13624713411) (lf 136905708339416) (lf 1116998268758048832)) (node (lf 10671579287) (lf 8707854107422429315212) (lf 3539307) (lf 6789194527430081380360)) (node (lf 57727649128485) (lf 15101272279) (lf 9150566931048665137180) (lf 7453277330577507614758))) (node (node (lf 112710479093893) (lf 66524816023607) (lf 66527500738601) (lf 1116992771199909942)) (node (lf 14564139157) (lf 15369543875) (lf 3211529) (lf 1026937270118940756)) (node (lf 106113677893777) (lf 6107619411) (lf 3383707) (lf 7453223273088327909388)) (node (lf 102266125508770) (lf 999920078253801626) (lf 1008911876090232872) (lf 102266125508770))) (node (node (lf 11879456909) (lf 846779546229620890) (lf 1908913) (lf 1116994970223198266)) (node (lf 120409073885339) (lf 14564335813) (lf 3506491) (lf 1026943867188707424)) (node (lf 15235113123) (lf 1531272257522401300) (lf 1026926277217255488) (lf 6789167513528898502678)) (node (lf 8707709976289488486564) (lf 123710025195735) (lf 123152416636968) (lf 8707709976289488486564)))) (node (node (node (lf 1597575) (lf 12282388627) (lf 1013431976714764448) (lf 1008900881645305900)) (node (lf 14295408787) (lf 864796144299327646) (lf 8121147447) (lf 9150548936441364922432)) (node (lf 88521223348365) (lf 1679437) (lf 3424613) (lf 6493992579054663139336)) (node (lf 26940786663461) (lf 9076770979996205891734) (lf 1116978477548240924) (lf 8560036937906308562980))) (node (node (lf 1237127) (lf 93694038668630720082395158) (lf 128108474179749) (lf 7896161326730020814902)) (node (lf 10134659209) (lf 14161600707) (lf 1810621) (lf 9150566957436944203852)) (node (lf 14966579351) (lf 15101206733) (lf 3424627) (lf 8560226073697495678984)) (node (lf 31339370061833) (lf 1777877) (lf 1116978477548781596) (lf 8191183122324250886182))) (node (node (lf 918828891648401540) (lf 1515703) (lf 199018786078794) (lf 8412580091001303466042)) (node (lf 828750302433935496) (lf 14295867589) (lf 3391773) (lf 9150566962934502342742)) (node (lf 15100813457) (lf 14295916691) (lf 123154362794024) (lf 7453232280287582666764)) (node (lf 1351106279510458404) (lf 14832853205) (lf 1116998268757737512) (lf 1351106279510458404))) (node (node (lf 14027071633) (lf 12685107357) (lf 15906513073) (lf 8265060184905422045248)) (node (lf 120409073868947) (lf 972891882010476680) (lf 3457357) (lf 1117015860944126048)) (node (lf 55528357437477) (lf 990910679573217428) (lf 1008918475777507404) (lf 6272640667264605274138)) (node (lf 1450033) (lf 15101321375) (lf 136347495776296) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 12416606373) (lf 1859683) (lf 1116987273641803820)) (node (lf 14295408773) (lf 106115557171361) (lf 2040055) (lf 9150566950839874437184)) (node (lf 8117414157133615939732) (lf 1495237412451287052) (lf 3359079) (lf 8191093033839028895752)) (node (lf 31339370061863) (lf 53332287348821) (lf 9150422815860589019164) (lf 7969786163542802956324))) (node (node (lf 1188959098322862084) (lf 7010591510958326464662) (lf 1062977070777794724) (lf 963870382661222454)) (node (lf 14563942551) (lf 8338874188302428700867) (lf 1827007) (lf 1117004865827848268)) (node (lf 10805829789) (lf 14027432081) (lf 3252619) (lf 7969660049559096819724)) (node (lf 89464347826474012186542088) (lf 1558297154224275530) (lf 1026920777309929512) (lf 8560262118987189125158))) (node (node (lf 1187975) (lf 16711688377) (lf 1941709) (lf 8265096210403906191418)) (node (lf 972878685320429704) (lf 15369543813) (lf 3457325) (lf 1026938369630568534)) (node (lf 11208532131) (lf 14698569923) (lf 864791193073483830) (lf 6125012668180596998164)) (node (lf 97318390292645) (lf 15101305037) (lf 1008922871206674472) (lf 97318390292645))) (node (node (lf 10134659219) (lf 1548461) (lf 811091) (lf 7896161332227578953792)) (node (lf 981886983818403986) (lf 1044953874766004360) (lf 3391829) (lf 5460866824533992112136)) (node (lf 11611185285) (lf 1761367) (lf 1117009264881107028) (lf 6494001599448057430048)) (node (lf 11879686289) (lf 14967038111) (lf 7527136367765052981292) (lf 11879686289)))) (node (node (node (lf 11074117765) (lf 12416491669) (lf 15369789635) (lf 7822284278442500816950)) (node (lf 14295408773) (lf 869299194305052832) (lf 2039929) (lf 9150593972437638709312)) (node (lf 2080595991) (lf 8707854109071898132676) (lf 3391851) (lf 7674593206973476683784)) (node (lf 57728185999399) (lf 123709622509781) (lf 9150449837458353291292) (lf 8560289139485441769508))) (node (node (lf 42334217805837) (lf 9076653869361651826838) (lf 1908841) (lf 8412724203990356328502)) (node (lf 12416458901) (lf 46734412128261) (lf 794689) (lf 8412724220483030745172)) (node (lf 15100813471) (lf 15101206673) (lf 3473785) (lf 7969687071156861091852)) (node (lf 102815948431523) (lf 121510733373595) (lf 918839882200645672) (lf 102815948431523))) (node (node (lf 2214731785) (lf 105015911276699) (lf 15906480301) (lf 9150566947541339553850)) (node (lf 102815008792731) (lf 8412670172895966150788) (lf 3522871) (lf 9150593986731289870426)) (node (lf 11476983971) (lf 48933972369477) (lf 981890280943468608) (lf 6789122476433113088020)) (node (lf 97318390243469) (lf 14832738461) (lf 1008926169741606952) (lf 97318390243469))) (node (node (lf 14161207443) (lf 35738356244535) (lf 2023603) (lf 954868680964603968)) (node (lf 15944730714125) (lf 58829979623499) (lf 3359067) (lf 5682263782215928414216)) (node (lf 1026915284114751620) (lf 122610110881991) (lf 1117012563415990362) (lf 8191147090228696973344)) (node (lf 3959873587) (lf 6510338081) (lf 9150449846254446313516) (lf 3959873587))))))
set_option maxRecDepth 524288 in
private def p15584 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2122394c18f03261ca247bc493102523d6019802f06920e3a2acc5590b06060c2a7472b831e1caa446c27b11191f3e13c87ce91e71e240d0871291e307d40bf48ef806200b438e87a5034a1e0a3c9c19903261e4a397c031005e081411e41af83261cba0d1c031034606bc0d48780834700c4016871b03461c32476c003001a09dc0bf48eb806200bc142823691d31204242816891cf09bc3e748e586a6238e15a848691870e9420682350f8d22ee15a8306873f0e7c45d88a9015a230a41dc5230a091f5e41d87d68fef07fc06e87f691c309a425848df8836109246ec3d908212246127889091b7126c14284b891b313c428948d7883621de43b844e811f082c047822891ab106c16bc50b0a3a113a163c2c705ae005a414c0051051234e0b781f103a923461d6886c919f008402948cd8492060c3d848cb8a16124c464c1830a2e10ea463c2d305e5231613882228953125c1da84a891870d241f584990719230615e85318a6222fe27e8360917b13f4298475f88aa12c23acc2ff0f7d1cd63af875901fa1cd245dc3d5073e217245cc41b084d22de17f83b6916b106c0de82ff08a522ce1a387c891630f8c1dc48af8a221092456c16f11112076257881c9157138c26e48a987d6103a3a2c0ff0e89229e0af8186914b0084027416582ca059c24348a3890e059c13348a180da0a640fd489f87a221ea44ec06703b2013a430c06d10c107060ac81c09137226c395819d0f55226e0d88197035e1c9211ac02f046922661a88854898f12f42bb4475883610a211ac033071508be11784750469000600084c6912f048c02e4895804e005a449c12700fa02aa448c20504f20892447c067009d22361ef80490239222e00d804e91131064213488786860e5c1b148858a2e142a441c0910449220604c887f84a6089243ec3d5096121ee1a883c490f301e40784877884a21d6275852090e71154239487180d2013a437c483086921b61e7834b06dd11de27b850d084a11dc1b0486b86960dca434c1790451219e22484308457094c115486586920dc2431c06d081a2186092805c90bf0ce420a485d86920dba42dc205044d2166138822490af0f4c42ac0e70789214e210841f002d21461a583c28293017409d833f082104ee0a4813b00b9213e1d6840c909b07d414f484b89de1412424c2710961211e25a8262908b04d408248438836114a420c345077520fe25684af063d20f61e883c8904b209421d483b86120c3415387d4881301bc204483980de017241bc3d9023920d600d804c9067049c03e80f0864f117c19348318766104a1c0c0ab07020362417c07902420424078408381e203d404183c2905b108c24342b187ba12c2157c2b1055e121a2a3c3d7063d0bb627f8503076d034e17680d2852701b414981fa8a8b0814111454389320fac25c446f88de12c2204c40902a9137e1d0834909bd14f622b84b08a6b01dc055453388d612c2294c7db02fd143e2748478854b0a94171450987b612c226bc33908e50e46198847283c7007c03281e302230444025431980d20c6402742ab87ae055211fc2ab0552121a0f2c1e509ad08de11b847f047d00de04a8390805300a401b44ff8a7a13fa275c53d0a1d133e2a284ce89d313ac27444d989d6136227ec50909f913c628484f089a3142426845238a52148a28dc5290a3513be29484ee8a2314a428844c18a8e130228ec5470a39145e2a385168003150c00044798a6a11e2298c53308f114ae2988478898314ac23c40018982000208bc3dd022d06260188188830f00c40c3418b8062062a055c02f01550636018818c89af078c25841158a52135a089c115095e044a171c03305c520ae257829a9053004c16f482787661052412c4cb0a31208e038805c83ef07dc02e452d80620172279c33700b9029e053823a8993132427944cb8a8a14b423c40558002015426584c090430b1c3e8481f868e0f941dc44e38a8a138a40cc06703be206240ec0b1103702b414e45018a8a140227bc54509ed205e151881180ca204229bc063102d132629b84c889c3151c270481388f2204c2854819803e012a40bc01b0095204608788108997150c265481580b207ea409c5470a55147e2a2851e9023007402541858062055c0c2480f8062055c0c344df859e0f6c1b644c38986137a0b0c16102c6121a406c0a90479040e06e81029017081411248098fb6005a403c01f02fd201613780911009136e2a384da900b081c12a8224822f0504049811690070d241d1852f87ba024c1b74507868a0d8a27fc52f08f113e629e84f8898b131427f83b689cf141c28484e6900313d43ffc54709fd1ff603681fa8ff7113425347f980ba0cfc0a784148fef0ee43fac4790a0614f429747f384c6099410881c28fe30a7c3f7c1f900b91fb60088013084504661ef8043029204623f5c16703851fa61a1836082b7056c0ac82668fcf099c3f2c15903851f8e14182628fc30ab418647df84da099a3eec26b040e088a3edc15b02ba121a3ecc07b06b51f5e1eb83248fab0f5c19447d380ae016c0aa4391811205c400b438b872211f41c5440b881612c23e8c17d02ea005a3e7c3df09611f3629d850d8a8a14323e5c3d709611f2617f83ba8f8f0cec02e47c5810603ca3e1c34d069e005a3e0c1ff04fe09620c6c15f03191efe1f28347076d) (q (ReplayFast.packedGroup 6 0x2104281850509d607323f9c207136e1bbc13387e7037608a422980870a4213e44da43fb821a220c13783fb028f1fcc14180df135e00340a343fb89760fea106c20d1325212e4e0850a880312fc2ff43fb840e10244ba826f128612fc4cb89d9068a19d440082ff057a0fec200884b076d220e25d8882925325244ea488392ea09bc2bb89290fe31fcc14187f08fd7081c3f98283134e036c48e83e3135206ec1a089d510760ee22f2c2431105047e22084470bc90436086897504de081c4e289db12862764402892d023e12f430880910bd208a40b787e70e8a036c28587ff0fd5047e34e8687023e1fd24efc53b13af143427b88b913ae0d8a4eec03d11a5276e4e2820712ea09bc49484bb097e276434b868f0d5219d408f880093b3115c47341478fde051c02e484b90960c523dfc495068e1efa262c4c50a1522fe15e8343117e1d124e7c2ff139d26c6137801113611fd634888010cdd011e02389108f7f1fd43df49d7810e05ac11449d588361142451c8a31321134e26c85148373134c0dc49d38926060c21d49d1859e2692471c8e30619273e42089cd9076113a4e5c01506b524f61b2893d11bd200617f82bd121a200427d80db0a4625e4133496f9322099c008896e93931ffc28549c7855e0b8a4b7c01506b60592225c2bd13050436103882081c7081c410844b021a158c071480592aa12f4337410d84de081c4b78805138e0a0c4d7891d02b208a4086875e938f1be407149c584de081c07389c38fce26e60488228935f0a0c0e1891c92df115422489b886a70d4c4a540e38892038a410c2531105038e1378207137e26bc22a896f10ce10cc071882093831ffc1c249bf813605f411449bd83761142433c45510cd25be2248455137225bc1088213058d26ee22a84368fe3050c06f87f092a70d141dc47eb8d6226dc36f87c90ddd0e161a287c8841b126c10689530fd60fe41c28486937326e43f38432935f108420f89ae88130fc420442cb859610d24dcc483084226424dbc6df068a1b124dac3650d89229619b8324822f0f740498117114a046a4d9c349129526be13789af002e26c60718990935f08441098016935b050408e806301a126ae247848d0c411fce14187f293270834144849b132609024d4c2610fd6121a4d3c283097126961ee8093075e0dd20a3c147053d268e06d87c892df10c44b78436934308341448260933f024c1ba499d8b9e266e25f85e89333107437849978dbe12fc34b4995803a019c025499382be09824c8c1c304cd263e29b83288f9b1f34252498d897e16a24c5c3af06dd26261e7834b004e008c1b949878d7e181445685d6930b12fc362498391be22fe45f851293030d144bfc3430d9d25f637484bf0d4925ee25d84bd0d31073627785230e8a073418b493b857a11da491c3d7127521562558855124525e60dd884292ef0d0c260495992b2144a4bac49712c925ce076828b078a25c623e84b892df120c3f3496d84de12c24b5c333082107360e6884291b30c5c46c842892d30ec43fd4967803e014a4b2c3b50ff5258e03581fa91c70acc471496187320e74368495f807e074a4aec4490865256e25d84bd0b35256627e83669287250c495c4bb1255255e2d484bf0b3d255633a84bf0d61254e144849b0971254637483970db1253e15e87e8929b0ab41834901920212e2369c3990da52136139884c9297126424349498a4213ac46f494789ce09724a2c9291259250e3548941897e1bba49fc353002d04de09b805c927b13f42894127857210c203ec12700fa03ca49dc32f081924e6472830c926f04d42d74801868a210440083608a6b14d406b4935883a143a499c4ff0a42114a16dc2db02f610d2498c33108920b44178492f82420172496c6c5097a19ea495c4bd0d3924a625f84bb0d0524960908154870304bc1c048cd888a233214cc06d053123be0d188ee8f2706743c9439188ae0e4244cc3d31249220e13c8882910309c4440440987a62262092c12508111f8e13487e2923b081c48e489181222242493c309060e0d2c153837290ab0c241838015056621540e3492581ce0f1a491c4ad0956039c1e2848504cd112e1da844a920311fc130444b88962402490c20d0471247e1d4838a923b09ac13048ad888622b20dbc44302de06dc44484d38a1a134a0f0c06703c10446032811085330a640aa491b840e09ac13145358a6a0362034c06900a121ee24c835107e20e223b6c3f110f51d1615e84748e7f1cfc3a2876c92330f541b7491780e201b4209491584ce075c3f349138d960af435a483580c620d2481c15902fd057e0af81c28af30f6413d8902823f047c33d83990d3d047e1cb839b0d0501d60b0818680ab0084025403b807601d408f80548ae715e42ba839b0ae515e61ce83990af124461ef811c921f0f6c1b9410b82160132486c34506c1242e1ad84868e7f040407d873e921300bc06a42ab80b6015c1ef82aa91eb0f44192456391ea158a0f0c1e103f5241e0de87c0920b00cc017848108f60e4a481c4590961240624b84a691ff116c3e748f5897a161a395c48108f60e3a381c72b0e491c062a581350ad91bfe25d85508df7126447a46f9897612fc2b646f78df21c0437b80fd0dfd1be637c86fb01fe1c0a37cc10101f61be2000c001005123f622a843091f7106421248f987a2) (ReplayFast.packedGroup 6 0x145c0f28562809f127c02785190ac6160c24585e50b0a10740f2c43b04a21562027c58300ae000c28f88dd009e11640fa8273072215bc2c2841d08a2113c0dd82ff03ce07a42be81e507a60132027c8dd0a1a17942c18057006600c4016800f0006154c456858108aa24c42b7804f04a215643a8803f0a9209d425883d30afa0c143d982ff0b09237624f856284a3094447548d385720bba2b9c3770ae615dc1cb85868df309dc102824f04490c9e02483268ac71be42b1482784f226fa16dc45f05b503961e980e482e711740b9432384d6209a190c32309560c8241dc83b01c5222e1e6888a9153150c1d388a9050e12bc02e80710545230e13b84b09167054c44c48b1875a246244ec899113712e414e886105352266143805c853f054c14f488b87d21042313c4bd0c4d220e051823c80c7018c027485d883e0b342184173884205cc21948558842157a421c1570cd9073e0de81ce907709bc231434d859a0d341b941318262098a2afc45512b90396072855e904f081c1124823825203e2360c5d703061b02406c3ad06e9201e1998870900b061c3364801825e02123fac30707911fae0e6897f0d791e9607083c48f27019c23943df87be1c443c9878287030e0406747278866120c20f842104521a1604680168633082410580168043008418c43df8d0a0f7a34ac08f0452082400b4685834a063c38e466d893a2032253c65f0f8218f21efc7a50f261c9a0d8c89b036a06c40cf871a82830ed42534137828204da193c3df064d185e1e983c28bcb153c22285828b8b15b42a684450ad1157e1ac83c488c70f64258439f8966121a1b6c003001e00b401982df05dd0cd61ab83068293000c007802d00660b7c17941479126034208bc1bb05f2114a021c04301c60f6413784b1028e045c19a848504220dbc0e184630292099219ac0e307b209bc258811704de098407183d90386118c0068334822f038c4ec83d904de0e7c242825f022e0db21cfc0e307b20e7c1b7855f0212217a2afc28b01c60f6413789911146003425a87c708190e7e2af80e307b20e7c144828b136202ac13789d906d2051406889ad111604722afc0e307b2267a0a4c1090829051e07183ad008504ee20d844e8087051c021410d8a761292021c207008612f407189d91122043409d81490d2a19cc31382bd091e243427e85410bca129422385cc8293038c13789d91122037c0868149068a200430e848f0c2e276422385be829327642af866d057a17144c184d307d605222e2c4470b8904ee4ec86790d0219a430f848f0bca04ec29d84a5088e170209dc2ff04de140428f8843037604ec133867701b622ca30bc5e513be1292269c34506861a12021c20700850d861d9885e83ab0f641d381451151052e1f488568087010c071813b87d6037c1ec88c28233134c0ea41158a3210e2021c0df01c609bc1ec811502960a0c14e829f04c2070c003800d008622743f5811c8087052c1ec8119082a017402180c71221045608a849713b21fd40e6813b100a185c35b86f5057a0d8427d8511115a17ba402c49701c609bc40086750c021ad40a28091106e174c01e88ad09a6234a09dc497039a181c36686ab0d9604ec06d87c90a0613ac45685d88feb125c40240df84de0a2c06f82628fe3051446e413b84de270a08ac9d90fea20140e6810d01c609bc08a896f01b6037c09d826f10020af42c6836102921fc427a413b87b215c43e3813b104d045640281cd021a038c13786070aee1b3434186ab12de036c3e48505022a04ec048883713ba1762402c10d0dca1af430686cf0d5e106c1a182bd06c213ec288842902de17823fac96901c51fc63ff88b08fd70a0c14f829d1046031c20a4335827610520a4c3d902910b5e1978826839b0d141a386ba82330cd402e410d81c609bc1ec80e707d226444b9889912da003442a811900b9038e08680e3039a16044ba86e905ae25ea3e6c83b0f911ae60ac8806839b12ec0e644a187361ae20e6c10d03990b5e13787f0821b081c086420d8fde0a8a086c97504de04341068943013a1fd4114420d821a1fac10684a1072a106c1ee84bd05ae09bc04e822910da0dbc0b58341084e142c3ff826f0fce036c4ba87f50d2227643e48804841b106c08687eb05ae09bc04e82290fce037c073822902d6089412184bd0fea083431185c7091e111c3e6842685930b241b947eb85ae25d4137810d013a08a43f380e70dbe036c0b586ef10061b541a387eb0a161ffc3e489d90d611fae3f584748c070e6c1ce8602841b08344d042d7821a12ec16b48418742217216bc26f013a089412982d68feb26bc141815904c10b5e4ba894312ea09bc04e82290fce039c0b5841b097e265c4ec867505fe173c3fa82d7084d1fd622186a68fd70ae44d2474592ee142a2bac45706510fee15e89590e89043608683fb040e2084071897a87f704340e6c2071042038c4ba897c821b04340a3c26f028d04362ba81cd021a10241fd820712ea09bc4a184bd0836276434888050fea0d1415e84a1127a1094043850b04521ffc4d187e68aeb0fec13785750fe20fec4ba892c839b043420483fb093225d413786ef0d8a1b7c0e687eb12ea1bbc20d891b01b627644e788048fe7124c37641cd85060fec4ba86ef08361b1408684090dbe184413789d9100a0bfc15e87f301b6))) (q (q (ReplayFast.packedGroup 6 0x12b41534771897e198221bc59b073a1662091c1230e0d08d61f58234870f09fc12d417b8862214c0bd843684b703741a2838704b51db601982f4893b0fac11a840f0e6e1dc2211c27f04b50ad625783f10eda126425c880d093a0d4425783f10eda12e4404828d07860ad445d80f1002220f4211480d82521c1a404c35107e21db424c84b9129604a4040412b82560f223d2c08b012e005a037c06f112d0c0e181881a8eef122c3d241e5848a07923a1c3af0eed0cee19d89088d73117c3a1454783b61ae204fc277013d0b261ed82c8821f115c2a3401d821e0072393c3d5101900ee13c8726805700ac01d42d787ae0b5a085c06502151ee601188088f6b0f5c20a42a1883211041cc82a08f3f0264420479d87e20f3c43d894d10a11e3e22c82b08f1b038c22f88e68e07124c38141f983f20f0622a844907810a8615087e8808300e40208072854b0bdc15282f48b030d2c2c04777812e0b541b8477583fa132a3b9c41913a51dc644b85428ed70f5c4b542a1915e13ea0a9c3ef0fde12dc02e8153054114a61a589890a510fce1f9878e8e730b44433451b90c211ca21dc51b087509be13780e7132101d603a823c8e631154219471189861c42391c2ff0f9a113a38cc2690ed51c5e0ff84ca835b0e5c4a7419f833e06b2388c419092211e2386c8990eb60172385c2d10e7104ae07880f702560f0a194c32907a20c34190470984a62312383c28f0971046e011801f02351c1615e893c80f701ec49f453390a605e445b404d80f203ca00ec065003a0132255c03f037a0ff60c1874a86d706ec0f4431b895612bc1b5886f045106be1ac83570fa1067e388819f0e1906b6388870d033a064438c4193863614ca0c7c1ad031e1c240c98776831f06940c78706835b1dcc38281990ee1069e008800502fd046608c84268343115c3e5419b82fa1d8a0cac1af032a069c0cd83fd11e5066e3c681a10e2d06560cd81ad032a1c8c1fe871e835f06bc3ba879f07fa1e720d7c1af0e16064c3bd83fd0f711c2e38583fd0e6106be0d787b4923711640fa8472922709dc18c8228921f0af421242d985b2243a115c27104552446102824f012a089a336c205049e19b2434c27710d10a9e1948325054e0c32484c14f10611f56256829a865f0cbc3ea436b859a0b741b58694811b09dc105808d10d11d0e1e888c2859f0b3c3a148dd85a60dc42408866916f117421a409f82ee027c11447e18642117c3f083d106511d8e103876291530e6c1ce8676912b085c4024885805a242243bc15903ae070a438c4ab08e5218e09584b890bf04b40554805847e22523d8c97b12f91cd634c839d0cf9100620086108203040439a47a588322012136c26d10bd1e6e2fc85fb073a17fa3c7c3d30f491e0e33c86690e7a19da0b1c01502c6157c16f472d92261bc238ec2bd068624f2264c4bb0bc50cb601382de80c312f42e5402980c20cb426480288143028404240ed81da246a388c7110f361ec40c9872c8e231c740d081950e211c763c181ad0e391c36431878f036a1c32431c1a903561c9242fc7df0252098238dc13f08251c3e09f840e8367066c0d3c77103421c120cdc1ad032a1c1a040c08101e1018e03181a70366066c03181a703661c3a0d3c063034e06b40ca871a8337066c386485b87b205141b04781849e216a3a0c3d906c11cfe1a1839906c503f639f80fc87570eac42f43b785fe27341db41b3834206cc0d6878081ff03fc3a0483d866212bc25682d108920ca421b88190721206e0098357107a206c1e146238976188a42bc4bf0c8501ae035802d00b9211e15e88de908b1b5425f868e9027204c2124843897e1bb240fc6430f5712fc31447998672135c431885e87830cf423942b184f60ac2159c2b307820c323b5c28305351d8620d82ff10ed1d7600e80528eb712641fb84b8826304ac0984703830607fc118406380c61c0c38c406380c606640c9879880c71e3c0d287aa8037006c0314757803e21c2262c34508360af421282ff09891cf61a388b68203040439e80ff0ed51ce622d843686e70f741b945478666151a080c1010e7903ee08080fb0e710796249818303c91d0e1ed83748e6f1034037840e8e671d0c39940fd8e6e1d6c07e87608e871d5c07e875c8e7b1d0c07d873c80ff01fc055425b83fe096a40dc12b01e10ab615682e2900b110421e47b3895a11ca3d7c3cd07d20f123d6c15107d622a4209477f8152035a3bec319002e0224112476384d608a211dc24f093608ea126c24f040a210c1dc423b840a09c41268285103608ea2f2c099075e0dc2273c48111760f221b7c4af06dd0936126880a860b106c2888523060a109a266c1ff108a09fc26684e104b50ee61278804870f139c1dc4121824203c21c1c387070605921bec77f0efa0df43b14587897e013a2c2c47f08fa039c42b826f108d125e24b856c8b07037440f458187ba024c4c5457d875e21b22b7c2d310cd156625d804e8aa71264019802f06a20fc41c9454f806600c43d6837d0f5d09d6442843c828307f4260404f8a9e013c2c3844d0282013c24b8586809f127c027856283cb07fc13f8230809f013c13a827303ea11642c184490b02106424585e50b0a152428c81e48a93143428f8889060b27540b581bb03cd09d62c1804f0892160420c848b0bca127c2a988ad0a16) (ReplayFast.packedGroup 6 0x9c40a8829c805f115c284402d88ae2122006c1ff03020a04118400b856208a2001c00b048612a4001804f0aa1000e005824302aa000c38c84a911d600c401681b1087e112402785890b16156c2ae84190926060c0ff81a30a9a05ac2bb88890a1613041a1834504c9000e233800300ae05540fa800b0486013c254805b0aa200bc025854b0b16060c2aa8033006200b400689310ae200fc3a881b50df9016e0aa800b0486016c475804f0ab500be0aa802f005a050c2ac400d84860554018802d000600340d888f1033d002e02d800b009f12ec027815502a208da02dc4a904ae0552005c149075e002a007c2070fa9002e0aa8033005a003c2bb8235057209a414785891262115443385710902105c241847b0b1a0c1c14b857b06860aac005805b0aba23841de87e280b709a402781550b1615dc1478589046a0ae44338033005a24c42b8858d052e09442ad857b06861244241841703fe130427a8887010e09c443f400b82aa016c00583cb0c2e269c07842ab8af6013c2bf83e5076d0a5e20b8553120a15fc1f18345076d0a3e0a482ab02aa09a411a8577057a15c42a884570b16016c018802f06ee09442ad818311f2094c1fc854e84d30ecc0a442358292162c1d98395006600b413484fb0a2208d42b889310aa21624141c44311f508d61ca826909f614442bb82830b12115411a42838832243c2218550846b0e5413484fb0a4613bc0aa8031005e112411a832b05ce0c5447e82cf090611ec2ad8285048108d60aa800d123615542c681c3083a08d2134c57705ae2434132c57b0aa615fa11ac155089e114417f81bd0afe1574470828304d209941de89008293162c0aa8033005a08d41478149089224c417982f50ae20ae4195830f0a4a0a5c27d84ef062a0b3c128855a859f15dc0aa84930b1a107417f84510afe06ec2a9857b0ae60d0c29881fd03fe1f542ae4297806600b422482f3057224c4167857702aa00bc16b857b0932154c1c7834106ca021c06880d5052e050c1f084b0861f15dc27884fd062a0b5c2bd85530afe0bfc2c642d78ae61fa20a4c28f006600b42c482d705ea0cc40a442d78b161064019802d087e154423282ef057223ec285851705ae274c2ad42d784a20552167c45708aa0db42358148851f1df40aa4235851e08d42bd428f82aa094414742b1890a2462147c37702aa016c016815104a614d212ac3cf10d508de1d582d682ab0f9c1278237097a055414783b108920d742bb4155859e0a3c1f38003001a23b40bf82550aae15dc187805b00ae116443e82b102a90d76019802d075e231a187c02f005a0ebc04c80d085af0b5c2b342cf846e0a3c16783b1098d0b3e1d783b1061e02643b186fb10da237416785570a9615fc2bd85710b12162c2ae858d08321c8a187c23710b6161a147c28f046e0c3c14782370e82161a187c1450b0d0aae1da83a90af50a3e1d885690aae0ec4187856307ce08dc019802f005a15c4498855103060d7414780d1043a06842c3428f8aa2162411b805b00ae00c40aa82ab03421184476826b0aaa1574147816f04fe1e121aec35d046d0c3e1f3830f04aa15a62ab858a8acf0ecc19c836c861f158c11b830f06bb0ecc2c3430f87ce0954187835d046e00cc018802f005a0db419c804f0fa6034410f856702921cc439584bd0af61c042a8839703061de22b3c3390fa6013c018802d08e2159c0c786fe8acf12ec380436d806600b417a844906d9158e11b83b1097a156a1d8c3b10b0e08da1f3c237097a0f9c25485770a9b0ebc04c888487cf12a4019802f0aae15341d98885010e158c1a283430afe15ec1f3891e8ac700cc016833905de0bd42c582b9087e11241b2858909f6106445745598122033a2a7c54f0ec90dce04e827906e612141124557897a08da2a6c4a90ac508de11b856888c31164461423788c208dc2ab449787aa213a11bc497005e00c411b84b30e5d1186390849f0b8a15ac20e8721092e00c4001800d0a9a23340c189d30892119c23088ef0a32159c476854902fd125e47385590ada125c3fd45598ab215a401688e706721db42248567083215341d8856d091610fc01982ef0572093c21285571192142a473c8e70766013a473c4bb0e4315b424b8964889b0e643f441a5834a1c821d8c339005a11341d8876c917709ac0d043ab87aa0eaa440c14d054521461d7877d8132094c4428881090a094c13888bb0e861df416288509177082444048b3914e2482304c3dd06e918161d788dc8c07180c30483990c0922ae1d3871a90df13640e745b38a2e10f2123c5b3048e1a3c12485c2848f091c12285dc8b6716cc31c824b0c410dc63d2837090c30d1c33c48518f861792415c48706af0d641ab80168b6f20ac32285b704961892415c82b0bd60914352482b8492091c2e445db87320e742ed436986d21f62037c4b9081e01bc206479585c60bba3c8c0ef04bf0d6404240818252097c0404749895e20ac151814d112d072e3c8874903961e52420c44113051f56141826904c1044e089811d07a6208a0bdc7d511660a8a0b9c45d089205ec0b982c6823307c40b78118864b0af44ac890e863f27243e44055864a015418f4723868e03743914799895e12b41d987989037126c1f484b887ff0ebc167410381ba040c1ff8952901b03742114809884622ac0f242a7895e)) (q (ReplayFast.packedGroup 6 0x3a20abc15702c5020623f8080864f0fb445542a985520da2181c3d10605058e0038162861b0e9c1864117840a0ee2024c049022e0c9a1e5c53b0a72050620d83430282275a040c48501021eba1d8c23f004b009416f42c9890a0b2416cc20907620b6416743a5851601721cdc8610ced0dc61f4888b0247048c25c42d585aa0b141d8826511610a460dd87de83bf077c447406f874a01ba139c3a504e501de06b807710bd09ce1f585430522104a09cc13904e618c209cc39d073618ba03bc0d900ee035a07fc13901fe11641b8842087430fbc24b430f8742219214fc207053d054e04c82288273054c07f843f0272246c2bc84448273054c07f833d02720c3a1acc12d09710c3e19c844482730174187813884e70e6431a415381fe09cc02c833d02a509ce07f805d084209cc222833907de0f2a139c05d087e09cc187840b06b10f2e09f8830853f07dc0eb826c82e705cc13b829e86b310fc0b9875f07e6004c18380eb07c10a7e0bc8447011208a214bc177012a1d8a01bc207006e0c8a07fc43f0842115407f8339052e0a7c24583b305490a7e14f80fe825f1e0c34040eb86b20fd407583ca81ff04bc22240fb8e6603ec07f8768898f107417f829a87e71154198870b05a21ce41c888190ae50cfe1f983f10e0d0a5e19c843f07d60e942a1833f052e104a250c96109411236145875a8843132414f84bd0841122e21f896308e50a7e19c843f0756054441884b7053d04be129812e851b122c146412f84e204bc187833d04e21564143812e888f120c104820b08830aac43344218ac6110422385ca882b1f7410384c687b70d1420a4373813a09e41b9822507770b5416282ce86bb06bc075880107950bde04c857c80d312f4311401b80d2006a14dc1ff09e50a36246848f0c6d0a1625d86ea850302643b1424183fe0eea040c3e9010212e2074c3db1149028607480a0841b17f435181bd0c9d03e625d869881c303e407083e90e0d07e61aa8280829b0f3409541398272213209ec14d041904be14d829d027a0a3a08ec3d504f60eb41ae40a7897a12ec2fd40a3851a029a036c01f00460472030c49b00c20814036817502fa061c17b80130ad901b6030849b087e1cc422a8421030e26ec15580a30aae12dc239828d00ba01b44188061090610840c38445093607e414288db00ba04bc12040a38906028c1204445897a12ec2e384450d3515ce20f832886cf0d9c4a24127882e049a2b8c4110182103203cc0790fcd15562ed85548adb093c10782808ad70b4c4d2437185a60ebc1b845698caa0e6c32b443191521a1c1cc867a86e310fc42e8431090210841b842f7887e0c5419588fc84f7126c146827a8037233c00d82f68acf04dc0a94553879a12c20a9c43f0acd01860a9855302a6110422380608acf11640fb84728aa7159c22285528acf12f42e445638d4211142e44295802a00240bf40d381a6033a0a9c28509920ce421f88db02a60a7c14a87b28abb05441b0455b8dae1b9c44386c68993156c2ae84450991157625d86e68ab712ec08f43f386a20fca2acc43f051e01743d988808aaf0a3409bc33d00b9010609b805d03ee0102250c4a10d7d15562ea839b0bad0cfe48b833f10e21cda07bc07901ed01be1f5806e80af0f3402b404b879a012a107c20f1105154e25e86a08aa309dc10286f9049e00de01b82228a9f115c47c454d86661ed21c0c3810821152e22b87ce8a670264468425187ae0942292c1ff037a0eea28dc3e50fed143e1f283470fed14260ff87be89e706f4499446b81ba0d1c23543bb85fe0d1c06e8947077512a61ea83ad095113be3c780e2895312a41ae44c788461f9a254c3ef0e1d11ee02a81a088d71f3445a44518a1614744ea441581ba1f2207cc82301f209ee1f784b88043024c1ee8145075a047420a80210c11012613d8048853f0fbc147829f00b9108e079804d034e1d8a205c459109a102c48d400f840e003c129870910ee1c62028c06700a1103e20c83f9807e0462001c003125d0f9e001889c877b000c415435780060d5a037c00300dd0dc60018370876f000c3a443b580061ee21d8c0030f4905ce001817282f7000c0bd43ab80061e620a9c00302a50e36001889a86ef000c28d436d8006244a0d7c003035d0d96001853280f7000c03d431b80060c6a1aec0030ff10cd6001870c8657000c40243198006225218ac00310a50c3e0018898861b000c3d642d7800620e209bc003026d00ee001803a859f000c18c42c780061a52158c00309e50836001820c8557000c16342978006225a0fbc00303ed0a3e00187ee806f000c01b428180061f4202ec00300b909a600187c6802f000c00b426580061f0a12bc51913a5053e00183eb0a860e9c14587c700ba053c209425188be230a11bc443089508d61f487af066a0f1a118c4f503fe13020f5c94d079506d60b588b88107020c1e3410d927604320d8c50f0845060606e880882230604272825c80cb107445e405587ae0ccc22b84150fae0194088805500120c320cfc19f1171012622f804903d5068e456816f03e2067e4378514830307fc24784fe82ab0d0c4c1414985fe0af446b40a58022272a02fc90f03fe23da02dc213014a1e4202bc00307d201ba027c3a310d9012e1f4840e80330fc41c640018032017c00040338006026c342403184a6) (ReplayFast.packedGroup 6 0x4027812f036a03e4087802909be0da425d895b0bf619340ff81bd0d36107441e815f0ebd03e601481b5025e0004027820704d6116c3af848d07a20ac402e82d30fce1f14079894b002610b42158793065100a6000804f028206d40978001009e137c01480f9036e0ad408841b788ae06da088c49f083612ec4ad89450bf6193434881ff037a04420dbc3690976256c4bd85fb0c9a106c0ff81bd0962057e1e8869102230d1406e8110805306d40978001009e115c103826b09be03fc24c848d09620ac41e88939084610543f388a304ce0d040af82430ec6021c1b484bb12f617ec2e3869107ee24f4160869b03061e1c0db8789060200a20dac54b009d04be0278277025e054c04a808905a20d920a9c17908be08a40a984830595054e0bc822906da120c16d412f809e0944000804f09be123c07f849f097625144bd86b908361a441a285c70d36095c28f8717025e19320a7c4a50a76106c3ba89d6825f09dc246812e82830e9c1eb849c8267126419f412f88ae07dc02e8045137a07a2027c001009e0fac19c833b064e0172087c339064e12641f5814f0e0d013e25e80ff0002043c027812f072a123c24f8133086e1e6c25d867b0cde00fc0a087350892171c0c5869b0036060c3a841418836211c15e850b0a26145c278831705fe1a4443d82e108721a6a099c04f025e03fc000810f072a12ec2cd85fb0cde00fc3ce869106120bfc04c879f10ca0ae446783170eaa13b427588df12f610bc18d412f897a043c02780e30002200c07f849f0f3612ec33d866f0c9a06f413c812f0e6a112422385c7031626e434d818303821e8a097c2bd1251013e25e8001021e03fc02784bb0cde19ec0b987350b8e1a6c20d88cb108d013e1ca8099011e013c43282b901fe12ec3378699024f1d84348410f897a043a020c1370081043e24780ff0976171c12484a50d3614fc20e81830875000625e8000809305e402440978e7e1b42024c0490fd1010e1ea83ad012e0bac1ba40018086041400040498e7e0ae40438049116d041622a83b3067211240b984d70117205403582a48087010c082849f0b6d010e082824901160004021849f021e049c12384a301fe0d0c22589830572024c2df41278116041412485c0821f128c07f827708b2102c06a85c108961f2c2df410581160004021848f01fe043c344859d0cfa0e64252853b099e138c27b85010a3e1cfc04381270bfa0834135820711761d8c33887e7067200fc06d8105070a04cc4458692824f09dc20581a10d2619c417f83850d42036c06e841d0c9e114c1038290821f010c000808b021e123c07f8127027e146429d84a50732170c20d812e827f106c28684251172243c15c80930cd60e641f6412781fe16642fc81270a7612941ca85c102de22e4289851509a2136409f803f0cd2248c1f4847a827f17e42cc81d303760e8448e826b040e0a2c13380db08460414099804a824f17e428688b902de1702087c41b091e03fc08781270a3214ec25283990b8604be4e9868a824f102c06a8277083603fc28684cb117207f40b581270451043e20580d508b209dc20d848f01fe166433b86790f960ee408784dd0a3214ec25285c10cfe060c21e837906f604bc3fb822f0a0a192c13e852312f22472087c40b01aa106c24780ff0a1a1c5c45c864b02d6049c3b14093821e115c1d98339065e14dc0494127810e0ecc13b850109ee106c07f83390816035426581fd044602fc2a6883107c604bc382837281ab134c1cd4097875a246406c80d5069e04fc055408b89520002024c48310d100061678043091e03fc24f8097097615942b0868708aa1124045818b0d3610c44a285c7030623341f984a50f6e19bc29d80cb019a13dc024877b0e4a113410182010576000204bc48f01fe127c25d897b0d0e106c04b8431128a12941a1853b0a721c5c0a0826b0c99025e20d848f01fe026417b83ff0d2219bc1a382ff012e146429d84a5024e17ec14d864d04d6081c14087e707ee036c18f88b8824f19bc17f83470836123c13b869b0b8e060c3bb83790e7a0bb428181fd09d606d40a940978836123c2868717117219340b5828081270ab4177408b8c0a15bc04b808b0629023610881bf04ce09b4026404989ee0d0c3f481270995010e42d804280171c9c16a81710015010e1678043012610c425d867b0d0e0d0c07f848f094a14ec27b87e90e7e0ae40438867082e1c5c32680e302f20234434848304120aac45b4043812612ec07f848f0862129429d851f0a1a19ec3438699021a0d0c20d88df117219bc38b82b902d61934024804286e71cfc335409381fe024c1b983950a5e18242b583410572123c25d897b09de106c32681ff10250b3e12482ce88430d2c3fa437381fe123c210853b094a090c1b94421934a0ae42c0850d0a02237c4e8856b0ce21a6434487590d250b4e224870a811f05e4169808e859f12ec2e342cd859a0b3a106c59d0c9e08340ff825904ba09f406d80dd0d261ebc1f4897088170f3423043f78bf60fbe0b785c687db0fb40b785f9021a17da1f6c5c1021a16fa1e5c7ed12950ee633482ff0cf10e8632581bd0bf10da624f894485b30fdc02e403b88ba10cc24188270075027e13c83ca811f09dc0478365116e120c04f4213890a0b62037c49900dd058e19c83a08143084c05040e988ae)))) (q (q (ReplayFast.packedGroup 6 0xafc0e981d1001a08cc12e816d03e600aa001c21b07c60fb41298051072a112400d818b01d605d40be825506ba000c05a80d1106612fc09940eb8892115411488550abe26ec257848109ce0aac1e1889301d6021406dc0d1016b00e402e4085824a0dda028c21b07c60fcc1f68253010a01444b380db04a6086c1f183f307da02140288967028e000e10d80b5114203f41e0800281fb05f40ba825f04a9014642a818900a220d406dc0c901b603f2028c12f102a0a640288147828e03f2042c0bb038e05d40be81af04aa036c0424255862a11020e3c2290abe12bc27380db81b6101a008c3f307c6094c1e78255069a233c21080db060e255c1e7834b025600440e38189080e17fc31486a70ca219d425586a8880f12fc1fcc6430dda202433043f7800226721f9c3e304a626741f6c25300010fae1cb86ac87c70ce41dcc3cd07d2222c065840c8437094c10d83b9034a00041ff832f128a260412086970b3e18a4353868f0ca21a7c24983d58832146a120c00104810da637681a30dd1069600082bb034a12fc1b443b987720f2e1d9847a8773094c10d800105760e241d384a905a607341c38399075b110c18b4399883605bc0f8819f07f2194a10dc39b04350906120839913190e6e22483f287331dc425f86df0c86060437643878732199a120c5e10bd217741f2838684370e6c129800105760c241c483a703e218141f0875f043621540c4898d071e0e6425f81bd0dbe190c36a82410d61073e4c68001057607c41c78399039e06f426a87ff09c206a43e084a70c861d6431c43a78bc217bc2c785dd0b7216f429285d287330e6432443a18732199a1c3c5e10bb2163c2dc83870b790e6e129808a839b169c2d085a50b2e16b42ca85af039a0bfc248836c87331b940c086f4871f199430d865f0ca6199c0c182ff007e1e9c028874e811711541d983390892022c239438986fe16c21c2c44907550dfe2f986150bea16440c0860c86f71af431986cb0bb2060432c42ad926e1bba090c12105590d6627a86630ffe0d621b9c6f5088617ba1b7c591039e165a1b6c41d05350da630886d50cc21b7c37785a908d61ac2099c5e90c861bb409985a885171b1415e86b081db0a2c0764365930a1a0a051c49b01450b4e35286630de21b2432282d30de6260424981ff12690b7616e86a4865f1b8436c832f07ca1ba2148c29108690d662d586e10db2160c37443558b46169444385a886a71b3c44386de869f1aec35e85830d890cfe32c865d110e1982197c6a505ba01a2193c083078e11f409484b8863f0c8c1e683e904d215c218bc6650b5a1b6c37186470d6a149430a41ad8db61b2c35a81ad0dd90c0636c86c9110e1ba2176c6650b5a1b8c406864685bb198c13f864485b71ec416782cd0a26251427e87e9108906d60da86f285a70b4c32242d58d661bcc33185ab0c8a1b8430985250db10b4e3798663120e184a168c6db0d960e5c37641a58d66198c2d586450dd21b84309803f034906761aa83ca803312641f8835100321c1c25c839302520672072c3d30b0a039c13384e7037e0ef206ac5ff0c521a9c33a865101aa1a5c3548493098d03861f480e5090a11fc07042cf92aa0af44a242cd885211d420c86f48597265c3b08942858310641a188c0857717fc2cf86290cea1a3c32886970a4a1aa2091c40702450ad642186a6855b11f43d740e181c21eba150c4bf0dd103d607a812910c506de0db89b2852308fc485427b893e12ec25e894512861ec4420869a84230d241d180990421096e24f84bb097a25143d88687001608be150869a84230dbc405420d88fa20bc3d742038ad20e641ce865a80330fc424c801906b21c1a100c99103f201320fec26703d601320fcc1c303d709840948266836f0b7416641b58cc606f430941a98ca619d43168601120e1ada049c6cd01261962098c1310e35069606e84cc833b0dfc0f5406980d21b220ccc13b1332113a080c2af071d03ee07d8100832306440d4819d0f11057e0af839281f71bdc0ce80fa83231c4c0c8871e82bf02cc1c4414f897618aa04fc09f0bdd05064a5835303f104fe40c88168267060c07d412f825e1ca438a81990f2d04be3d481a50f15044601187db090e0ed420f817e820b217c40e40f991aa22e204fc5d305fe1782049c1bd0c0d01a62d586630c8a096c3704065910e0d0c24a81ff00c9015620c8324809f09ec1e6804f07d2020c1838235002603c2027c2891035002e33782bd0cf50006000800b0c4d00a620481328017002c087800b020a002c00080ff0052013c25e84a30c4a187c08786210686112c1d9885b0c3a0f5c49181a108c20fa402a404f8052002c00080ff097a189430f810f135618841cc8343094a053c29d809f04ee04fa014c4a9001701a4000c0290002043c0824001897a002c000848f01fe127c35180f91286043c2a581a10d1a04443408399012614ec027409388ee0ae40494111875a14cc02a40f98002123c07f849f0ce6250c087868d095203e2005c001001612f425d82510d39002e25e800a8093031c058801986a2126400c400b8002002c014808f0d020124087868c8093123c07f8399009213f42a0804f809e1292005c029021e00a400086730d46123c07f868d001603e63408399021a013e12485cc801709dc1d68099001500a64958001897a) (q (ReplayFast.packedGroup 6 0x40e00085ef0bda16e42de858f0b9e178420e81ff01ba06c2047c851000611841e7845904ee21f4091808f02060436086866282472144000411f8836152412b40f780d207fc3d880f706ca048c09582bd05a21064141850b09b61c0c221811f102504ae1f586b0824701a40ff80f70246049622182b4824701a40ff80f706ca2554167893b09ba0ad40ff84190e0614c408fc343048d041625f868281ef17b42ee85d900220b042e9409792a21b22006c097065e0034043825304fa089423f838c810b021434140d381ee265c082806901a503de03485b901ee1782086c6e10bd616ac378864503021a92083c4bf0ca1024e04986608207020c04987ab012601a40ff899701ee040c082c59f0b4a16b41a3871103c9040e0348093132e034e25f86a701a61a3a07bc5ed0bba163c069c4190a1d024e34f86df0bd216a406e83f881071dc43284081897612f42e3406980d218e4248864680d3124c24a86da80a31fcc321400d8dd21b6437083e500d1000e0068271000611fc129838d050e04f41f3403188860522006c00d000600c4000805101020c0c109810c8103000c006803100a2034c017821905910146018800308fe082c04083d703420ccc23d821504320a9c0918537070100c6006800300620004028810d041612141e7812b0132249a028c031001a0692018c00d0006020400082d50576047c1c4814703e20eb40b7819f024900b625b83c4801b111c001c003010e0034018808304e223140c2816b004604fc049802f005a153c07b81c10736069c14a817f020a0d6c3ed848900a2025c083841b0266142c28985110ffe134427e8355067e0d3c1a98981020614ac0ff864282670cc422b82cd05720ca2083c6dd0c921bbc36685af0dea199c372834307a9025e1ac830080a303fc0288011094204e43018203049207fc25d814d117206f428587670f421384116825880a303fc04b80510976092431d86410be2186431f859301ba06f40cf81970edd025e25d85df0bce175c2f185b50b760d14283841b0461024e0418271001a000c462813f004605ac0c28031010e04d409982951206009404b814f0022058c049844305a1024e07e88b90a26145426884fd09b20d54049816d080a221c083860b007e1ab20b6c6d50e3a1ac20a7c14f02c605b41b984430d960fec35a416d80aa22e4289851509fa13641aa809307f60d8c1a186ac8127181c049895f0d55058e0da86b30b561bc43228613007e0ff202ac6cd0dea015435b414f8ba617ac2ec83fb0bdd025e14680ff012e004425081390c06080c12481ff0976053420d88b9037a142c3d087bb09820d7c3604097851a12ec0b180510492053c320863107f618fa028c4bb01fe129429d850d09ee025c02888b90c1d058e2e885e70bae0fec2f1414d8da61b0a07ec6dd0dde0e5c3664083826a020c01880fc819f1a942e780cf0d05020e09a8031001a000c04380650736020a032c0010d3e18a4353868f0ca21a0c03286a8810700041fb808300021d741fb898d029a255425f803f0c861bb40c1818b0e9905460ba8254829b000420041478002192435483a10b5d04d604c80028063051c01883cd0ab900c609a800d028e231414a81a704e2000c19c814d0fb2054401883b3076a12d4209414d82c621f4147817a828f000c0a383b30096083402b4147826a000c04c81470442061414a81a100020c2c169811f05760e240f881cd071e0e1c0d18316828f000c04c8135001a088c257833907660d8405e82a5087e11ec00082d30576047c1c481f102de04940e6819f070d04d6006800301162314099c02302ea022412a408586f6168a021c37f0bfd0036001821f00860214384800c812f156c25d8097130d014607f84a50a7614340b788ad11720a12006c21d04860264006845709620f44069400d80021004028800c824b19942cb8653081e1942075c6e90b5604d43524051928a1ec402880ea810b010c001821f0e12021206ac16f01aa0b32090c87511690356456872c810b02fc06380c30132012c2a6800101aa0b4c08f8389067207341c382a5087e0e62021c003043e00260448095062a157a001c00310b2010c004808501fb000408640518002014420040d3800225141fb87b10482033e07585fe810b0ffc17b81a480130e6c0044083848a215a004c00310b2089c021818502d604841138225095a05f40ba84af10b211240428009010621cc1e080d3124a03f2042c30700260952041c8150106021403580ce824300041fb83090576073c1c440438006089c42c8125034e010c19983cb06e204844454043800608941138125052a069c257804307d20c1c193814c8087000c1128859024a000415d8389074e0eac21f804305a607341cc8386824b000c1c28224823f0e9c2d8400384a6086c1f1800300020bdc086c94508021ec41fb805101d718a4353868f0ca207fc24984190e8a22b203fc4bf005700ac3084051897e1984015c3690ddd003600680118aaa17a42ee83970bb100364ce828d0976178c2e885d7023e0432001c39b0005002641983c9078e0fd403f400384360f8c12983ed12ae086c1f183f307da00441298243001a000c18380150026002412a400d8d0617fc31486a70d1e194433a869f0d5206f40ff8493030610741a18397007e0a6c23c853105fa0bec26c84c309d2) (ReplayFast.packedGroup 6 0x9ac10380131372007c2bc8295034e0f640a28021106e01b41ad88070a8e05fc3ed87f1096a098200fc00304d6081c00989b902f2115441d40138026021c001801f117609ac03f820703fa00044ce803f011a06ec031816b03ae024c45d826b005e1fac22b808b011e0d8c02684fb0d520c143524063800201a413588bb031a1f7406380c30112025400b806303b20cc416187e105dd018e22b84b1005e07b4097806303260c7416880fd012e10fc177841905c2152408a403f803e000c135802f0026081c0fe807f00021fac45d8457031a06ec043803f002a05643ee80c70186267404881fb00e2019c19482b9054a10fc04fc945128624f43d84091825e018c07e8097087e0cc417188d3125102160448095002d004e0018763040e09ac03f80850122099c130826d01e61f1400984b3003500d61ca80fd012e0bbc45c80350371010e00080430d89024604280030ec6007c0eb8091012710fc1c8409180061d8c04281d70376007c13588bb000201fc22b816b133a024435386a90c52047c3524091917601364a0804d0541023e366804d0d91022e07e804d012d0216001807f0ec600640ac803e80ff0e6c00f404d88a222e201fc20704d601fc4c8401f8006081c135801f007e026423083e106720ecc098804d04c612dc19d805c807f000c00f82970ec605c4230803f07c2099404285e50ec605c414b846107c2099422c82c5053e005c23980a1026d0216001876302e20a5c23083e104ca081c434832304d610fc1d785e5058a0ae417580170142021414c891500fa0342042c0030002267422c826b010a1adc31686b5023e1aca042c2cb0f6100fe00184a9003e1d8c0b8820710d20c8c1358339076604c4042808b05c6004c01f82ae811709ac10383b3067204c405a82ee810b20a418c803f81e612cc131401f8006081c135801f010e07f404c875d031a00fc1f084b10ebe021410080010fba005406380c306160094014808b08de11b4152408b8fd60f843af812f00c6025c07e843f128a1c144aa403f803e0264001820704d607f4100801502b21f7442a80c70186009419c8794805317642d8858f0ba6027c2f5803f057a1d4a00fc0030ec6021400f802907c10216103826b0ebe00643f3815900ff07e4211401f80061d8c103826b003e205403f87e6803f1d8c103826b0fce021413081eb003209a43e2801e810b09ac3b182070fce05640fc807f8116108a014c0030052181400c402980061f943b1401f90e610ac1cf4019840e09ac13381eb0845000e001854b0031006e3ed882c8033000c00d801f0052000c00f801b07a6118403f8085011e000400c408f8036000c13c83d30ebd021600d85810005020e3308659072e197203fc0030122006c13c814501c2222c41b87571371017e0b88177042e0ef2023c6c50dd21bbc36a828b02a900664ce8019019d006e00182790036208404881430456007c1048047111a23fc0bf405986e61bca028c12101a900ee0a08228803f09e441080910286094c115820b05460a74089801f03bd006e001854b003600ec2bc878f0002014435386970ca218a42e786750d4a1a0c2218419068a017a028c99b00621ec44aa894510860af4141850b097e136c0f286428063194c33286590cbe198c01886668077000c000854b003600ec03f87b100b21a9c34b86510c5219d434185ff0d521064028407f8006152c000803b0036200c02c86a70d2e194431486750d4a1a7c354868f08320bfc2844059933612fc01586608077216c001401b8006024413c8455003621a40bc8209039200ec23381e68037000c13c875f07ba152c000801b0d4e1a5c32886290cea1a0c2ff86a9083a01461a282ff09260a6a00dc0030a9609e422a846300021d7c1ee8945128625544cb84bf068a0bfc32186610dda01441b68610803301fc09a40038006126402c801b07e212e4383812900310166138833504a6016409e40438002041200dc003021e0004049801b09be021402181470736043408387ab083607fc4cb84bf068a1a9c249818308862092021c0010bda16e42f08493068a040a00dc003021e0004049849901ea0c2407b83e108c207141fb8147008604ac1d4801b021a035420d816f0a1613840d482cf132e00fc17f88d88037000402181470892062c00d808f037a1eac091803f0e761d2c06e8082825700044ab40f780060e8c04c88650f3e12bc1a480f70e860eec16282c7033a005c0ae894a81ef0c6c21681b6803304b444f801881a710742498183088609d4456408f800219442fa85bd0b2e07c41c7408383061b8a032c025065a08a2006c543050e09a4139830c8007000c006846103ea094c1db400d811e000c095800d0002207a006c003011e04ac1fb800104ee03dc35c809300ca003404181ff01a50196001808f025600041fb80f70d72024c13b8153010e12fc03240f7800205cc09a80f704fe0b7434186750d3e1a9c34781330d5104d6332865d0cce198c33086590ca604ce1a18397046d04ae000806904a2102c04287eb0206051c0b9810d0256191c30d85950c5a18f422180dd1096211a095c41b00d2048c09981ff025613fc35384e505d904ce15e841b0cca197432f818308860a0c22584c50a160de42d9412b83fe107438b84ff09ba140c0f2869707b6167a091c6530b421ad433a81810d5d))) (q (q (ReplayFast.packedGroup 6 0xbba015c0010f02126c102824f0472003c2a284af038a028c43c823f010a23a40164023897625ec4a284bd045e1a1a010c001093608ec0078781040a093c05188790a8a12bc00e8099010e271c00c80b30182031411e8075030e14b41a0833d0042008c2ba883f05e2265417c82b3087e00ac4ce8401009a05bc017c0f9128500ae25d897b128612f405383ef01f1008e000823b0032126c102800f138e1e040438099049e028c43c8545095e00741ca80c5016608f40c38075068214b419e8021095a0ae4174839103c223d417c809f00c201640cc852109f20d9a010c15705e210fc12d87b1059e027a00ec3e900ae08d4060876a801f0064000849b040a003c0d38295003a0d6c00d401d80420064007801d0002126c102824f014608ec04c822511c6017401c84af06ea0ae425680d90ffa078c16b80e908e610fc01187b105960012011c4bb12f6250c25e81270cdd008600c800f0002126c1028295034e006c1d7835a803b0a540d38001040a126c00d811d06b5003e0008205049e126c3c0801d047a02cc05789c7001e0bcc23282ee801f000424d8205049e028c11d854500321e04257801d047a02cc05680af06c2271c04c823f004a0cc40078467004200440c783df0322100c011808300561a7a011c24b0861008609780811339006600080190936093c407817d041e054200cc02100021e0404480991222115424d82050032071418a816907790066000849b040a0062010c855030d007e29b88110efd00763c080990936061c052816080330c5414840178072003e15882f4801b13641b7400986720bba002c6010d6a1adc2e986750346194a001c33105dd00060008003040e037c0208001000600240ea80e28003002424c8003040e09ac000800506a20fc4006804902be0abc01b400d852e1d8c0b883f106a21264103832300b6005c157887b01760e4a002c001001a0024001820704d6003c133826d03fa01f4079800508c211640fb805d03d2011403183a307c1003e000800d00121264001820704d606fc00782970132021403d88e5055e08fc0af82d900321f740ed81dd09620f8419b83208033031c0588100801f000c00081bf001a002424c82070ec621a40ed848d08c224e4007819d0655003e18783e105620c82000c0090932000c103826b0002099c007835101de006402481110fb900660018207001212640078351090e09ac000826701de1d8c00c8295003500660cd8314801f000c13582070002003400481fd00321d8c01d842d061e1d7c1cd83e08003000c004848d09321f943b1800f001a070c0b28341003a030c05880c7017e021c0b38281031a00041c1801f026e0bd4177843f0572027a00fc7e50386059c2af4001800201741c582e1026e157c4ce87b1003e065430886ef0c86034c376401f887e119c039818f025e00f400f84050d3d007e156841b02321014308401d840e09ac3ee83230046056403d807902210036004800d021d004e18983110e8d0026001800f0006081c1358013001226e407383d302b6046c1ab814b0f1a03941374009802600bc35c802f0006004c0768567005e000c00980ed03ee00bc010800304d600dc22c84610646002401a801f02d600cc0bb801302e20d5c076820700ba04dc01c8473007e14d4021801d06d500fe01c800102d600fc1ca80c105ca0ba402380730a8e099c1df82b7082e01543d840218012000401a801f02d600cc01f87b1024a000c0178459003e087c0bb801301da081c135804b00be099c449802100c720d408580d080bf002401a8033003e05ac0dd80428097002400080350066012c3d8802f003e05ac01f8013072a011c0b584b300aa105c02f4055884e142c289851709fa06b43b987aa809700bc01980350006007c0b58009002603b448e81bb0ace010e000808b05b500d6009802f003e0fa4001826b040e154c0ee826106760e9200fc02f00261ae400f402f8026000c135802f07a214f2017c0090002007c0198003002609ac103804b052a019407681a7015600d419180870046240c130802f052607ec03582e300e201dc1ca82f1087e010c3d8402f800609ac1038009003e004c00080ed034e02ac0198967006a0c8c011890304c20a5409b8055005e01a403b402f817a00ba02ac0c1018a018a021c0550836010c1928954806b012c1358295040e0194076824300ce0b8c01a81fb00d601c41784035852a0b8c0f7816b007e10fc238803505b501a601c83a480cf087c1358295040e259c07687e504c204dc03380db019200ba033c0cb019a018e03983a4809b03ac35286d90c2607c41be403f802200fa025c0ed04d20ee418f403f8bde174c2f585d9117e1772019c2f70025007e0c580010012000c3b180130fba031c05f804b133a030c00f81b3024a03aa00fc0010012000c3b180870502004c3ee80c7017e012c4ce80c3003e00cc23482a480670024000800305021d8c3ee80c7017e030c043801300962674233801e805f081c13580650f29007e097818f01fa025c4a2840502d900260018207002600240be826b02f21f9c07781508013000c00487628027000c103801301be010400f402183ee07a200fc01f0006038c009401f803e000c1358207002626e406f83d90af20a543f38021013a026c01987d90212240c3ed8261096a09a420840218006) (ReplayFast.packedGroup 4 0x2641f08003055208fc00d40098002126c102825107620022006c001040a093c051849b002e203c11c800d001e10fc02e855700720a92007c0170002126c00c8205052a006c1a0800d0476003c127880f047a008411c8529138e028c011801100ba155c00e803905de0b4404b80fd0572009c16f88fb013e115c1e8850b010e12c428e80d903c623d417c81988047008c4a289430f62260c15c82cf0662000c22b83d1131d008e12d827b00ba0ac401c88d2801b000411d800f0032005c0d3849b040a093c407823d004208e405180f10a520a544e380b3017202dc112801b06820034011843f0aae0bc2011c39502d6008c4a289430f62260c45c82cf0a160cc441f851d05f204ea011c16b04b60cc441f82f9005e25ea006c205044a12b41ca829502d60ae401382e705d20b7c1c881ef103223d417c802300c201640cc899d0a4e03ec00640238046267407d85ab0b46260c2d7402189360fa402b804f016e1daa00bc001093608144e3824f01460084015852d002e00e419e82ee803b10c430184a1040607c40b784bf033e053200bc001040a093c051849b001e00ac29687810132006401089c7030e00540128017087e0ae40b08341047615142578879003a021c04f402b8002093c24d82050f0200844e38239047a02bc015802d8aae)) (q (ReplayFast.packedGroup 3 0x126c08b824d0a5a01d400a87810a8a0d442a88005066e0a9c1d4801e800b000411d824f000608443368117049a0814051852d0152126c03a87810a8a00542a888a706a224e4257806f10aa021c1a0800700a60ec4004800b00521ec40188005128a250c4cb870500a2110c30a400b872a03fc04084bd0f361cd419e803902de035c3fe81cb013e002c009839d0cd1002600480290f6200144a28943132e0b3c38283fb05fe06ac3de4009897625ec13d84bd0015000e0008205049e126c00686f904ee118404c822302f2203c11c823d138e02cc057800900061ae41d8802c8007000424d8205049e203c11e80af0166) (ReplayFast.packedGroup 1 0x4ba80011122000424d824f000609ac14488b31341000e0008003015219b412782050146)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15584 : (runProg 6 (evenMask 217) (s15584,get4 s15584 0) p15584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  intro h64 h69 h76 h84 h90 h100 h119 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
  have u56 := (R u120 Z2878 120)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15584 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z1250 57),(R u64 Z2471 64),Z5266⟩,⟨(R u65 Z430 65),Z1564,(R u121 Z2961 121),(R Z5613 u117 117)⟩,⟨Z663,Z1885,Z3735,Z6733⟩,⟨Z922,Z2222,Z4650,Z7490⟩⟩,⟨⟨(R u65 Z68 65),(R u90 Z1331 90),(R u121 Z2542 121),Z5434⟩,⟨(R u76 Z520 76),(R Z1657 u128 128),(R u64 Z3088 64),(R Z5638 u115 115)⟩,⟨(R u71 Z733 71),Z1972,Z3805,Z6814⟩,⟨Z980,(R u100 Z2270 100),Z5010,Z7568⟩⟩,⟨⟨Z287,Z1393,Z2668,(R Z5490 u117 117)⟩,⟨(R u76 Z585 76),Z1732,Z3319,(R Z5769 u115 115)⟩,⟨(R u76 Z795 76),Z2083,Z3863,Z6933⟩,⟨(R (R Z1070 u69 69) u87 87),Z2332,(R Z5117 u84 84),(R (R Z1070 u69 69) u87 87)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1495 u125 125),(R u120 (R u119 Z2905 119) 120),Z5570⟩,⟨Z629,Z1765,Z3589,Z5826⟩,⟨(R u65 Z851 65),(R (R Z2157 u46 46) u58 58),Z4441,Z7078⟩,⟨Z1116,Z2396,(R Z5170 u84 84),Z1116⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 (R u90 Z1270 90) 121),Z2489,Z5278⟩,⟨(R u90 (R u76 Z469 76) 90),(R u127 Z1592 127),Z3018,Z5619⟩,⟨Z679,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3763,Z6782⟩,⟨(R (R Z967 u84 84) u115 115),Z2236,Z4686,Z7496⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u90 Z1339 90) u122 122),(R (R Z2585 u54 54) u58 58),Z5441⟩,⟨(R u76 Z529 76),(R u65 Z1694 65),(R (R Z3120 u122 122) u128 128),(R Z5648 u117 117)⟩,⟨(R u71 Z745 71),Z1976,Z3830,Z6835⟩,⟨Z984,(R u100 (R u76 Z2277 76) 100),Z5040,Z7584⟩⟩,⟨⟨Z293,Z1403,(R u120 (R u100 Z2704 100) 120),(R Z5504 u117 117)⟩,⟨(R u76 Z589 76),Z1743,Z3353,Z5777⟩,⟨Z799,(R u121 Z2112 121),Z4094,Z6954⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z2346 u125 125),(R Z5121 u84 84),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z364 71),(R u126 Z1530 126),(R u120 (R u119 Z2914 119) 120),Z5598⟩,⟨Z637,(R u100 Z1858 100),Z3596,Z5841⟩,⟨Z859,Z2171,(R Z4450 u115 115),Z7294⟩,⟨Z1126,(R u127 Z2430 127),(R Z5176 u84 84),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1279 121),(R Z2504 u128 128),Z5296⟩,⟨(R u90 (R u76 Z478 76) 90),Z1638,(R u57 Z3032 57),Z5625⟩,⟨Z692,Z1925,Z3780,Z6796⟩,⟨Z972,Z2240,Z4935,Z7507⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1363,(R Z2607 u122 122),Z5466⟩,⟨(R u76 Z575 76),(R u65 Z1701 65),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z5736⟩,⟨(R u71 Z751 71),(R u120 (R u100 Z2068 100) 120),Z3839,Z6881⟩,⟨Z988,(R u100 Z2285 100),(R Z5071 u84 84),Z7595⟩⟩,⟨⟨(R Z297 u69 69),(R u76 Z1426 76),(R (R (R Z2741 u54 54) u55 55) u61 61),Z5519⟩,⟨(R u76 Z594 76),(R u100 Z1750 100),Z3456,Z5796⟩,⟨(R u76 Z803 76),(R u121 Z2121 121),(R Z4182 u84 84),Z6969⟩,⟨(R (R Z1100 u30 30) u54 54),(R u126 Z2382 126),(R Z5141 u84 84),(R (R Z1100 u30 30) u54 54)⟩⟩,⟨⟨(R u71 Z370 71),(R u126 (R u90 Z1539 90) 126),(R u120 Z2923 120),Z5602⟩,⟨(R Z646 u69 69),(R u100 Z1867 100),Z3677,(R Z5855 u115 115)⟩,⟨(R u90 Z895 90),(R Z2186 u122 122),Z4546,Z7398⟩,⟨Z1193,(R u127 Z2439 127),Z5215,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u90 Z1320 90),(R u57 Z2509 57),Z5424⟩,⟨(R u90 (R u76 Z482 76) 90),Z1649,(R u127 (R u121 Z3056 121) 127),Z5632⟩,⟨Z702,Z1963,Z3786,Z6804⟩,⟨Z976,Z2245,Z4981,Z7520⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1389,(R Z2634 u55 55),Z5479⟩,⟨(R u76 Z581 76),Z1712,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5755⟩,⟨Z787,(R u120 (R u100 Z2073 100) 120),Z3858,Z6919⟩,⟨Z996,(R (R Z2318 u46 46) u61 61),(R Z5100 u84 84),Z7630⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1469 u30 30) u61 61),(R u126 (R u120 Z2813 120) 126),Z5549⟩,⟨(R u76 Z598 76),Z1756,Z3534,Z5805⟩,⟨(R u65 Z843 65),(R u121 Z2128 121),Z4342,Z7058⟩,⟨Z1105,(R u126 Z2390 126),(R Z5155 u84 84),Z1105⟩⟩,⟨⟨(R u65 Z418 65),(R u126 (R u90 Z1545 90) 126),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5609⟩,⟨(R Z651 u69 69),Z1871,Z3710,Z6715⟩,⟨(R u90 Z908 90),Z2194,Z4594,Z7419⟩,⟨(R u120 Z1228 120),(R Z2449 u103 103),Z5237,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),Z2472,Z5268⟩,⟨(R u65 Z431 65),(R u127 Z1583 127),(R u121 Z2962 121),Z5615⟩,⟨(R (R Z675 u30 30) u46 46),Z1902,Z3737,Z6764⟩,⟨Z926,Z2226,(R Z4654 u115 115),Z7491⟩⟩,⟨⟨(R u65 Z69 65),(R (R u90 Z1336 90) u122 122),(R (R Z2556 u115 115) u117 117),Z5436⟩,⟨(R u76 Z522 76),(R Z1658 u128 128),(R u64 Z3090 64),(R Z5639 u117 117)⟩,⟨(R u71 Z739 71),Z1973,Z3806,Z6815⟩,⟨Z981,(R u76 Z2272 76),Z5019,Z7576⟩⟩,⟨⟨Z288,Z1394,Z2670,Z5492⟩,⟨(R u76 Z586 76),(R u100 Z1739 100),Z3339,(R Z5770 u117 117)⟩,⟨(R u76 Z796 76),(R u57 Z2086 57),Z3868,Z6936⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z2342 u125 125),(R Z5118 u84 84),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1496 u125 125),(R u120 (R u119 Z2907 119) 120),Z5575⟩,⟨Z631,(R (R Z1817 u103 103) u115 115),Z3591,(R Z5830 u115 115)⟩,⟨(R u65 Z853 65),(R (R Z2159 u46 46) u58 58),Z4442,Z7191⟩,⟨Z1119,Z2401,(R Z5172 u84 84),Z1119⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u90 Z1271 90) 121),Z2495,Z5283⟩,⟨(R u76 Z470 76),(R u127 Z1595 127),(R u57 Z3020 57),(R Z5620 u115 115)⟩,⟨Z680,(R (R Z1922 u69 69) u117 117),Z3775,Z6791⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z2237,(R Z4702 u115 115),Z7497⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u90 Z1340 90) u122 122),Z2590,Z5457⟩,⟨Z545,(R u65 Z1695 65),(R u126 Z3207 126),Z5715⟩,⟨(R u71 Z746 71),Z2030,Z3833,Z6837⟩,⟨Z985,(R u100 Z2279 100),Z5045,Z7586⟩⟩,⟨⟨(R Z294 u69 69),Z1412,(R u100 Z2706 100),Z5511⟩,⟨(R u76 Z591 76),Z1744,Z3384,(R Z5781 u115 115)⟩,⟨Z800,(R u121 Z2115 121),Z4114,Z6959⟩,⟨Z1079,(R Z2347 u125 125),(R (R Z5122 u84 84) u115 115),Z1079⟩⟩,⟨⟨(R u71 Z366 71),(R u126 (R u90 Z1533 90) 126),(R u120 Z2916 120),Z5599⟩,⟨Z638,(R u100 Z1860 100),Z3620,(R (R Z5843 u115 115) u117 117)⟩,⟨Z864,Z2180,(R Z4454 u117 117),Z7297⟩,⟨Z1127,(R u127 Z2433 127),(R Z5181 u84 84),Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1280 121),(R Z2505 u128 128),Z5301⟩,⟨(R u76 Z479 76),Z1640,(R u57 Z3033 57),Z5626⟩,⟨Z699,Z1937,Z3782,Z6801⟩,⟨Z973,Z2241,Z4959,Z7512⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1365,(R Z2608 u122 122),Z5471⟩,⟨(R u76 Z576 76),(R u65 Z1703 65),(R u127 (R u119 Z3255 119) 127),Z5741⟩,⟨Z758,(R u120 Z2070 120),Z3840,Z6888⟩,⟨Z989,(R u100 (R u76 Z2286 76) 100),(R Z5093 u84 84),Z7621⟩⟩,⟨⟨(R Z298 u69 69),(R u90 (R u76 Z1432 76) 90),(R (R Z2744 u54 54) u61 61),Z5540⟩,⟨(R u76 Z595 76),(R u100 Z1752 100),Z3509,(R Z5798 u117 117)⟩,⟨Z804,(R u121 Z2123 121),Z4226,Z7010⟩,⟨(R (R Z1101 u30 30) u54 54),(R u126 Z2384 126),(R Z5146 u84 84),(R (R Z1101 u30 30) u54 54)⟩⟩,⟨⟨Z386,(R u126 Z1541 126),(R (R u120 Z2930 120) u128 128),(R Z5604 u117 117)⟩,⟨(R Z647 u69 69),(R u100 Z1868 100),Z3691,(R Z5858 u117 117)⟩,⟨Z897,(R Z2187 u122 122),Z4554,Z7400⟩,⟨Z1194,Z2440,Z5220,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u90 Z1325 90),(R u57 Z2512 57),Z5429⟩,⟨(R u90 Z483 90),(R Z1654 u128 128),(R u127 (R u121 Z3057 121) 127),(R Z5633 u115 115)⟩,⟨Z703,Z1965,Z3789,Z6807⟩,⟨Z977,Z2248,Z4984,Z7529⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1390,(R Z2635 u55 55),Z5481⟩,⟨(R u76 Z582 76),Z1717,(R u64 (R u62 Z3276 62) 64),Z5759⟩,⟨Z788,(R u100 Z2074 100),Z3859,Z6920⟩,⟨Z1023,(R (R Z2320 u46 46) u61 61),(R Z5108 u84 84),Z7644⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1470 u30 30) u61 61),(R u126 Z2815 126),Z5552⟩,⟨Z599,Z1757,Z3572,(R Z5809 u115 115)⟩,⟨(R u65 Z845 65),Z2131,Z4362,Z7064⟩,⟨Z1108,(R u126 Z2391 126),(R Z5158 u84 84),Z1108⟩⟩,⟨⟨(R u65 Z422 65),(R u126 Z1546 126),(R u121 Z2955 121),Z5610⟩,⟨Z653,Z1874,Z3712,Z6716⟩,⟨Z909,Z2198,Z4614,Z7421⟩,⟨(R (R Z1229 u84 84) u87 87),(R u64 Z2460 64),Z5240,(R (R Z1229 u84 84) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u90 Z1265 90) 121),(R u64 Z2473 64),Z5270⟩,⟨Z436,(R u127 Z1586 127),(R u121 Z2963 121),Z5617⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z1919 u69 69) u103 103),Z3738,Z6779⟩,⟨(R (R Z964 u84 84) u87 87),Z2228,(R Z4658 u117 117),Z7492⟩⟩,⟨⟨(R u65 Z70 65),(R (R u90 Z1337 90) u122 122),(R (R Z2581 u54 54) u58 58),Z5437⟩,⟨(R u76 Z523 76),(R u65 Z1689 65),(R Z3095 u58 58),Z5641⟩,⟨(R u71 Z740 71),Z1974,Z3808,Z6816⟩,⟨Z982,(R u100 Z2273 100),Z5027,Z7578⟩⟩,⟨⟨Z289,Z1399,Z2675,Z5497⟩,⟨(R u76 Z587 76),(R u100 Z1740 100),Z3341,Z5772⟩,⟨(R u76 Z797 76),(R u57 Z2089 57),Z3875,Z6942⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z2344 u125 125),(R Z5119 u84 84),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1497 u125 125),(R u120 (R u119 Z2910 119) 120),(R Z5579 u115 115)⟩,⟨Z632,(R u100 Z1852 100),Z3593,(R Z5833 u117 117)⟩,⟨(R u65 Z854 65),(R (R Z2161 u46 46) u58 58),Z4443,Z7217⟩,⟨Z1121,Z2402,(R (R Z5173 u84 84) u115 115),Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1274 121),(R Z2501 u128 128),Z5290⟩,⟨(R u90 Z472 90),(R u127 Z1598 127),(R u57 Z3021 57),(R Z5621 u117 117)⟩,⟨Z685,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3776,Z6793⟩,⟨(R (R Z969 u87 87) u115 115),Z2238,(R Z4714 u117 117),Z7498⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1358,Z2596,Z5462⟩,⟨(R u76 Z573 76),(R u65 Z1698 65),(R u126 Z3208 126),Z5723⟩,⟨(R u71 Z748 71),(R (R Z2055 u36 36) u56 56),Z3835,Z6846⟩,⟨Z986,(R u76 Z2281 76),(R Z5049 u115 115),Z7590⟩⟩,⟨⟨(R Z295 u69 69),(R u90 Z1421 90),(R u120 (R u100 Z2709 100) 120),Z5514⟩,⟨(R u76 Z592 76),Z1746,Z3451,(R Z5784 u117 117)⟩,⟨(R u76 Z801 76),(R u121 Z2117 121),(R Z4138 u84 84),Z6961⟩,⟨Z1082,(R u126 Z2377 126),(R (R Z5123 u84 84) u117 117),Z1082⟩⟩,⟨⟨(R u71 Z368 71),(R u126 Z1535 126),(R u120 Z2917 120),Z5600⟩,⟨Z641,(R u100 Z1862 100),Z3674,(R Z5845 u115 115)⟩,⟨Z865,(R Z2183 u122 122),Z4462,Z7303⟩,⟨Z1128,Z2434,(R (R Z5185 u84 84) u115 115),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u90 Z1315 90),(R Z2506 u128 128),(R Z5305 u115 115)⟩,⟨(R u90 (R u76 Z480 76) 90),Z1643,(R u57 Z3034 57),(R Z5628 u117 117)⟩,⟨Z700,(R (R Z1945 u46 46) u54 54),Z3783,Z6802⟩,⟨Z974,Z2242,Z4964,Z7517⟩⟩,⟨⟨Z141,Z1366,(R Z2611 u122 122),Z5474⟩,⟨(R u76 Z578 76),(R u65 Z1704 65),(R u127 Z3256 127),(R Z5745 u115 115)⟩,⟨Z774,Z2071,Z3841,Z6891⟩,⟨Z990,(R u100 (R u76 Z2288 76) 100),(R Z5095 u84 84),Z7625⟩⟩,⟨⟨(R u7 Z317 7),(R u90 (R u76 Z1436 76) 90),(R u126 (R u120 Z2809 120) 126),Z5542⟩,⟨(R u76 Z596 76),(R u100 Z1753 100),Z3527,Z5800⟩,⟨Z808,(R u121 Z2125 121),Z4246,Z7025⟩,⟨(R (R Z1102 u30 30) u54 54),(R u126 Z2386 126),(R Z5148 u84 84),(R (R Z1102 u30 30) u54 54)⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z1542 126),(R u57 Z2941 57),Z5606⟩,⟨(R Z649 u69 69),(R u100 Z1869 100),Z3707,(R (R Z5864 u115 115) u117 117)⟩,⟨(R u90 Z899 90),(R Z2188 u122 122),Z4562,Z7409⟩,⟨(R u120 Z1223 120),(R u127 Z2443 127),Z5233,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u90 Z1326 90),(R u57 Z2518 57),Z5432⟩,⟨(R u90 Z485 90),(R Z1655 u128 128),(R u121 Z3060 121),(R Z5634 u117 117)⟩,⟨Z704,Z1968,Z3801,Z6808⟩,⟨Z978,Z2254,Z4985,Z7559⟩⟩,⟨⟨Z247,Z1391,Z2637,Z5486⟩,⟨(R u76 Z583 76),Z1729,(R u64 (R u62 Z3277 62) 64),Z5766⟩,⟨(R u76 Z790 76),(R u120 (R u100 Z2075 100) 120),Z3861,Z6922⟩,⟨Z1032,Z2325,(R Z5113 u84 84),Z7742⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R Z1472 u30 30) u61 61),(R u126 Z2816 126),Z5557⟩,⟨Z609,Z1758,Z3574,(R Z5812 u117 117)⟩,⟨(R u65 Z847 65),Z2136,Z4414,Z7069⟩,⟨Z1109,(R u126 Z2393 126),(R Z5163 u84 84),Z1109⟩⟩,⟨⟨(R u65 Z424 65),Z1553,(R u121 Z2956 121),Z5611⟩,⟨Z654,Z1877,Z3713,Z6718⟩,⟨(R u90 Z910 90),Z2207,Z4622,Z7437⟩,⟨Z1235,Z2463,Z5241,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u90 Z1268 90) 121),Z2487,Z5275⟩,⟨Z440,(R u127 Z1589 127),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5618⟩,⟨(R (R Z678 u30 30) u46 46),(R (R (R Z1920 u69 69) u103 103) u117 117),Z3739,Z6780⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z2232,Z4666,Z7495⟩⟩,⟨⟨(R u65 Z71 65),(R (R u90 Z1338 90) u122 122),(R (R Z2582 u54 54) u58 58),(R Z5439 u117 117)⟩,⟨(R u76 Z525 76),(R u65 Z1692 65),(R (R Z3118 u122 122) u128 128),(R Z5645 u115 115)⟩,⟨(R u71 Z742 71),Z1975,Z3809,Z6829⟩,⟨Z983,(R u76 Z2275 76),Z5034,Z7582⟩⟩,⟨⟨Z291,Z1401,Z2681,(R Z5501 u115 115)⟩,⟨(R u76 Z588 76),(R u100 Z1741 100),Z3352,(R Z5774 u115 115)⟩,⟨Z798,(R u57 Z2095 57),Z3881,Z6953⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2345 u125 125),(R Z5120 u84 84),(R (R Z1074 u69 69) u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1498 u125 125),(R u120 (R u119 Z2911 119) 120),(R Z5582 u117 117)⟩,⟨Z635,(R u100 Z1855 100),Z3595,(R Z5838 u115 115)⟩,⟨(R u65 Z856 65),(R (R Z2162 u46 46) u58 58),Z4446,Z7228⟩,⟨Z1124,Z2428,(R (R Z5174 u84 84) u117 117),Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1277 121),(R Z2503 u128 128),(R Z5294 u117 117)⟩,⟨(R u90 Z476 90),(R Z1600 u87 87),(R u57 Z3022 57),Z5623⟩,⟨Z689,Z1924,Z3778,Z6795⟩,⟨Z971,Z2239,(R Z4919 u84 84),Z7499⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1362,Z2602,Z5464⟩,⟨(R u76 Z574 76),(R u65 Z1700 65),(R u126 Z3209 126),Z5730⟩,⟨(R u71 Z749 71),(R u100 Z2067 100),Z3837,Z6876⟩,⟨Z987,(R u100 (R u76 Z2283 76) 100),(R Z5052 u117 117),Z7594⟩⟩,⟨⟨(R Z296 u69 69),(R u90 (R u76 Z1423 76) 90),(R (R (R Z2740 u54 54) u55 55) u61 61),Z5515⟩,⟨(R u76 Z593 76),(R u100 Z1749 100),Z3452,Z5794⟩,⟨(R u76 Z802 76),(R u121 Z2119 121),(R Z4162 u84 84),Z6965⟩,⟨(R (R Z1098 u30 30) u54 54),(R u126 Z2380 126),(R Z5125 u84 84),(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨(R u71 Z369 71),(R u126 Z1536 126),(R u120 Z2920 120),Z5601⟩,⟨Z644,(R u100 Z1866 100),Z3675,(R Z5848 u117 117)⟩,⟨Z877,(R Z2185 u122 122),Z4526,Z7320⟩,⟨Z1182,(R u127 Z2437 127),(R (R Z5188 u84 84) u117 117),Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u90 Z1316 90),Z2507,(R Z5308 u117 117)⟩,⟨(R u76 Z481 76),Z1644,(R u127 (R u121 Z3045 121) 127),Z5630⟩,⟨Z701,(R (R Z1949 u46 46) u54 54),Z3784,Z6803⟩,⟨Z975,Z2243,Z4977,Z7518⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1388,(R Z2612 u122 122),(R Z5476 u115 115)⟩,⟨(R u76 Z579 76),Z1706,(R u127 (R u119 Z3257 119) 127),(R Z5748 u117 117)⟩,⟨(R u76 Z785 76),(R u120 Z2072 120),Z3854,Z6897⟩,⟨Z994,(R (R Z2316 u46 46) u61 61),(R Z5096 u84 84),Z7628⟩⟩,⟨⟨(R u71 Z319 71),(R u76 Z1439 76),(R u126 (R u120 Z2812 120) 126),Z5544⟩,⟨(R u76 Z597 76),(R u100 Z1754 100),Z3531,(R Z5802 u115 115)⟩,⟨(R u65 Z840 65),(R u121 Z2126 121),Z4318,Z7055⟩,⟨Z1103,(R u126 Z2388 126),(R Z5150 u84 84),Z1103⟩⟩,⟨⟨(R u65 Z415 65),(R u126 (R u90 Z1544 90) 126),(R u57 Z2945 57),Z5608⟩,⟨(R Z650 u69 69),(R u100 Z1870 100),Z3708,Z6713⟩,⟨(R u90 Z907 90),Z2189,Z4582,Z7412⟩,⟨(R u120 Z1224 120),(R u127 Z2446 127),Z5236,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u90 Z1328 90),(R u121 Z2541 121),Z5433⟩,⟨(R u90 Z486 90),(R Z1656 u128 128),Z3071,Z5636⟩,⟨(R u7 Z716 7),Z1971,Z3803,Z6813⟩,⟨Z979,Z2269,Z4989,Z7564⟩⟩,⟨⟨Z267,Z1392,Z2666,Z5488⟩,⟨(R u76 Z584 76),Z1730,(R u64 (R u62 Z3280 62) 64),Z5768⟩,⟨(R u76 Z791 76),(R u120 Z2076 120),Z3862,Z6928⟩,⟨Z1054,Z2330,(R Z5116 u84 84),Z1054⟩⟩,⟨⟨(R u7 Z339 7),Z1485,(R u126 Z2818 126),Z5564⟩,⟨Z628,Z1763,Z3579,Z5821⟩,⟨(R u65 Z849 65),Z2138,Z4438,Z7072⟩,⟨Z1114,(R u126 Z2394 126),(R Z5165 u84 84),Z1114⟩⟩,⟨⟨(R u65 Z428 65),Z1554,(R u121 Z2957 121),(R Z5612 u115 115)⟩,⟨Z657,Z1879,Z3733,Z6732⟩,⟨(R Z913 u84 84),Z2220,Z4642,Z7441⟩,⟨(R u57 Z1248 57),(R u64 Z2464 64),Z5245,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15584 ok15584)
