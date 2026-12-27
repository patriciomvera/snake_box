import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s34515 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 8043744270026546003992) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1026932871938179148) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755017) (lf 6124985639985762959368) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9740205143286557491204) (lf 83571944439832) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637880969) (lf 819749696624312364) (lf 15637880969) (lf 15637880969)) (node (lf 120410416439491) (lf 1103458883646619656) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 7305676342096147333132) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 102263910105146) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 98962489540660) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330785941) (lf 1103490770289606676) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040481) (lf 765694403246637078) (lf 1040481) (lf 1040481))) (node (node (lf 1253527) (lf 1117012563684425818) (lf 1253527) (lf 1253527)) (node (lf 12416639157) (lf 1053942375477149750) (lf 12416639157) (lf 12416639157)) (node (lf 122610177982670) (lf 1130504672948715562) (lf 122610177982670) (lf 122610177982670)) (node (lf 3506477) (lf 8191210143922015158310) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 8412490002516081475612) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1053958868151566420) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 828737101985349640) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 918828888426643500) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480331) (lf 1103483072902791176) (lf 15906480331) (lf 15906480331)) (node (lf 1728691) (lf 8191246158425383026700) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 102263910547514) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824099) (lf 954862085505450036) (lf 12550824099) (lf 12550824099)) (node (lf 16577650839) (lf 1103489670912180246) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 8560172038198548529174) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 1053967664244621323) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 918836587021303866) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 134705073340464) (lf 15504007363) (lf 15504007363)) (node (lf 3277113) (lf 8191246174918057443370) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 918820092333621276) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 8634112172065223917654) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726061) (lf 7231790286609372577804) (lf 15906726061) (lf 15906726061))) (node (node (lf 253963) (lf 94567060717612) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 8412697176895033917484) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 1130484879725854732) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 963882479772155980) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 9150611980239078457396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 50033349713947) (lf 1130514567479771162) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7305739400187512029210) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 8412417942723020161048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150619963546) (lf 9150611983537613340730) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074083391570215076) (lf 1130514569895690302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 7453376419664914595896) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 102263909990407) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 1053928083168247836) (lf 12282290339) (lf 12282290339)) (node (lf 57729259986953) (lf 1117018059967332448) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943847) (lf 6272586616372495335436) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 6863008549512073887796) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1130514566540247052) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 7305793440084505690132) (lf 2056379) (lf 2056379))) (node (node (lf 7895918115861830975622) (lf 981902375571374166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 1026920777310076982) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853149) (lf 1130496976098770982) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 909817289648767012) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 8633895965198249279512) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732412989545260630046) (lf 125351037239368) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143526599) (lf 1130531063107223622) (lf 131407143526599) (lf 131407143526599)) (lf 3457357)))) (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (node (lf 10671595673) (lf 8634058094784834912280) (lf 10671595673) (lf 10671595673)) (node (lf 14161584323) (lf 112158642536524) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 7305577260705321746440) (lf 15638257893) (lf 15638257893))) (node (node (lf 1138699) (lf 837755301926486044) (lf 1138699) (lf 1138699)) (node (lf 1044936279761125512) (lf 9150404810258172526636) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8634058124478226456714) (lf 1103464381204840456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007267) (lf 8781415867995595816972) (lf 2007267) (lf 2007267))) (node (node (lf 29138736029701) (lf 963872580610506763) (lf 29138736029701) (lf 29138736029701)) (node (lf 3691421747) (lf 7822338320538517733428) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1130534358286712852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 8191120063133374562326) (lf 3219847) (lf 3219847))) (node (node (lf 12416393365) (lf 125353386082400) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 8634112154473037873206) (lf 16711622839) (lf 16711622839)) (node (lf 122609909481630) (lf 1130514568553513002) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244337) (lf 855777391849898026) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 7527082315773431414812) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 9150639019429028773972) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962059) (lf 7453313342881852227592) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 918828887084204043) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 9150503889449974857772) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906480325) (lf 1103489669972656136) (lf 15906480325) (lf 15906480325)) (node (lf 2007253) (lf 675621311187435540) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 9060483144) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 9150548929844295155764) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1130525562327777302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 8560181045397803286550) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1053968763756265479) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 963872581281824826) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8634112179769926238370) (lf 1130507972423172152) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 999900278654697520) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 8486457122796149047324) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 1035947767908532314) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 98960878764043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 981879285223211052) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130494775330652172) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 7231889370199221420052) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1026932871938015243) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 9150639001836842729524) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558295504352788506) (lf 1130494776941264932) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 6272640672762163413028) (lf 3326231) (lf 3326231))) (node (node (lf 156132597465100) (lf 774702705234247704) (lf 156132597465100) (lf 156132597465100)) (node (lf 12685107373) (lf 1053944575842664506) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 1103490773510832196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 8191264197013148352568) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 918817891967762443) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 7527082324569524437036) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 1117021358502264928) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 6272631652368769122316) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 100060390408203) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 8412535051706494795828) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 1130534357749841932) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 8781532965983954173972) (lf 2007277) (lf 2007277))) (node (node (lf 1253401) (lf 117654187327499) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 954863183003811894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 995415378645057692) (lf 1130504672680280102) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3162407) (lf 765703199339659302) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 8633913979596758794264) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 1053967664244621384) (lf 12819325111) (lf 12819325111)) (node (lf 135805726941351) (lf 1130531063375659082) (lf 135805726941351) (lf 135805726941351)) (lf 3391829)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 10604478616) (lf 1053925882802733080) (lf 10604478616) (lf 10604478616)) (node (lf 15235342531) (lf 1053954471447314508) (lf 15235342531) (lf 15235342531)) (node (lf 1908967) (lf 8191029983444245594120) (lf 1908967) (lf 1908967))) (node (node (lf 614411) (lf 963856087935844363) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 8043618180232095678508) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 1103472077786349576) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 999876089398820876) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 981886982677020730) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 8486421107193269551156) (lf 3959840787) (lf 3959840787)) (node (lf 12618104422856248672278) (lf 1130494776001740822) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 7305739397988488773654) (lf 3293443) (lf 3293443))) (node (node (lf 1253513) (lf 128649974775819) (lf 1253513) (lf 1253513)) (node (lf 16711622837) (lf 1116992771602710582) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 134702522892336) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 1071950177184907306) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 8412526031313100505116) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 9150566962934502342742) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224444023324234498250) (lf 5534689831825006821388) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 918820095354028164) (lf 981879282806915079) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6862972516324592599178) (lf 954857687458938924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1103492968507588616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 8191029990041315360788) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 128649974579211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112755220) (lf 9150566944242804670516) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16711852185) (lf 1130494776270176282) (lf 16711852185) (lf 16711852185)) (node (lf 3162383) (lf 8191093043734633545754) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 126452293746699) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648939) (lf 8634058113476532584506) (lf 103916399648939) (lf 103916399648939)) (node (lf 1603338648727339076) (lf 1130514569493037112) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 999907975236206640) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 981870489130188828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 1026940570264436826) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826438324327) (lf 6272568601973985820684) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302663) (lf 963869285632622644) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 94566456492076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1103483073171226636) (lf 16040714439) (lf 16040714439)) (node (lf 8121147449) (lf 7010591491709087449108) (lf 8121147449) (lf 8121147449))) (node (node (lf 118207768879251) (lf 981901276059746388) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 8043618185729653817398) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245001371) (lf 1130504672546062372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 6789167521225479897124) (lf 3490073) (lf 3490073))) (node (node (lf 14832345243) (lf 810731502253277208) (lf 14832345243) (lf 14832345243)) (node (lf 1548445) (lf 112158642372680) (lf 1548445) (lf 1548445)) (node (lf 108203214782563847118798886) (lf 1130525565414785092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 8560289158177139441734) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 981868287690473483) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 8412526040109193527340) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385855918090) (lf 1035953267077333092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1958121) (lf 8191093036038052151308) (lf 1958121) (lf 1958121))) (node (node (lf 12013707411) (lf 100064618610742) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 819754096684089396) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1130494775867523092) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 6789095455934860443670) (lf 1941693) (lf 1941693))) (node (node (lf 31337759285257) (lf 117656804900950) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8634040096878999814198) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1130511269750145062) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 7010591501604692099110) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 83571340017688) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 1117021358502264904) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266394278) (lf 1103512765488545886) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 9150638986443679940632) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 981901273442500692) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 6789140484234552836104) (lf 16712016101) (lf 16712016101))) (node (node (lf 1663115) (lf 1116978477548142599) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 918828887084433452) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 1103475376321282056) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 8191183108030599725068) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 1053944576446644282) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 8412670159695316156468) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 1103483073842315286) (lf 14967038151) (lf 14967038151)) (node (lf 3514795) (lf 8781478923887937257494) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 136348770959456) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515673) (lf 1116994970222919738) (lf 1515673) (lf 1515673)) (node (lf 15772459235) (lf 138001863180336) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 8560118005998136262698) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 8486322014807327686684) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 1053959967663194198) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444022773874507946) (lf 6272559594774731063308) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 139275) (lf 1053936880133685292) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 8634040091381441675308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 1103509461182251016) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 738671705970737172) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 8456306699) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1053941275965521972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644751512) (lf 1130507970409906202) (lf 16644751512) (lf 16644751512)) (node (lf 3293455) (lf 765696602269892634) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 128652189614186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 1053944574500405306) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909316706469) (lf 1103512762938409016) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 8560145035292481929272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 85770363469852) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575865442438) (lf 1053962168028708954) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503516619794991923246) (lf 7305586270103599759372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 98965375418420) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8634112148975479734316) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130511268005314572) (lf 1728595) (lf 1728595)) (node (lf 16712016057) (lf 8191183112428646236180) (lf 16712016057) (lf 16712016057))) (node (node (lf 118208171532435) (lf 1026937269984591883) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642841255) (lf 9150422830154240180278) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 1130514568150859812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 8560054952304818077732) (lf 3277083) (lf 3277083))) (node (node (lf 12684861589) (lf 9150395792063801491480) (lf 12684861589) (lf 12684861589)) (node (lf 1564735) (lf 117654187327560) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 1130534361507938372) (lf 131407277777063) (lf 131407277777063)) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 1026904287253135384) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637733513) (lf 810742499382820908) (lf 15637733513) (lf 15637733513)) (node (lf 129206509478091) (lf 9150639029324633423974) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 8191102043237306908684) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 100064618856502) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 9150422829054728552500) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 1103483073708097556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523735103) (lf 8191093041535610290198) (lf 8523735103) (lf 8523735103))) (node (node (lf 10268893333) (lf 119856096346202) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 8634058111277509328950) (lf 66524279119897) (lf 66524279119897)) (node (lf 69825364451359) (lf 1130531060959739942) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 8191183122324250886182) (lf 3244331) (lf 3244331))) (node (node (lf 1564831) (lf 8412670144302153367576) (lf 1564831) (lf 1564831)) (node (lf 1548473) (lf 963882476886474828) (lf 1548473) (lf 1548473)) (node (lf 9076870067985174806694) (lf 6272523563778688778248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 963853889584152600) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1035940071327137868) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 6789068426640514777096) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9740205143287027277830) (lf 83571339624459) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166211170440) (lf 8412535047308448284716) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314768067) (lf 1130480481410842632) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 7453250294686092181516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190509587) (lf 918836587893719098) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369121227842879504) (lf 1026919677798449204) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804037) (lf 1130512368053829652) (lf 14832804037) (lf 14832804037)) (node (lf 991329) (lf 6789167513528898502678) (lf 991329) (lf 991329))) (node (node (lf 10268893321) (lf 119855828156506) (lf 10268893321) (lf 10268893321)) (node (lf 101717107974297) (lf 1116992771199860790) (lf 101717107974297) (lf 101717107974297)) (node (lf 1004422578034032798) (lf 1130507971483648042) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522861) (lf 8560172046994641551398) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 8486276978811053899804) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1117009263874277460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098538) (lf 7010591485112017682440) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 837764092583575559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 8412634126500250615852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 1130504670667014152) (lf 13758980237) (lf 13758980237)) (node (lf 9224480056518695862450) (lf 8191264172823892541452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190661) (lf 117656804573256) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824083) (lf 8043744285419708792884) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 1130511268676403222) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 8781532967083465801750) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 1117018060974129252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 954865382027067450) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 138003608223792) (lf 15504007331) (lf 15504007331)) (node (lf 3309881) (lf 8191264189316566958122) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 918820094346887196) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 1053959969005453398) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941733) (lf 7305577262904345001996) (lf 1941733) (lf 1941733))) (node (node (lf 385055) (lf 94567329153068) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 8486484153190006341676) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 1130485979237498892) (lf 1695943) (lf 1695943)) (node (lf 16712130791) (lf 8781397857995132813332) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 981896874993221643) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 1026919679543509044) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1130525562596212762) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 7453313352777456877594) (lf 3227927) (lf 3227927))) (node (node (lf 156132597514260) (lf 8486204919017992585240) (lf 156132597514260) (lf 156132597514260)) (node (lf 9224218816401005428890) (lf 8634112156672061128762) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041038983332) (lf 1130525565012131902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227975) (lf 8191246182614638837816) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 117656804573195) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 1116978477951549468) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 125352782102624) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 693631311650439180) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473609) (lf 1116991672963498036) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 819754093060210740) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1103503963892465676) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 7453367392674450538516) (lf 2056429) (lf 2056429))) (node (node (lf 7896026202252887867526) (lf 981902372551442443) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 100064014434358) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 134701314867238) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 8560118002699601379364) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 819738703521300504) (lf 121506572181645) (lf 121506572181645)) (node (lf 11732696719070832476190) (lf 126450683084872) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 131407143526567) (lf 1103512763877933126) (lf 131407143526567) (lf 131407143526567)) (lf 3490125)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 1302685) (lf 981868290106933272) (lf 1302685) (lf 1302685)) (node (lf 15235326147) (lf 8634103159368411021388) (lf 15235326147) (lf 15235326147)) (node (lf 136904835916005) (lf 8559955857719852957704) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 106507) (lf 85766739034123) (lf 106507) (lf 106507)) (node (lf 127555698213000) (lf 819749698637578284) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634058123378647646346) (lf 1130485978969063432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007251) (lf 828739301008605196) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 963872584167505978) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 7896125296833490157620) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1130488178931875862) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 828744798566744086) (lf 3227907) (lf 3227907))) (node (node (lf 1253525) (lf 125351037239307) (lf 1253525) (lf 1253525)) (node (lf 12416639129) (lf 1035927978309894198) (lf 12416639129) (lf 12416639129)) (node (lf 1004422578034032798) (lf 1130525563669954602) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309873) (lf 891806189405732906) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 7822230220953321111580) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1053958869493825620) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411962027) (lf 8191183105831576469512) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 954857684640038923) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 918828890439909420) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758931085) (lf 1130511267736879112) (lf 13758931085) (lf 13758931085)) (node (lf 2007221) (lf 6789077440436839301140) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670533) (lf 6443040779) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 963869284760207412) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711868629) (lf 1130531059885998102) (lf 16711868629) (lf 16711868629)) (node (lf 3195149) (lf 8191264178321450680342) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1117019160485757030) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 8486466146488078221370) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 1103489673193881656) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 1044936275599491120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 9150539909450900865052) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 1053962166686449754) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 918833285130780683) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 1026915279752134700) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1130496974353940492) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 828743699055116308) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 1053954470104891403) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307680279) (lf 1053941277307781172) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287405265141786) (lf 1130496975964553252) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375385) (lf 6789149506826970382372) (lf 3375385) (lf 3375385))) (node (node (lf 10537361557) (lf 8486276976612030644248) (lf 10537361557) (lf 10537361557)) (node (lf 12685107357) (lf 1116994970625966138) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 1130512371275055172) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408201) (lf 8560199078488010473528) (lf 3408201) (lf 3408201)))) (node (node (node (lf 319495) (lf 954846689523597323) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 7822230229749414133804) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 128651317035104) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994831) (lf 7010501415318493364236) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 954863182198259723) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 8486322028001467220020) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 1130485979774369812) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 8191246162823429537812) (lf 2007261) (lf 2007261))) (node (node (lf 13745439023113) (lf 117657073090646) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1103486373450989606) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 6789167522324991524902) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 981868287690866712) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 125352782102600) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1130534361910591562) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1116976278525444120) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1117004866230616140) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 6789095448238279049224) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155211) (lf 963856091493089308) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 8486340038001930223660) (lf 32438613270563) (lf 32438613270563)) (node (lf 182524098199620) (lf 1130493675550572552) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023635) (lf 7231952416195958210572) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840614172431630340) (lf 102263910301754) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 9150503893848021368884) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 1130496975025029142) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 7453313350578433622038) (lf 3318163) (lf 3318163))) (node (node (lf 1515673) (lf 128652189450336) (lf 1515673) (lf 1515673)) (node (lf 12416622745) (lf 981886979388538938) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 138001057775664) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 7231952432688632627242) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 8486313007608072929308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 981902374967394390) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234498218) (lf 5682263784414951669772) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 918828891447050372) (lf 94567328907308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8633859947400709554314) (lf 963864884700430380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1130514566271811592) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7231817312605183361044) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 136348502523976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 981883683269722164) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644751572) (lf 1130496975293464602) (lf 16644751572) (lf 16644751572)) (node (lf 3211535) (lf 6272640667264605274138) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 1117021359777448042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399648923) (lf 981886981804605498) (lf 103916399648923) (lf 103916399648923)) (node (lf 1603338648727339044) (lf 1103503966845255736) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 7305766438277950718008) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1026906483659112476) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 8634112174264247173210) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076833871) (lf 675616913140924428) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433735) (lf 981883683873701940) (lf 1433735) (lf 1433735)) (node (lf 1062952877763674252) (lf 8486529189186280128556) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040845519) (lf 1130504670935449612) (lf 16040845519) (lf 16040845519)) (node (lf 8121032761) (lf 7231952420594004721684) (lf 8121032761) (lf 8121032761))) (node (node (lf 100615985504407) (lf 981901273039798283) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 837769592691966006) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 1130507971080994852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 7010528450110397169700) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 8412526029114077249560) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058221) (lf 116554675683400) (lf 12685058221) (lf 12685058221)) (node (lf 128108608643271) (lf 1103509465208782916) (lf 128108608643271) (lf 128108608643271)) (lf 3195211))) (node (node (node (lf 1368199) (lf 83571944194072) (lf 1368199) (lf 1368199)) (node (lf 15637733541) (lf 8486313016404165951532) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385788735498) (lf 9150639028225121796196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941737) (lf 6272640659568023879692) (lf 1941737) (lf 1941737))) (node (node (lf 14161191059) (lf 100062001020939) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 7896044232040197341236) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1130496974890811412) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 8191048005539336503318) (lf 1810621) (lf 1810621))) (node (node (lf 1261038683667218452) (lf 117656200593419) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339772813337) (lf 963870384271835190) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825498701903) (lf 1130512369261789222) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 7231952430489609371686) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 918817893310365720) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 136347898544200) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8781695141208057757862) (lf 1130534363252768862) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1053925884144992280) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 981901275455766612) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040041) (lf 6789149491433807593480) (lf 2040041) (lf 2040041))) (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 1026915279751938092) (lf 58827831861283) (lf 58827831861283)) (node (lf 182524098150412) (lf 1130496974085505032) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056371) (lf 8560117989505461846028) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 1053944576715079738) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 8486457135990288580660) (lf 12550856883) (lf 12550856883)) (node (lf 16577716439) (lf 1130504671606538262) (lf 16577716439) (lf 16577716439)) (node (lf 3383707) (lf 7453340372176197894166) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 9060728928) (lf 50031738707987) (lf 50031738707987)) (node (lf 2039993) (lf 102263037689914) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 134703462531120) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 8781478934883053535274) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 9150404801462079504412) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 1117010363385905238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941739) (lf 666609713886167052) (lf 1941739) (lf 1941739))) (node (node (lf 253969) (lf 1116987274648551468) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 9150548925446248644652) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1103512759717183496) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 6789140490831622602772) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309060) (lf 9329164360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 1116991671688233012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644735128) (lf 1103489671180615706) (lf 16644735128) (lf 16644735128)) (node (lf 3326223) (lf 7010528444612839030810) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 136348502573176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1116994970223116346) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474179749) (lf 1130534360702631992) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 7305793459875714990136) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 1026906485403975708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466157489704943750) (lf 1117012562812010586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503584176538449985582) (lf 7453160222693544607756) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695919) (lf 1026919677798285323) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1035922480751755308) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1103490769752735756) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 8560117993903508357140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 118209782145171) (lf 1117009265149542484) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 837769594705231926) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 1103503965503078436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 8781415881189735350308) (lf 3293467) (lf 3293467))) (node (node (lf 14832345237) (lf 810731504266543128) (lf 14832345237) (lf 14832345237)) (node (lf 34638576148527) (lf 117656200593480) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288199) (lf 1130514570432561222) (lf 135805324288199) (lf 135805324288199)) (lf 3342667))) (node (node (node (lf 9739988966106397196292) (lf 1035911486239457304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416491657) (lf 819749695013699628) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 1053968765098475622) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 765688905688498188) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 100064014286859) (lf 12013756563) (lf 12013756563)) (node (lf 1071961176664260774) (lf 837768495193604148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 186922681532436) (lf 1130504671472320532) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523604031) (lf 6789149499130388987926) (lf 8523604031) (lf 8523604031))) (node (node (lf 10268893333) (lf 1026940568519524363) (lf 10268893333) (lf 10268893333)) (node (lf 1405154423445291032) (lf 981884782781349942) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 105785658223678075989245982) (lf 1130534359494672422) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 8560118003799113007142) (lf 3309867) (lf 3309867))) (node (node (lf 1826975) (lf 8486457120597125791768) (lf 1826975) (lf 1826975)) (node (lf 12752224440) (lf 963882478899740748) (lf 12752224440) (lf 12752224440)) (node (lf 1908841) (lf 630578717843881992) (lf 1908841) (lf 1908841)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 963853891597418520) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1053954470105055308) (lf 13356277955) (lf 13356277955)) (node (lf 1621361843598311524) (lf 7010429355525432049672) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10268778629) (lf 83572212875288) (lf 10268778629) (lf 10268778629)) (node (lf 127555698213028) (lf 8486322023603420708908) (lf 127555698213028) (lf 127555698213028)) (node (lf 8043708269824413548682) (lf 1103463281693196296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 8191120057635816423436) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 954865381221548043) (lf 29139004497941) (lf 29139004497941)) (node (lf 167129056133136) (lf 1116991671688036404) (lf 167129056133136) (lf 167129056133136)) (node (lf 14832803989) (lf 1130514567077117972) (lf 14832803989) (lf 14832803989)) (node (lf 3187075) (lf 7305676347593705472022) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 119855223881739) (lf 12416393367) (lf 12416393367)) (node (lf 1515703) (lf 100064014630966) (lf 1515703) (lf 1515703)) (node (lf 122610177982622) (lf 1130511270018580522) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178801) (lf 8191246172719034187814) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 116556689047636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630361895557480490) (lf 7231952413996934955016) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017453136398098442) (lf 837764092583575563) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816082665643) (lf 8486421102795223040044) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 1103486371437723656) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 8781559983183671934988) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235077) (lf 117657073008712) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 963869282746941492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976533143) (lf 1130512368188047382) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 7453376400973216923670) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 1117018061242564708) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 9150539925943575281722) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442819) (lf 138004279394352) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 882806686598234160) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 954848889352650780) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 1117010363788755030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941709) (lf 7453151215494289850380) (lf 1941709) (lf 1941709))) (node (node (lf 647199) (lf 819754091852234763) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 8634058105779951190060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1827023) (lf 1130488178260787212) (lf 1827023) (lf 1827023)) (node (lf 16712130775) (lf 765693303735009300) (lf 16712130775) (lf 16712130775))) (node (node (lf 84022336846697872777953286) (lf 112156629106699) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 8634112153373526245428) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224275482) (lf 1130531060154433562) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 8191183115727181119514) (lf 3277079) (lf 3277079))) (node (node (lf 156132597514252) (lf 9150287705672744402968) (lf 156132597514252) (lf 156132597514252)) (node (lf 1548475) (lf 9150620990736868098106) (lf 1548475) (lf 1548475)) (node (lf 1892455) (lf 1130531062570352702) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 8560181064089500958776) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 702645106632753163) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 6715425585324827770924) (lf 12282355879) (lf 12282355879)) (node (lf 1477237857281687620) (lf 1117019159478976608) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040943791) (lf 8191048000041778364428) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 98964502642699) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 7896026217641687826484) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 8191237155624174780436) (lf 2056413) (lf 2056413))) (node (node (lf 7896026205551489900678) (lf 981902375839809622) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 918834385984782390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 137999849750566) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 7305793448880598712356) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 8043618169236979400728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719070564040734) (lf 136347495694408) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 127008828350631) (lf 1130534361642156102) (lf 127008828350631) (lf 127008828350631)) (lf 3539277)))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 1302681) (lf 1026904284635856920) (lf 1302681) (lf 1302681)) (node (lf 13624729795) (lf 1026932873683042380) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 6789077433839769534472) (lf 15638257893) (lf 15638257893))) (node (node (lf 221195) (lf 918820090991050763) (lf 221195) (lf 221195)) (node (lf 127555698196616) (lf 837764093523214380) (lf 127555698196616) (lf 127555698196616)) (node (lf 8634058124478159274122) (lf 1103466580228128776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 855760899175481356) (lf 2007219) (lf 2007219))) (node (node (lf 46731190509573) (lf 981886982408585274) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959873587) (lf 918833286473154612) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1130493676490096662) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7010591492808599076886) (lf 3252619) (lf 3252619))) (node (node (lf 12416393365) (lf 126452897726560) (lf 12416393365) (lf 12416393365)) (node (lf 1515701) (lf 9150639002936354357302) (lf 1515701) (lf 1515701)) (node (lf 23623114846) (lf 1130531061228175402) (lf 23623114846) (lf 23623114846)) (node (lf 3375413) (lf 909820588183650346) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 7896017197248293535772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1117009264277127252) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411765419) (lf 8560117987306438590472) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552966797) (lf 963864884028997639) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 954857685445673004) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738445) (lf 1103490769484300296) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 7010438369321756573716) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 125351037042699) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 981883681256456244) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430150809) (lf 1130534358420930582) (lf 14430150809) (lf 14430150809)) (node (lf 3244301) (lf 6272631660065350516762) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 1117019160754192486) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 963872583295090746) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139264581) (lf 1103490772705525816) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522875) (lf 1071957873766367280) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 954848891365916700) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1117012562409160794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 6051207673089068548108) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 954862082686615563) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 1053936877919010860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 134699570036748) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 882786895388868628) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 963886874261880843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1116991672091082804) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 137999715532836) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408153) (lf 8191102056431446442020) (lf 3408153) (lf 3408153))) (node (node (lf 10537361549) (lf 8633850929201975492632) (lf 10537361549) (lf 10537361549)) (node (lf 1548469) (lf 1035940071326974024) (lf 1548469) (lf 1548469)) (node (lf 61029808136231) (lf 1130514570298343492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 8781650079365475319864) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 963853888912556043) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 7896017206044386557996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 136347898544224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 7305649320498383061004) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 981884780365135883) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 8633895980591412068404) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1130488178797658132) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 8560181044298291658772) (lf 2007229) (lf 2007229))) (node (node (lf 31337759301653) (lf 1035945568885194763) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 954863185017077814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1130507971215212582) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 7453250308979743342630) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 83569326751768) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 1053968763756265544) (lf 12819325087) (lf 12819325087)) (node (lf 135805189808295) (lf 1103509466953613406) (lf 135805189808295) (lf 135805189808295)) (lf 3473749)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 83571340214296) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 963886874932985940) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 6272631650169745866760) (lf 16712016101) (lf 16712016101))) (node (node (lf 1269899) (lf 981870486713761803) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 8633913990591875072044) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1103473177297993736) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 7305739392490930634764) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 1026922976333217803) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 918833288486420532) (lf 12550840499) (lf 12550840499)) (node (lf 14967038163) (lf 134700241125398) (lf 14967038163) (lf 14967038163)) (node (lf 3350935) (lf 8191183113528157863958) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 136348502524000) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 102261024423994) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 138001460478000) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7305739408983605051434) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 9150395794262824747036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276964839618) (lf 1026938369496318038) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9224444023324234301610) (lf 6051198665889813790732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707914) (lf 1035922481624170540) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8633913991695816810634) (lf 8412679162496524402732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 1103503963624030216) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 8191048004439824875540) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 136348770959432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1026919677798645812) (lf 103916265447573) (lf 103916265447573)) (node (lf 14363033752) (lf 137999044444186) (lf 14363033752) (lf 14363033752)) (node (lf 3244303) (lf 6789149501329412243482) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 128651921178730) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399583387) (lf 1026922976333529146) (lf 103916399583387) (lf 103916399583387)) (node (lf 1603336999258325028) (lf 1130525564609478712) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 7453340390867895566392) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 1053928081825988636) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177349128326) (lf 1035947769519194202) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833839) (lf 6789077436038792790028) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695879) (lf 981883680853491723) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695949) (lf 1130507969470382092) (lf 1695949) (lf 1695949)) (node (lf 1693419988264484920) (lf 7305739396888977145876) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 118209782161559) (lf 116557293027412) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 8486340043499488362550) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 1103489671851704356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 7305676355290286866468) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 8486313005409049673752) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058205) (lf 116556688949320) (lf 12685058205) (lf 12685058205)) (node (lf 128108608643239) (lf 1130531062973005892) (lf 128108608643239) (lf 128108608643239)) (lf 3244363))) (node (node (node (lf 1630343) (lf 83569326358539) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 8633886968994110799916) (lf 12416508041) (lf 12416508041)) (node (lf 113813212455107) (lf 1053967665586847844) (lf 113813212455107) (lf 113813212455107)) (node (lf 15973843176) (lf 6789149493632830849036) (lf 15973843176) (lf 15973843176))) (node (node (lf 10403111059) (lf 100064887046198) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 837768493180338228) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647172) (lf 134700106907668) (lf 186922681647172) (lf 186922681647172)) (node (lf 1126034063100707004) (lf 6272631657866327261206) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1261038683667218440) (lf 117657073336406) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 66524279136309) (lf 981884780768084022) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 1130514568285077542) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 7305739406784581795878) (lf 3162411) (lf 3162411))) (node (node (lf 1302683) (lf 918817895323631640) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 954875277631717452) (lf 1564861) (lf 1564861)) (node (lf 9076843046387410583718) (lf 5460866824533992112136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 1116976278928293912) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1026937269984690260) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 765686706665242632) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 85770362912779) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 1116987273641525292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980293) (lf 134699301601288) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 8781478918390379118604) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1116994971498381370) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 8634031088580233429044) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 1103486372377247766) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 8191210135125922136086) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 8456503307) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 7822338323837052616762) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 138001997414448) (lf 15369789603) (lf 15369789603)) (node (lf 3506487) (lf 7453340383171314171946) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 837755299040804892) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 117656200675414) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726117) (lf 6789068428839538032652) (lf 15906726117) (lf 15906726117))) (node (node (lf 385041) (lf 1116987274916986924) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 963864886713696300) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130534357481406472) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7305649324896429572116) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 954875276826345483) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 98964503003188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1130511268944838682) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 7231889373497756303386) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 136347898544139) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 102263037886522) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074085041039229124) (lf 1130511271360757822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342661) (lf 8560172056890246201400) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1035913684658733084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 1035953265466703968) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 8191029985643268849676) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927837191354269830) (lf 1026919680415924276) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 3288719399) (lf 1053936879261270060) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 8781478922788425629716) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 116556688949259) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 918834384642572342) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 1130525563267301412) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 855774093315014692) (lf 3440925) (lf 3440925))) (node (node (lf 12684861581) (lf 819738701508034584) (lf 12684861581) (lf 12684861581)) (node (lf 34638576148511) (lf 119853210615880) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805324288167) (lf 1130525565549002822) (lf 135805324288167) (lf 135805324288167)) (lf 3375437))) (node (node (node (lf 79791760533807327459983364) (lf 1116976279532273688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880997) (lf 7896026213243641315372) (lf 15637880997) (lf 15637880997)) (node (lf 129206375243971) (lf 1117019159881777254) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 6789167508031340363788) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 100064887291958) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 918833285130944564) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916741) (lf 1130507970007253012) (lf 14295916741) (lf 14295916741)) (node (lf 69826438225983) (lf 7231871356900223533078) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893321) (lf 1035947770391609434) (lf 10268893321) (lf 10268893321)) (node (lf 1405189058262908952) (lf 1026920777310273590) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 122610245099727) (lf 134701583302698) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375405) (lf 8781478932684030279718) (lf 3375405) (lf 3375405))) (node (node (lf 10671579287) (lf 9150539907251877609496) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 981896875395989580) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 6789032397843495747592) (lf 66527500755045) (lf 66527500755045)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 981868288093667352) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1117004865827766348) (lf 13624713411) (lf 13624713411)) (node (lf 1621353597059760200) (lf 7231790284410349322248) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83572078723204) (lf 810733698323546123) (lf 83572078723204) (lf 83572078723204)) (node (lf 127554490237064) (lf 8633895976193365557292) (lf 127554490237064) (lf 127554490237064)) (node (lf 8634004080183119200394) (lf 1130484879457419272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056437) (lf 8560054939110678544396) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 954865384912748602) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 98964502806580) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 1130525562193559572) (lf 14295802005) (lf 14295802005)) (node (lf 3195139) (lf 7453250300183650320406) (lf 3195139) (lf 3195139))) (node (node (lf 10268876937) (lf 119856096591962) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 1026920779055136822) (lf 12416639129) (lf 12416639129)) (node (lf 122610177917086) (lf 1130512369530224682) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211569) (lf 828755793683021866) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 774704906270769180) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1026937271729553492) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355938164155175485482) (lf 7305739390291907379208) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000834017453136196747268) (lf 837764098019508268) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431523) (lf 8633995055385167888428) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832738501) (lf 1130507969201946632) (lf 14832738501) (lf 14832738501)) (node (lf 2007269) (lf 6272568606372032331796) (lf 2007269) (lf 2007269))) (node (node (lf 117110136316053) (lf 119852807815179) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 8486466143189543338036) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130514567211335702) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 8191246163922941165590) (lf 3326217) (lf 3326217))) (node (node (lf 120407194837147) (lf 125352782102539) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 8043744288718243676218) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442787) (lf 138004682096688) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 891813885987192880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 8412670146501176623132) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1026940568519573594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 8191020978444014092300) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 837768496066019380) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 9150566939844758159404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1958095) (lf 1130493675819008012) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 6789167512429386874900) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517438318590189256710) (lf 112159514951756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 1035926878798266420) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224209946) (lf 1130534358689366042) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 8560117997202043240474) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 702645113209454616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 9150639005135377612858) (lf 12685107381) (lf 12685107381)) (node (lf 61029942616135) (lf 1130534361105285182) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 8781541992974418231352) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 837753097467133963) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 810742495758942252) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 126452293746784) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8559982881516640485388) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 819754094670823476) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1130531059214909452) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 8560172037099036901396) (lf 2056381) (lf 2056381))) (node (node (lf 7896026205551422750854) (lf 117656804655190) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 918834387998048310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 1103483074916057126) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 8191246171619522560036) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 837753100017549336) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 8456503368) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805726941383) (lf 1130525565817438282) (lf 135805726941383) (lf 135805726941383)) (lf 3375445)))) (node (node (node (node (lf 286731) (lf 3490145) (lf 286731) (lf 286731)) (node (lf 1286297) (lf 1035911484024815640) (lf 1286297) (lf 1286297)) (node (lf 14161600707) (lf 9150621000632472748108) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 7010438362724686807048) (lf 16712016103) (lf 16712016103))) (node (node (lf 352267) (lf 954848888546885643) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 7896044227642150830124) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 891789696731316236) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 981886979388424203) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 8412634130898297126964) (lf 3959840803) (lf 3959840803)) (node (lf 12618104422856248672326) (lf 1103473178237517846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3285391) (lf 7231952421693516349462) (lf 3285391) (lf 3285391))) (node (node (lf 12416393353) (lf 126450683084811) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 1053942376819408950) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 1044928579018031146) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3539307) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 810733701276532764) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 981902372954128470) (lf 117111747289221) (lf 117111747289221)) (node (lf 129207851638955) (lf 8781478916191355863048) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 774704907278172292) (lf 963864887586111532) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129205167022243) (lf 9150539918246993887276) (lf 129205167022243) (lf 129205167022243)) (node (lf 15906480269) (lf 1130512367248523272) (lf 15906480269) (lf 15906480269)) (node (lf 8523817079) (lf 7231799298206673846292) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 126452897726536) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 8634058110177997701172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711868569) (lf 1130493676758532122) (lf 16711868569) (lf 16711868569)) (node (lf 3293453) (lf 738675004505620506) (lf 3293453) (lf 3293453))) (node (node (lf 120409073901723) (lf 126452897923174) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 981886979791339578) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 1130512370469748792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 1044942872669356080) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 981870487116922908) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044291) (lf 119855223930970) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 6124994649384040972300) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 963869282075574283) (lf 1695883) (lf 1695883)) (node (lf 1062952877763674276) (lf 1116987273641721900) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14966972615) (lf 137998104920076) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 891794094777827348) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 963886877818667092) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 7896044233139708969014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1103483074781839396) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 765702099828031524) (lf 3424537) (lf 3424537))) (node (node (lf 12684861595) (lf 9150359763266782461976) (lf 12684861595) (lf 12684861595)) (node (lf 1548461) (lf 1117004865827602504) (lf 1548461) (lf 1548461)) (node (lf 108203214782563847118798918) (lf 1103503967650562116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490121) (lf 8191264200311683235902) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 963853892469833752) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 810742497369554988) (lf 12416508069) (lf 12416508069)) (node (lf 99740291179273090748661770) (lf 9150621013826612281444) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958125) (lf 7453223273088327909388) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150404814656219037748) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130493676355878932) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 6272586621870053474326) (lf 1941725) (lf 1941725))) (node (node (lf 31337759301641) (lf 1117010364661170262) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 963870382258569270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1103489671985922086) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 828753594659766310) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 1116976278525247512) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 126452293746760) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394310) (lf 1130531064717836382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1026904286380720152) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 963886876946251860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908965) (lf 738665108900970504) (lf 1908965) (lf 1908965))) (node (node (lf 1400971) (lf 85768349646859) (lf 1400971) (lf 1400971)) (node (lf 32438747488291) (lf 837764097147093036) (lf 32438747488291) (lf 32438747488291)) (node (lf 182524098199564) (lf 1130494775062216712) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056419) (lf 7453313345080875483148) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235091) (lf 1035930178205564986) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 954862083492184116) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 137998776008726) (lf 14430134423) (lf 14430134423)) (node (lf 3416479) (lf 8560117995003019984918) (lf 3416479) (lf 3416479))) (node (node (lf 50031738724379) (lf 136347495694347) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280857) (lf 1035930175722291258) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504023779) (lf 134703328297008) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 8191183124523274141738) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 810733703289798684) (lf 11611185315) (lf 11611185315)) (node (lf 954875284410613892) (lf 1035945568885276758) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224435015574619766954) (lf 6124985642184786214924) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046286980775231620) (lf 1053936877918584843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 8486466138791496826924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 1130525561388253192) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 6272631656766815633428) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230218758660702340) (lf 9060728904) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1035926877187604532) (lf 101716973625493) (lf 101716973625493)) (node (lf 136353804877976) (lf 1130504671874973722) (lf 136353804877976) (lf 136353804877976)) (node (lf 3260687) (lf 8191102050933888303130) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 128651317035019) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 1035930175722487866) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727093284) (lf 1103509464403476536) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 8191210153817619808312) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1116978477548699676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575395639430) (lf 9150639022727563657306) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324303) (lf 7231799293808627335180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433759) (lf 98965106982964) (lf 1433759) (lf 1433759)) (node (lf 1062952877763625100) (lf 1026915281496997932) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1687756) (lf 1103489670241091596) (lf 1687756) (lf 1687756)) (node (lf 16712130793) (lf 7453313349478921994260) (lf 16712130793) (lf 16712130793))) (node (node (lf 100615985488019) (lf 116557561462868) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 8633913996089433210934) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029609626) (lf 1103490771363348516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 7453250307880231714852) (lf 3244315) (lf 3244315))) (node (node (lf 10537312397) (lf 8633886957998994522136) (lf 10537312397) (lf 10537312397)) (node (lf 12684992669) (lf 981902372551442504) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777095) (lf 1103512763743715396) (lf 131407277777095) (lf 131407277777095)) (lf 3260747))) (node (node (node (lf 1122313) (lf 83572212629528) (lf 1122313) (lf 1122313)) (node (lf 15637880999) (lf 9150395803058917769260) (lf 15637880999) (lf 15637880999)) (node (lf 120410416455883) (lf 1117018060370149476) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 7231871351402665394188) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1053942377423388726) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8486340042399976734772) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647124) (lf 137998641790996) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523735135) (lf 738672805482364950) (lf 8523735135) (lf 8523735135))) (node (node (lf 1261038683667202056) (lf 119853210615819) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 66524279136281) (lf 8486484158687564480566) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364451407) (lf 1130525563401519142) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 7453313359374526644262) (lf 3195179) (lf 3195179))) (node (node (lf 1302679) (lf 954846690329395224) (lf 1302679) (lf 1302679)) (node (lf 1564857) (lf 954875279644983372) (lf 1564857) (lf 1564857)) (node (lf 9076870068535266164902) (lf 6051162634893771505672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 774704902646890524) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1035944469373648980) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 6789167505832317108232) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 85771236130844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 94566456295468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738507) (lf 137997836484616) (lf 14832738507) (lf 14832738507)) (node (lf 1859763) (lf 8191237151226128269324) (lf 1859763) (lf 1859763))) (node (node (lf 99516339658901) (lf 102263037575179) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 9150539922645040398388) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 1130507970141470742) (lf 14430036119) (lf 14430036119)) (node (lf 3211529) (lf 8191237156723686408214) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 9329164384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 918836585008037946) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 138002265882672) (lf 15772475619) (lf 15772475619)) (node (lf 3178809) (lf 8781505956480817807402) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 9150422815860589019164) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1026938371241181270) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 7010429357724455305228) (lf 15906726093) (lf 15906726093))) (node (node (lf 647185) (lf 94566456066055) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 981879283209945132) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 6789149498030877360148) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 963882476215304203) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 8486529193584326639668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 136348771008632) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 8634103149472806371386) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229092) (lf 1130512370872401982) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162439) (lf 8781532985775163473976) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 83571943604235) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9150638988642703196188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1053967664244621408) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361574202983892762670) (lf 6051225687487578062860) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1140957193) (lf 1053941275965161483) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 1116987274044571692) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1103492968776024076) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 7231979442191768993812) (lf 2056411) (lf 2056411))) (node (node (lf 6715326495144419672198) (lf 116557561708628) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 100062001168438) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 1130534359360454692) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 891802890870849572) (lf 3490077) (lf 3490077))) (node (node (lf 14832345229) (lf 8412535036313332006936) (lf 14832345229) (lf 14832345229)) (node (lf 69823216705591) (lf 119855223881800) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 1103509465343000646) (lf 128108608413863) (lf 128108608413863)) (lf 3440973))) (node (node (node (lf 9740205138888510980100) (lf 1116976279800709144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637717129) (lf 8043600165833586163756) (lf 15637717129) (lf 15637717129)) (node (lf 129207314784459) (lf 1117021358905032810) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 7010528436916257636364) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 102259413696523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 167129056133164) (lf 954862082686779444) (lf 167129056133164) (lf 167129056133164)) (node (lf 14295916693) (lf 1103489670777962516) (lf 14295916693) (lf 14295916693)) (node (lf 1040505) (lf 7453232285785140805654) (lf 1040505) (lf 1040505))) (node (node (lf 12416393367) (lf 1053962166686400523) (lf 12416393367) (lf 12416393367)) (node (lf 1405189058262892568) (lf 1035927976699232310) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 122610245099679) (lf 138000118186026) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440941) (lf 7453340380972290916390) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 954846692342661144) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 981896877409255500) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 8190984947447971807240) (lf 57731273498697) (lf 57731273498697)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p34515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f407180670592363c16d808f01260aec1f783f7215e433406e870509661da4844909303d235ec1af8d2ca19f073485950cd81c6431a865d0bd0466369c8648cbd01c6019c1648d8f05b60aec370908107e60fdc17a8dbb1af6086417e87850f121c1438687690e42095c1a48d2d2196057c0768d09007e05c403d50cb80ce05a40bc807b007e3422864c6e32171431e3c282fca04f0d0c17e902704ad431642b8768a17b42dc11950bb90b21d5285bc6e70dc61b8436e82d305ae025c17890b5843a0ae2119d0a51b1e369c11982bf19d2024c15e8d5f00b60fdc6dd80af03ae34240e68d47216e06f485a50b78dc605c485d50b5846642946c78da7057e33a404982bd1abe016c05781d71a120b6c04786df01d242f485a8d2d00d207a485b81450e861c3439a80c92187420c84850b5846642946c78da7057e33a404982bd1abe016c05780b3216a128c6f5853f1be6147436f8580a183215c3df50b59b4e0afc67490b5094637aa85fc0c90eaa216439950b59b4e0afc67481d71a1203a404790b48017067c3aa87590e121c3c39987d70192002c23650b5891e1b7c7f984ab1be6376484181ed216942f611990a51b1e1b8c6d382bd01c6357c85dccbd217309fc33a50b783f20fdc6dd86e106860d241f982f51af542d6200819f08da1d6441b87d6a1671b8436f90b1812a06da857c69b0d1e01c4039836b210142b6382871d00f542ae0ff9078a15303b40af50a78e8a20dc3b7508d81c641fe0a2807b11831cfc458c8570e390a6642c873c846742946c786df0dc208cc54886dd158a0a64458908d011e369c7f98df32106422407080e319d232f445fc051200908ce84690a51b1e023c36f8233118222fc17a83ef1af62a2c7f983f71be636ec83f83491a59428e42e883e91831b7c36e86990d1e081c10181ff1be634b46a3853f1bd640bc8538de4917f42946c7823303f242946c786e1152e1b7456e8299117e023c8468da71186230436f86990d1e3fcc6f980dd2106130c8448de5214634b4853c5290a1a2af2852c6e10dba425604b909484671b7c848808f046607e484686e1210641fc1f9834306be35ec035821905c6095c3b6870d0e6a0324851c0711b4e03840718ce9197a4286028909b82fa021a83fd0830dbe1b7406680db05b20bd48458d7b1b4e351c03590890a7e038483f8deaa12f128c244507f8912128c6744233846637cc809c6df1fe51d8e04c9012846734b403481f9211a41fc37386e10dbe1a6c34390830aea426c048853f1a8e02540dd9097003e00cc07280ef1b1e342485083f306860e140a68dbb06761cfc12887051abe1d8c10b8329009608ca850c0950dbe1b840db908d05b2369c84480e1039a33a284fc7470432095c84ec7130ee1426e2b785750ad61b7c36e86990d1e37ac8178529156542663b880c90e261ce2845c6e10dbe422a84bc6e10dba425617882b4a1233fcc6f9508d83ce4244067908d098a37ca849c21904ad42460f386df2122351c0f481ed1a5a37cc28e858aa123079c36f8095211a423e2c38df2a11b1b8436f81f103da34b46a3908b81ea06ea844c2fd01921e14843c8570e61421602c80aea1071b7c36e84bb096e37948178deaa1031b8406880d307e541fe30b907d8dc619d283dc249205941e637086df20ef02540dd50758dc61b741f7867520cb131c3364227a0ca1e92112c225044e1a8a839c15506d541c60cb81c2a0df0cb4427878f90b61e3a835c6ab20d541b635e84430a1d41ae189833aa0d3405c01c50678796047c833479990ba1e62833c6a5062a0e5c19d506590ba1e32831c6a9062a049c19d506189ba13da82fc55f0de90d3e0a1834e9087210c341505d8eba1fae42887eaa0b7050c38bc5450ffa1c5c3fa85108ea31a943a847fb95961c0456b47518c361b6a38cc7190ea11c6e38d87fb0a85416640188110f55415e3f3905590ba1fea829c6830ffe214442150518fce1fce42e87f2a09f1b841df83c106420aca826c32d20971e5438c87ef09ed412619690478eba1e464288790a08b00cc01a85a8a0871b040a185109fc71a5c3448fe2a0830f4437a503f85e20ac281ec2ef056540ee26d84f4a073007c01a8436a06f0efc8128097043a0bc415950358de640ce10881f907f540c619980f102613fee2068ffaa05f0264264840d091940b6355838d079a0ce2815c17901da04c2814c301204f1da442b878487871b841e483c2a04b1b841e147af90ae1eba811c3cf0de9408606c8210a03f01d422a86c908a540760378187010d406e3e285db906e1d122e9c5d30bb61a8a80cc0cf01aa00e280bc21f04421a8a80ac0750992114a809c4cb091940463628580a01f1b64806c1930a75402e26980dca01307ec2c1500783ee05f4108500580de400e0c88086a00314f47f98ff89fff062c29d4ffd8dba1b845e44ffb813213242424ff9996614fc65b4ff78d5609242e14feb8132101c7f54ff58986161603a840508a916062c280d90b013fce0fd8ff1898a161a7f7c06f098611527f6c06f010d3fae24e84c109093fa62618452847f093c11f80389fcf193434c868b0ace0f5c37a4fe58d321a2c7f1c3d11fc3159c37a4fdf85e60ad27eec2230561205642d88149fb711a42a44fd98bd63f5a273c4e509ce00e27ebc22305de09b27eac56d09be150a7e9c44308c9) (ReplayFast.packedGroup 6 0x514894c169010d44963719123850219d25e1c4030a1a11324e5c1f91186024c23a8d65046644a48958d7f1786034c06d912313964492891c21922360bac03586df0dba422c69a912d04b217142e68d9d205e448c6cf80c90c3e1ccc38487d32242368c29f847307fa1152890c6df224144b68458d3522360bac035876d0e1a1cd406481ed220a368a5e1c4751aca08cc461912b1afe0864049912922360bac03586e10dbe1b7434d86970d1e0fcc1c28343215e0dac12b80dd21161db469a870d0e6a03240f68da3099e132c2fc8d9d1b3e173430f8bc30332314a895c0930dc21b7434d868f05e20ad416483f305720e14010802906d6426c14151298dc21b74046808f1a6a35fc83c82f1224f00cc15c51259a2e446c175806b01921cd4386876d21c6444e03586e10dba095c84982131afe0bc415c50e3869242061fb8d929397433c87148c38466446c23a8d6505d601ac37086df216e333c852808b1afe230c4e5908103f203241f980db2226345c0f885871b45444e36f9112a2471b7c8458d3503da368c890c5250b154206840821901160bac03586df0dba1cc439987350e0a1c24386871d0eee1db484982590b9217346d28d9d205e367c30f829f0582353413e827f1b26327c1a481f9007a01ec68b8169223f147c0b249cb918642dc8528d7f199e11d46b2823301be327c1fb911d13962a9e02a90049397364c66786e70d361a1c19c8d4d05822a9c6ce85cd150a29cc1a483731a2e05f44e54aa7999e1b9437186df0dba40bc7fa8d9f1b3212c430f8491154d447634b868f222f18442f848c388ea08cc0fc8d65216e42946bf821905d601ac1a182570eda1c3439a876b0e121f4c34d868f1186445c45a511b8dbe1b7425c84bd2233367c8178d9ca22f422c69a8071216e42946bf8ccf01161b7c7f98da3097e032406f8c9f222a0fbc06e801d2009445625f84c10986367c6ce861f080614fc23948c38dbe230c889d08b1a6a07b4886508b812a422a888c40308dd441636f858691871a6c34788b5870a0daa23ac2330dc21b7c17a8475216e441446181e707e60d7c13488b51a2e07c4886cff31b4522d60f380bb05ce023c03986df221a0afc45a82fd0f0a1e1c38287090eea1cac7f990e701ba42cc0e584c1037a027c0028045053e187c682510d8dbe330c0f89112918708cc88282e7011e11d485b90a505ea01cc37086df03f20fdc1f9834306be09a488688c319a6330c88882bd198e09c464190ff097e444e7f98ce4a223330c36f86dd0d321a3c45a8ff319ca037426084c319c23374294861f0a1a2ae2461c2bf221612cc06e88b58dba230c45c86511169443636f8ccf1fe6345c6c982e7011e368c25f910f221a327a887c069007a037c0b79086a21b1b8c13c8674a217023c15f80e1001144268178ddca20b11d485b90a5046635fc665910501c2022c17082f50dc207e41fb910707e636041a1835f1a26002487f82c3193609c46a5510588ea42dc85282f50dc21b7c0f383f306be344c0f89104a20f1b7c25f91059fe6362a881c0e501d642ac69951019a7e40bc6a050ff80d2038c0b780c90e621cd4382870d0e3a1d0c87ec07b0006051287dc09f05fa43e639590f790b21e1a87ac09921e7130406e50c9a1920322878c84b0e8543be3a190ed90961cd2864c7370bb6051223ad0c908e90c0e18190eb8e261e2a874cff321cf43946a181f11a1543960f481ed1a51437e0038446a1931b8c846c2730ce9002617086df0dba0bf48448785001201a403687051a2634943ba902f053e187c6935085811a023c699447585ea024c813807304661b9c37186e10d361a6434382cf219207e41f9834306aa0d7c19c80dd219e33bc07f908508ea437c87283291b02346c6c98d3705ce4232872c69b0d3203fc67b8ceb19da0b84846c1e92119437e36e8a7914ea09a486ec65114e5423604684b301261a6434b806901d6422407190dd06f6423465150dd81261a6434b8c87211b014426084c301664064255841688eb34bc86f8474a10b1b9c37182cf19de024c87290dd09aa02cc8428d0d1a5e3544075908ca10b0af46998d131b02421467950e5a1be438415e90e39a6a07a468b50e19a6607a468950df9a1a07a46974475811a11d286ecd351a9a345c6c98cf7210b03ac1bd4cef8126075c842437b80d20ca40b6837b028a436c3cf447589661b9c37182cf01261a6c34c8d4d1a1a34bc6a58d5100d203ac84680b3015e123c0eb80ff19de40640b683fd08ea05146ac87410c3e1c243e9846ea11b01a401d805900a233bc649816d2119436e42b873ea10f01ec06490870e394366286814ca1af0b841824759906e1d62864c2f50dc2098485ec1f907e5409e37086dd21ad08ce37386e30dc21b7411990bd0126432481382f5059e435e11182b8a1ab17142265027a192357c6bd821500d608cc15d86e70dc61b8486a80bb0186079c6d382cf05e2409c1f950d59b4e43246bd90bd012608cc15d86e70dc61b8436e82cf05e20ae401080332156351c04690d521a6038c8028cbca1ab1b8417886dd217a024c15c80290966420c06e82071be5434e16e806b211143260fc90c8a18f03243988705218d434615d82fc916322c43b450c38dbe430c84450cd83d20512863c2bb218d432e17a836aa19342f48678d4721960d0c1198da72192)) (q (ReplayFast.packedGroup 6 0x37a46f382bd097e07b46ac827f1966038c89046538466173410c80b905c2376c32d913d0466173405c86e10dbe194c3289081216e33745648a9701c20664869465b8466173405c82bf21023372150c6df0dba34c46a085cd205e34fa149c20321161b942e2847504660a4c69885cd1a7e01c426190e2852708cc85082030dca02e423a90ed2116421430f86df0dba44d430f86df0dba35dc4e591131ae6171c6bc829322963162149c61f09720b84149913b0e621dd414f82a1042e06646a480c904fe038c64b42938c3e12e417086e10dba0af46a4827f192e038c18287850e0a20c48a7865b05261bfc30d8bc6a1db08cc850861f0972119c101908b210a1b9405c82e100d608642e69137228e43b48a49117229f1cc43ba80c903320a8a8a6c6ff178d452637186df0dba4532876c2bb21161b8c36f86dd01c603848a490ed229b316433a914b8c361bfc62b50eda1da40028a4ccdd139633928a3c2190c3e0b8489ec29f0eea44ee382878505fd428e34190a3102544de11990a10c3e1b7c36e91358a7e44ce37b8c58a143080c84590850dca08cc05c82e108ea1b7c36e8d611a6601ac2e68d87205e272c8508d891b1612e4896c1ed2243032439891178e0a425e3c2830492fb016c05746e58406422c11980b905c211d436f86dd0dca40bc4e5897d212e35846c58d331b1212fc84dc091214201ac10189cb1b1607b484d9088a14301c407180e119364284665509b8406272c6c5853f03da0244035908b0576426c06480e301c2326c66590eda27a44fa84dc2bb012201ac37087330e6a1c2438687550fa61db412e82590686004c00b83f3033e11b406681bd091e027405a8ccaa12f1b8436e8c53812e0bc415a912d212e42da4bec2030dca272c845823301720b8423a897d18f2187c8038d3118a635da803c08f00d60864387829f0ed631ee42c877698a708cc23a80b90dca080c4be8c790c3e1b7c36e86970d1e14fc88b8c5298f3023c10189cb0dba1b7c817908b00e235046ba8de703da12fc86980e301c232cc8508ce0972f014404349a9a1da1db24bec9cb21160b844be84b90c3e1964419870d0eda26a46bb8ac380d61c3a4d4c6e30dbe1b7433a86111352314c387853f1a6125f615f82bd0576023c4e586dd0dbe40bc1708ce11aea35646f3806b0e1e016c25f876b0eda1c2438687551066196414a897c9397133c890497d81261b7436f902f2116350426180af224206f46f381ed033a03a46778d048dcb08cc05c84750dc61b8434b868f0bf225f4372809313960aec15e86750c364204561861f052a376c6ac8b9700b609fc0598cb30956117c6e64ac38dba31e24e5c97d13961b9423a91130d1e1a5c2fc82330172420437386e3051e0b3c17086dd0cea186c13f8ac30c3e31e663d86ff18f12b0e6ba8cb30e1e038c81449cb8dca25f404784750d1e1a5c2fc8203211602e411986e10dbe1b745618a9315b22b6c30f8657210235d46a08199032e434c51180e3227a4002372c203017208cc36f89cb0dca12fc25e8ff31bb9272e84580e301c2320c89e90068dcb42dc4be84750d1e1a5c2fc80b90466023c889820321160b8436f8ff321360afc37289caa137023c6648cc519ca44cc38749cb85c21b8436f8ac313962a4a4bec47522261a3c34b85f90406422c11980b905c21b7c84d912d1ac234cc6c38c9b097a038c89b8ccb2276117c6c28feb1b123fcc37291351b1614fc4be46e58406422c03886e70dca060410883ef215207928a2c73110ae1ca289bd145213611d48968c9b1b0e024c89b845f1b0a12ac02e80b2a28b02e484d8475225a326c07182331b0e12f46b0911305c242dc049913708be361425591352287036c26b512d8dc21b7404b82f1056a44b485b509b80e21b8436e9143012e0bc415c80212135450e23a91130406422c11980b905c21b9c3718d61227a19d413f82cf1a96085412c87690e0a1e1489f8ccb228303841618300a27f024c02880aea27b01c484d86e70dca014402981e4a27700f486f807f04b21c7400b87050f7e111a840c4c1210144e625c84bd1bb51c563e480c90e2a1cea86fc7690ee21c14389871d0f8e437a89bc475225a024c889823301720b846b08d87193612f4071913501b642046c48403088e1efc3e387050e261c743b8807f000a096289ac203211634cc84280710dc20fcc06e8343098a09746c591338eda07b4898c70d225f1cd4064512d8126080c37086dd05e20ad41f982c906ae0a0a895c0c90e621cd4382870d0e3a1f0c86fd0df00fd449642587c29397080c84586e107e60d0c18287850e0a1cc43b480c904ba272a88ac77110161f1a889c06b00da35ca4e5c1991a61230e10982b88e1f086412c40b988ea08cc46189cb0e1e02e484bc05100e2426a05ccd65040644ac6bf8219211634d403880b901260bac03586e10dbe0fdc7f982831b46016c84b87090ed6444c12c83430b8a17341f98d9d01b6438e28f8458a12f024c88d87770fa644548408d9f0c3e14fc14f84710576123c059508181261b7c36e90968e1f272c05d88c3046611d46b282eb00d6345c0fc912b1afe08648928c9f219e438c69a825701d61dbc3878745028a05bc840512588ea359411988c303f244ac6bf82191a2e272c05d82eb00d601bc02891251b260d2486782571a6a1dbc075870f0e8a) (ReplayFast.packedGroup 6 0x33bc19d820f13ad43fe028806f225143a615d8d39194e43fc66a81cd227d1cf636f86e121d234e404a908b1a3e07d40dd90cf01de335467e80df02d61cf2845c1fd21151cf687d8067057601ec38f88590e7a044466a90ff857e3652088c0950dbe1b840e98cfd022206f40dc801f015d074e04a86df0dc2074a87dc0950dbe1b8401e803f19aa33f40e9c0ef03a606e2874c28f21c61b7487682bb1a6a0afc15e8cc51a5e016c87450ed870a0e3457650e981261b9c343869b0dba34dc67780af19da0cec107817113ad438e87086e70d0e1b7c34d86dd0dc202540ff8d0d211606dc86989e10676083c67b8d171b2605b44eb50e185f2012286cc1ff219e333a869c1ff21161a6c34786e100920be44f083f306d609a4867907504e61c2285cc73d10b21c7a85bcd330c3e35027fccff9191d3546370804905f242f41fb8d5100920be4857869b0d1e1b741b590b709a219b42eb828b050a05f402a8086a16f131c855c6970d1e1b74850c66d0c2217d2801c4c701b936c616d82dd1ac135e626985869aa3012417c86e103f20fcc134867120e9346e0348d8b1b0e440c0f890d886f712ec25b837a86af1b84101835707e5343607790aa93c31b844f0477590ae1dd2384c70921c6332a669c6df0dba36248178d8698a71b7c36e848919ba123c01e80a096ef01ac849825d0b9a361a53ac84b0ed928e66898cf3193627360b581448e27038c0708c828e130b0c15f8d4a8e0b212c390465b80d629d21bdcd75205e35ca0c3c069019243bc0a640b98dbe142c286858b1aed01260c3847506f635d411980b900921b7436f902f1ae612f468880690cb60b840fc865301b60bc44e68d61011e44820c3c187009208cc05c82e108ea1b7c36e869b0d2e1a3c03583f7215e0dac32980cd01b60bc4384902f091a17e4011803507fa101c85587051a4a348c68984bd0b9a1c3c3b887130f8e111c22f900319151c1636e86df205e1c146c08daf1a6e12f40f4910b2102334a382d0850dba1b7c81782e10dc20d243828d8721c234cc88385cd21fe2ddc5aa8c9b032e428451c470580d60b8437090930ed21c143c290d701c233742e68b55052a0bfa384c47500920fdc32982f1215e01ac1bd823301720b8437386e31a4e36c438483490432095c3b487050f0a41f486b80e301c232cc670827f059e42e2562c85d0f4927861c283f29067038c070908119051c363b6870d106619620c3c04908ea061c562818706f6012423a82330dbe1b7434b868f0e1240bc2fc89e118a6358263cc0d907e5278636e86df205e1a6c34783f706d627841788d871b0217341a48b8893c31b7436f902f01321b8434c868f07e60364103848d0a5200dc15c8d871b1617342868c408e13314c6c4418786f6012411980b905c211d436e869b0d1e023c1fb836b0ca603340c38d271aea36c403482190692424c3b587090eee0a7c15d82bd057e35646708cef00b602bc682820f13c1061e23a804907ee194c06d80cd03f21a3c34d836b051e023c11980b905c21b7c36e902f091a00d4855907d1a1a34440c38d691ae6273413f84bd18f2325a686c68f0d2e1b7436f902f0bf21a6c1b5828f21023fcc8738d0d1a3633746ee84bf2215346e14786dd097a17348858b890692334a686c28f1a4a330c25e910a99bb1b7c36e8099205e12242518cdc86f70fdc1bd4b2f808a43ea562cc531a25282614f85798eee43dc180437b9af208cc25c8049017211d436f86dd0d361a3c1b581f90ca6033406d82f106f6344c68d861f0af2442c66190cf1a162b1415d82bd1a1a016c05785871a5214fc5048b78958b02448a34a098dce1b7c36e869b0d0e083c0eb8a0906760dcc59745798466012423a865305e20dec689861f01b607e405c86df0dba354486790b71986161c15f8d2915ba15e45624d5180921b7c874437b88ea012432982f101b607e4347869b06d635e411986df06f607c46a8834921d21b7c36e9079216603bc10785871b16341c30f89e182da27826a8c6df0b0e36d21bdc4750092194c17880cd03f235e411984b9012202e417086df06f636048858cd3219e34dc0758ff31b6a14fc6a880e3117e328a6a8c06b21a6032415d82bd0e663544384805b0eaa02bc0de819e86f711d4024865305e21a3c34d836b03f235e411984b908ce024405c82e10dbe1b741a490ff20fa0dec64d861f22162de464190cf2002323a1bdc65305e21a3c34d836b215e12e437386e30dba09fc16790b9203a0dec30f910b150e438e15e8cc6a03b014c80e437ba206352c1bd8cf2a173014489f90a1841e021a6bcc2330972024402480b905c211d4371869b0d1e34446298d610c3e0fdc1b58d6903f2194c06d8187139a31e485c8c9698f301a4071816f019242248878731057633243828cef0e3a33c453ac03f00f5273636f81f10b0e35da0c3cd691ac21b9c37186dd0d361a1c1678d4905060ce415e8a75150e0dcc19489cd030e33c2629c2f10ca71b8434d868f03f20fdc1b583f2809311d437086dd18a60122149cd750b9a376a024c203211608cc05c82e108ea1b7c36e908521420a4c3298d750132196c84084c11fd633242448d71057e0124247830121f2028a372c8590e55196e07090811991194e11984750406422c37282930542428484280b905c21b7c36e806b0b92194c81789cb18f2))) (q (q (ReplayFast.packedGroup 6 0x32c03380e321120aec15f82bd199225f46a4516180ce45821d4c0d701961b74370821304320ea28b1c06701054586020807aa2bf19b46d350ad80ce42b28aec2e505b636528adc5eb0cd9456616f9088a2af00f401f8cc903a633c28aac0670086118c03e437b8dbe1b741bd515385da363a8a8c0e30609352e8138d8104de352a86ac0d901ae034406586df0dba3704817848d1b7e00dc1fe850d21aa09b26ddcdc71abe0d1c1378dbaa29f036406b86dd0bb219b283fc06721fa202c3b882570026001483f50fd80ce1c943a390fca29b12fc84149a9935209728a5c6fd07c9452606483e50e6e451e41b87b2a15b42b439851458dbe1b7425b84bb1a4e40bc692513d85ba3652894cd95069a345a889d0f10ead444639c829d0ef7202c3bd50b58dba1b846a68d7f012e42d2881d1031a8d441e03882050a3a0582881c3a31b1d43b62468d9ea1b3087416947c98f6e1f223adc80b0eb5434e8a280c8a1731ccc06450759afe0e8c6ca5027812e2462803c7050e593ff61d1829c9b531c0c5f34ced89be15b42a24bbf811e0a725bcc6670d2e1a3c26185ee92331b743708918950f1dec4f4c80b0e5d246611182ef057123de0c0852891731c0459c47fd90b61ff23f4c73901911e9669c908b1a3d0f7642d87e885230c2c19641118222354414883dc8e970a046e2429191720a440dbcd950dbe1b7437081f5037606dc867803301de06f466a8cfd01160384022809f0e5621643c382fd05b20b6c1d4c2b91b050a4684588b90dce1b7c37186dd0dc20ea414883fb03ea06ec867803305a60b5c15c827d0af30bcc33a43a98d361a3c1d443dd8222354469c8b79052234d416f86e70dc60fec1ee8d33210a27a41678d3104f60864647829f01c615e21eec6e71aa234e45bc83fb06e20e641c688f71a6a0b7c08886df0dba0a3c17782f31a62351c0358a87123226dc5a58a1b171e0c2c1ee834d07561e9442e8ff30e96350c25f908901c605d248cc6df12312de647b8d510d361a3c1328aed870a0d9a543cd470dbe3ff448cc6fd1fe6350a47bcd511a7204443738a871a6223dc1fd838512312a1e45c86e7204e44d44f4cd390dce1b8c14882cf136b09bc1fd42918dba1b841488a9491ef044445c8d510dce0fec1c2839b073223da45cc6e70dc61b7404b809305a622e248cc6df0dba07dc0fd8d0b1a860d345c78b790ade2e0247bcd511a721b7c36e891911ee2e3c06e84c71fe6351c37e8d429233246469a8d511a720b7c08886e70dc61b7437083df069a2b744da8c7f1a16057c01982b91a660b3c803827d048a35142fe8c74923334d46a88d3905be044437386e30dba1b8454a891916ae2f1c1a68d0b02be00cc15c8d33059e401c13e82451a8a17f45df48c380d61b74370909304ae230c699473da1c20fdc85781f920050a4656e83df150d0446088829121d21b743708ffd07364532187c2a30eee21643c3830485230aec852830f1a6634d415e82bf1a5e331402d83f70dba1b8448d80af1a6e083c14889e8861f438415d90a50dba1b8448d86df211634340ff90d3036e278468b8cf71b2605b410789e882230aec34d868f061e429439e8111211643b4869836b04d243646bf82c120ea09cc6a6429199de33b40b89005191d044615d830f214a34cc89482bb061e429469982910e7a438408886e11a5e2bb410183f306be34c403590930ee2202c3ec82bb214a421469990af21c2012469a82bf198a024c02d80b301ba123c25984cd09a235048888d3e95db438434d868f0dc207e41f9836b04d209cc83a473d87ee0c3a188c30b06550c3e1888d9502220c4469c908b1a3e0aec4dc8d83061e1e9442e878d057a0afc66a81d319fa039c39e830b06560dc4874411186220c3c3d2885d0f1a0aec3738343061a2bb487689b91b0604446b683fb04de36a46a94111868643b415d89b91b06422c68f8349022236a615e8d949373025436e86e1137104466d4809505761b743708d53065609ec6538d950222335415f8d83043a0ada088c0e321f6422c68f81d319fa039c0b5865b21720442876c6e121c2438e0ff83f295db0d0c18886e11a72275e87090bc86230c441ef83d9222526e615b82b50066035c83c431187b21b9c1fd83850dba438c5c7430f8dba0c441ec89b907560c3c186830b13ae43b484580950dce1a1c36f869b0d1e1b74370836915da0cec0fa80ef0375275e15d86df0dba1b846998097056e0ad40108037043a088c06d82d905e612346978d311a6a351c6a082c300d6095c04884b9198a1dc4059880b091e1f642378401095634f24dcc3d90522275c4dc910321d2441c1378c8f1a6234d403380e32277424c88bd1170ed144de231804300fd44d61c283fa9373275c15d86870d2e1b8c36e834307be26e44da9103226a09bc13e838d073234c469a8b4b14360d3415f8d0b198a07dc0af805b19de00cc0598ced04a2042c2de842d185544d61ec90e8a2530af469a49d787b2275c1ef91138dce0fec36e839b221f31fc3818c6a93af0f644eb50e98dce0fea4ebc6e707f6422c4eb86dd070a438e1cd86ff1719275e34d868f0dba2e3c1d4c38506d10c461d383a906220c34185873d851e1cf487490e3191e275c87f8cc5057e34d24ebc2bb1a6a0afc66289d7227d441e13d91039a6a0af469749d78dce1a1c34d86dd07ee) (ReplayFast.packedGroup 6 0x2f7c42580790e86051a8acca8d1b39454e0718da2a29f37cc2868d2ca2934204672512ba10233a266acdc319aa14fc8a4511b9b16332c29f90811b11348e34c81fb0d1e07dc21f852903f2002407183a9204e1b7c3708d231a9241d46d1850d174d352600480e303f6037c6678da321023522881cd2d1b8e03ac1d181a28e771cec06450ed9a5214fc69350d58dbe1b746df8dc3205e14fc6e050b799a614fc6c550838c3e37026e2c0c90e62215c38e807e9b77123c2444d8182d6051a6aec111216e351a6a5c61f08e534ae172915297931cc442b871d00ce2d5e021845f00fd112e2468d888013002422581f91b29112e1d4800901b2035c225911b1b4e2a346ce84bb03f6368a225c3a9204e00246bf81f51a6a0e8c06c80d70dbe1b74370844b1b3a40bc6cf8a8d1b4e187c37c8bc8951b1b748ad444b83ea0ea48139085001235fc17281e700ce032439a884b0f86036406586df0dba112c6d28461151a111c1fe840321d92a3606c80d70dba17142e3915e889707d40048d350752409c6bf83a3229e112c6d348c385ca230a225c43f0d1e1b8434c81f703f6345c2948da30a1a1bf45d6400983ea0ea4813908503ce036406b80cb00ce1b7c36e80090cda453c2e285eb08960b7c0fb81fb151a032439a884b0f862d5c68f8def1a562f0c2868de9089a0ff42464d1f88c21c525abc1f50752409c84282df03ce019c064873310b21d5406c8d3f1bba361c69283a301d6068c844853f057e33746ed4a8d8dc60ea481381f501b21b9c36f86e116ae34fc6ee8d871bc212dc1d18ddb19ba42047f582bf05a6372c2318a8c96af1b8c1d4902703ea1b9c37084bb096a45946c58def1bce0e8c230908119ca0b4c15f8a8c8e2b019c895444b83f600241d480d901ae1b7433685eb0b8a453c0fa9027210a079c03381f703f2347c89e8dc51b7e370c230850d09761c54225400983ea0ea4813908500ce1b7c36e8475227a00240fd8d391b8e360c6e181f71a3e03ac5ab90d480130ea48138475227a36ec00484b922b100260fd81f7075211d4813913d1b7607d484281e700ce0324398873710ae20dc3c287b300121bf48b28d8b1a520e8c1f083471b6a09bc8b38d5c801307d41d49027210a11d489e81e700ce032439b88370f6607dc1f180091a260e8c685400983ea0ea4813908508ea44f40f3806701921cdc41b87b307ca0f8c39888570f0a1c740fb8dbb0dce1b8c1a380091b02352c1378041059e0bf403d870902d633bc679400983ea0ea4813908503ce0e8c0888295001136ee0fa83a9204e42140f380671b1e440c0fb81fb1a5a37cc84180c90e621cdc42b88370f0a1ecc1f08dbb22cf0af417e51598dbe1b7425f84bd03f642d286ac1e72216032439a884b0f861b7c36e8dc121aa40bc1a18dbf0a1a061a89cd1391bca12d46f551518e620322390c72110961e241825149a10237028a2d121227b457416f8d82a267086484c51018dbe1b7425b84bb2201442e36f86dd096e12ec6e0902f1b7d442688482eb05da35b2884cd7b05d2371a85ad1091bcd0ea60fb83a89a9314fc6cf48c38dfa0e8c1f1485b8c3e2ec21d4c1fb075207d40f380d70196019c36e86e11a163444694808d10b645144618d13057200dc85a8d2d05d6352406c80d10b8a173422a8d24a16b0ea40fa8d0b03f634a406c86dd01ae34448a2885b011a079c033866d0b8a348c84c82dd1a2d426684c825891870ea40fd8d29228a344442d81f51a1602340f380d901ae019c36e82e3118634b433685c51a9309643b8880b0e720324691c0e31a2d230e1d48d1105c607ec694914503ea342c36f86dd1186349c5abc53f0c3e44ca461c85b01b2032c03386df0dba40bc2468d2507fa101c2e68d2308be111c3e3880b0ee2096242dc0d701961b74370821304320ae468943a98d361a3c09e8d4907520f641a6836f11862d5c0fd8da301d60d3417480d700ce216c1d190c304ae085485a50c383ce1b7c3b8876d1016212c3a387b1029a0f942b8857516e92d5e6a483a9069a04f434d868f07b20dbc46182e900ce038c88590c303f637cc04682e90dbe1b74370913d1b160e8c5a88b5b22ce2d5a89ec1e701b2035c06586df0dba1b8415c82b5006e0aec24690890972379a861c06705d20d34071910b118602340fa81e701ae032c42d90c30dfa12fc8a450c38dba1b84861910305760ad2885c0d901ae1b7433685c512fb445c12e48c385d207d406b80cb11861da442b878522a234d242dc6df0dc245645a843a983ea216c69c8d49027a1a6c347836f01ae07ec8b5913d03ea34e404683a903ce035c06580670dba1b84105912901c60b748b68dc7097e422415d82b51b06442c15e8cd512fa354a8b6c2dd01b2035c36e866d0b8a445c12c485b81ae04f4329484190b62104341513d875203ac0f380670dbe1b7489e82570ee2202c3a3814d0a1a36fc8178dc10a7e2dec2b88b74a2d7194c6e15169843a0b5a8b3c1e701b2035c36f86dd22ce09743b8880b0e72032423586571bce37cc81790aaa2cf036406b86dd0b8a19443368df293d327a43b8516583f6350a8acc6e116b615bc5a94d4983f635dc1bd80d7027a194c6b681f51a6202340f380cb00ce1b743708d491ac20ad415d8d6501c645626a4c0d7027a194c6b682e503f635dc1bd820b1aca07d4698808d03ce)) (q (ReplayFast.packedGroup 6 0xf9c1a18bbd0ada2eb4294818102bd0296046806701921cc442b87290dba026436f8489091e065c0528c53199217343bc4bc980ce37945ab8dd8900f00946c7880701be446a187c19b004a45340f6808d00ce1b7c6e6830f204e42dc69580c91fd62f246c24dcd8132002436e86e101be446c15c802921e50c3e01283d922121b7436f819b013245340f6808d00ce1b84064873110ae1ca418788071b970ae401b8d5f89821232461c03d0145201e37e8025229a02340f683d92212019c0648739101620e485b8d610b9a1972187c099011a1b7c36e86e11b1e0ad415c82bb006e08742458d5f091e128c02080a319d1066e29f830f118614fc0cd8d89061e0b640128deb229a07b4046806707461bf46cf80e301921cdc3c5c8370f660f8a0cdc30f05b2009429f8deb229a07b4046806705e237046cf86fd01c6032439b88370f660f8c012914d011a07b418782d900ce14fc6cf80e301921ccc42c8707019a24646ba8deb05e2370437e80db01a6066c3bc85c505263fd46e6804308b2115428583fd0032095428f818721d91de60648739101620e432e430f804a14fc6f5830f1b120b9c8a681ed011a019c3bc8dcb01911de6012853f1bd60c3c6c482e700121b8439a884b0eda1de46e083f306861e2c23a8d748ef31cdc41b87b30ef10c3e012853f1bd645340f6808d1b960c3c4034dcb81c6367a461d0e11b81201e03386dd0dc2025c48c82b91aea00a401b821305d642642e2845505251e2e03390928ef337ac0f688c2861f035406780250a7e37ac8a681ed011a002403386dd0dc2246415c8d750066084c10e82eb1ab2032402087310e6a215c425871d0eda01ec12b81690686057c1f990ed069a3702012c08d0012019c36f86dd004a1e2c1878099205e13345c9848d1bba362c2038dd10086117c8408ce501be0d5c16c82f71b4635dc15f8219053a01fc382877886af026426686df0dba201a187c78b004a02340338de706ae0b6417b82f905e6368c6bb8dc31b16038c10c81eb1b9637746ea846b061d375603380c921321cc42e288571fea1c743388dd1226e37ba6e5c4b52132172c3388dee86af131c3c58de7004a023400480770dc219c46d18d491bde362c6e581eb21ca370c1ab83f306be0a2a6e5c2db01c61b7433685c500ce2e6c6ee8a8d1aee086438790990eda11ac425877905452e6e07184b51a3d1e2e3c580db019a14fc0f68025011a1b7c36e8de9205e122424e8671173637546e584631bc13756230845f1ba9456e03384bb2262456a8afc0e301be333a8adc0670f861db4223845f0e1e35c2881c53f03da0234033911b19a6361406f803d0976440a6f4c2f705b2019c6cf8d7501c619a43388de922b6376c7fa8dcd0086118c390807ea2b7038c25d85cb1a3d440e22f8dc4a143117c38a478b8a7e07b4046800900ce1b74263866d0b8a35244be8d891b3e038c16d83050f121e2c425880b0eda1ce438780c91aea12ec5468dda92fb1b7c36e897c97371b845cd856f1729352636e86e1012e0ae40148d48a107026406e4d49812e0372225c44500fa0a5e285816902c100960cc82970896009406982f91a92370a012cd2900121b840128dc307e60d0c8b583f7204e368c6da8d8b01c605bc16d8653a1fa202c3c58304804b1b7437083a31a92362c01480250571112e0cb8199011a019c225865305b20be41798cd51b06442c6ca80df007a0afc869809e8ca7131c00486df0dba194c4bec099100f123401580dc8ca7131c36e866d0b8a19c4225853f052e06640468dc11b3e37a40718653204e2a346c48ddb05b612ec68f444b8a7e1b7c36e86e10746201c01480250056034c06a82b908950a5e00480670dba1b8403882971a92370c17c83f306860d7c6bb84c70cda17144be8da29a9300241d18d8b19bb025c1799002852f01c400480670dbe1b74370853f100e0a5c86a82f907e60d0c1af84c71a4619b481785c51aea367c4bec0e305ba25f214bc071100e14fc0cd81970332023400480670dbe1b7421f84bb19ba131c6918cd51b82037c01e80990912123424783fd01421cb4395884b10b21c2c3998019052e0322691c4c70d2e1a3c36e86e105f219c41f9866d06be17d266ec0710012131c1d48d891b06026417c80dc900f14fc00483a3100e42dc04b82f31726376c5d3c4c301b92e4e37080970dba0bcc15c80370dbe1334246485b8b8a4262403c3a30a7e065c0cc808d0012019c36f86dd087e12ec26383a91b12446c04c848901be00f406e848f01420b6486943a9898e1a5c34786dd012e246417990a0801307d400480e31a6a002406f80e30752036406b86df0dba1b840fc81fb1a4633746a49159100e2e4c6e18de71be60e8c42d4b93900e352400480df01b2348c66e81f90dbe1b74370915b17622ecc5c986fd21052e4e6a486e10dbe456c5d98b93174e15c45d74b9383ce07d41d49027210a35240fb81f9100e035c06c800901c6348c8ac91030eae212c3a18d2d01d6019c36f86e10a16051c03c8b92a2b707e41d4800901c6409c83a480781ae03641d4800901c6348c8ac8d4903f607e481380d10dbe360c6c38d8b1b1e1bf44038bdf08a6116420285df1b0a118c6c6480781ae03641d4800901c6348c8ac90271b1e07e46c181fb1b161bf40fb8d1301d6352405f81e700ce1b7c285857b100e) (q (ReplayFast.packedGroup 6 0xfec6948aed8732447a546c69b0d1e2bb22b9c2fb07461b8401286df1766020c2b98bae8fa71f4c17d80830966002436f84bb151a161c6e14a8d810612ec25a802507462eb414786e70dbe1b8c3708de721020b4c6728809857e2a423e9c0830dbe1f4c87684b722191f4e04184b50976367c66a8da285f7020c25986df05f645343df84bd09723fcc36f86dd21691efe00486df211d0c3e1c5836685f7020c0048297061e334c25b82fb1b150c3e25d90131b150a5e259830e83430c3c6bf4083852e012414b80090dba1b8417c83f3098e19b4134808303420b6c3df84c7011a019c629912d1aed1efe04181a105b6002414b86e105f20fcc1a183a980ce44ea0d0c009052e1b8417c83f30686019c263867106ae06846c683a9151a0d7c8828d8708c2346a1d4c08300120a5c17c84c7034219c436e866d0b8a0d5c6c486e107e60d0c046819500ce1a5c3478d6118a617d46d889a92136439a14bc3a9204e0a5c0468067228a020a39cd0d1056d15ee10990c7056d0ea61d48297011a019c884857a87530a5c0468067075245742bdc0c90e62215c3c2830501050ea6263800907520c3c6c143a9852e429404142e785be448214bd0131bc905ee13e83fa810705ec041804883430bc46a4408382f6023400480670dba1b8426382f91a920fcc3368d7f0686171404191591aca314c1718da303da26a2041c00905f20d5c6cf84c70dba19b42e286e107e619c46d280670d2e1a3c21f84610806348c2fa84471a2e0d543df8d9310ae05bc041417b811a019c6ca81eb02f6369c17680c90e6e1ce441b880b101220e40d08d9d098601d46ca8da705da07ac01290d51b4615ec37e850b0cba171422c41a19b2a07ac046806702f6369c17680c90e6621643e9802500121b7c0d090271afe37bc7f882e6834342dc2628c5282f736540f584c702f6409c17b91591afe0a5c33884611b4905ee2638d9503d60094046800900ce1b7c370847501921ccc42c875502f6367418790d520ea37546d1417b9b2a07ac012808d087e0ea46bf9075052e068c0d0845f01ca03a407581bd1b3233dc68b817b00c2141c099510387460d345a850ed8dbe1b7488c50e580ce422286ac0090dbe201a410c8411041429616f90a4a16f10fc34786970bf21b7c6ca8d651b4e368c857c6fd0b9a315214bc08d00ce4574064873510961f0c39988590eaa1cc442b871d051e009400486df0dc241d448681a301ca005400180eb088a01f414b8d16a14b02340339120a143368c2868d169a3710fc6c58d891a26100c68d850d0e921f242224def9b2a369c36f86e107461bf45d94de98192373439942e7804a02346f98d8b05ce379c6a5c4031a95020e38e80829bcb07ac0f68dc2935326a40644de185c6424a6ecc3a31bab1bec5d94dd18f82373642c87d2891302642444dcb8a3e05826e3c06701921cc442b871d00fe001484c457b8dfa15ea6b8c0c921de051a012c0250dbe00246b8858698a71b7c6294dbb8dbe1b74246c0990919361685780dc9ae313140124cd58dbe132c629c0090b0d2f2617b8a8c975b1b7c00484b30b0d216e033885a833707ac046819a96ef019c003807e96af0a4c899497d899e201e28c858a8f6713142c5478b8a16061a23ac2df05d23592187c2f31a910bee36f80091af1066e07580a5869a061a012c025014a066c17d82e70092370a173c30f011a07ac173430f81be4522173cdf305ce1b7436f902f1bba12f404c806701921cc442b87291b464204260830f19c90bee01280a51be61b7436f819b205e377425e8099011a362c48c8d7705d617343c582fb1b8607ac23a478b814a454a23ac4750dba1b7c81787151bb911d636e86df205e377422f8feb1ba1066e0529153014a379c0cd8dc3004a012217dc00900ce1b74370809712320bc48528d7705720fcc15d82eb04260d0c12b876910ae1e1417e8da2833702940128df3097202340f580671b460bb489040a5804a066c05282fb0f161ecc06f847519a91ece052802503360bec3c5823305ce02648a681ed011a019c36f86dd01921cc442b872908ea36544038cd4861f0afc187478b83da02341d187b305ca453403380c912fa1cdc37e878a92fb4534172806701921cc442b87291b4e026436f86dd2256201e15f84c1061f36ec46142fb83361ecc012819b014a0c3c17d823301321b7c36e80db091a101c1fe82d9205e45340f6808d00ce032439888570e3a201c8ad85cd16ae35c217dc28f07b20bea403c0491b7d0c3e0cd8009098225f2052c025014a0c3c81384751b050c3e01280a50466066c04c914d03da023436f86dd061e201c06d82d905e2123486a8d6d1b2a101c2e680e3214236f2403c30f03361b7c36e80990dc2372a119c2331b8d0c3e05286dd0dbe066c8178025229a07b404680671b1e35846c182eb100e3734898830e900f00946c78d6105d6066c04c86df0dba036c246840722050c3e3b682eb00121b841f9834316ed02960cd8099004a45340f6808d00ce1b7c36e830f01b60b642468407014a409c85b8d851afe010c22f80e31b8902960cd80990dbe1b7418780db091a00dc16c80d30dc2201c15b80a50f6742048af40a58576009434786dd0dbe066c8178099091a101c01a914d03da023400480670dc21a6406487310e6e215c41b871d0f662f2437e9081014a) (ReplayFast.packedGroup 6 0x1cc442b871d0526187c14b8cf285271cc442b871d00ce0a5c684408381720dec01280090dbe4424149908b010607bc03c897d1a49020e1bd80b922120a4c36f86e1012a00240dd80ef1762422c66a837b221202e4149809521162ec436f86e1001206ec01980e501de020c1d4857b096e12e43df457b9372024436f86e1012a00240dd80ef01ca2ec4845806701921cd442587430af602444b6457b80ce345c67b890d1ac90ea636f86e1012a00240dd80ef01ca422c3a289cc852700940048d4713ca34d46a08d3f1a62024425c829303de01e44e58d0a8527038c04b802500ce1b7437080c90e621cd442b884b0e3a1e143b682931a160d342bd82568527038c04b86dd0dc20a4c0198738852701d404b802500ce0a4c8b0807b1a5e00ec021821d0072101469e4293801201d40b48dca81730dec01281110172409c4f2908b1762260c36f80091a563fc44f286df0dc2025400481bb01de0394845843f22720094088806705260244064873510961d0c2b983a90c3e453c6c08d088753019c67983a91b1515ce48c8d2c8527019c6c48d271a0a379c047816b0a1a35c205cc025017201e42628bb281730dec884885b0dbe1b8404a8009037603bc072803321162ec4041858706f6442442d809521162ec436f86e1001206ec01980e501de020c21f913900ce0a4c064873510961d0c05c837b2212216c84582930dbe1b8404a80090376039434d868f06de2ec421f91390ae61f4c4dc896d85764392149c6990d1e10fc29486970bf202446f58d271bce0a4c286896c8fa7367c8948d17214202440c3457390b602548458bb10dbe1b8400481bb006603940778083087e44e40338a390ae61f4c0478b5681071b7437080db0572020a42dc43f2272009436f8d471a8234c442d8ff300f1216e2e68091004a34d40718067213226a468f8215068a3514697827d1a6d0dee0128009098e2bb41bd807305ee2f2469f809501b90dee2638bb32026131c5768bad012a422c0048bb10dbe1b840dd802701de340c179847500ce216c6b091571a2233c46bb808f02d60dec843485b898e2bb45d68095211600245d886df0dc206ec01380ef1a060bcc01a847519d2314c22a8cd30432023c03385c510b61c3c25b87711a52341c405834d02d643f2681c00901b9314e6928c531a0533a66798c531a252eb623a802500121b7c6a08d3f100e00940488d3501c6019c03c8d4322024482576c4c700121b7c3708bad012a06ec0138aed05ee0372576c4c7175a422c5d98bb10dbe1b8404a8009037603bc23a8aed05e628e466acd7519a7349c6828c53869a05ac83f4bb3804a002436f858700f12ec600490cf22bd28e620184b5012211d436f86e1012a00240dd80ef01ca422c03380c90e621ccc39a885710b2212c38e87070e861db451c8bb10173344467880b91b012ec636f86e1012a00240dd80ef01ca422c0338219003200fc675834d212528e636f86e1012a00240dd80ef211633cc6898a391ac12eb626380251a82009469a80090dbe161c01284b501220b7c071806700f24482576c43f21552a368ae913d1afd28e60b5865a939b019c6968d8f1af607bc1a6909f13991d1636f86e1012a00240dd80ef01ca422c012811100ce024425c861f1ac233cc689816b069a05143a288370e6e032406f90cf19951f4e01280790dbe1b8404a8009037603bc072908b00ce363c6f989cd011e45343a288370e6e032406f87d293cb00946ae4657811e061a2b9c68f0d2e10fc2fc8d8b0cae15ca041c4b3004a04440338083011e032439a884b0e86273430f8d751a4e243468249cd80ce34b4684890d1af5020e25980db019e019c03b80831ac2344c048834d019243bc51c498383de34b469389198c3e344a486c34d13991f4e8678ce88caf363c2e68d608ae7363c6b08d130dfa0d345c543a98a1a36021abc2e91ac10a5e01f816b00f50686860871c8107009400486df0dba1b846a08d89224e06ea03cc1ef03e634a48458d42804b0024041802522be024c02482f9098e0fdc6c240258106038c01281a100f2404c6f78da280f3009404180e303421b7c8af90131b2a369c6bf80931b46246437e8d65216e260c6ce84c3052e3fd462a8d990b92369430b845917be314403c841f141614b460d42978106038c0d0915f012635fc48c911c8343020c071802500121b9c36f86e1098e06848af8d9501260e8c48680dd05ee35941ab8d9d052e2d441fd8aed22510d5e263808301c600248af80930dc21b7c01281a11b2a0e8c48680dd05ee35948408d9f017e02ec04680670dce100c14b8b5107f644a41cc816513ca057c285807901ca11140d182fba1761f0214bc009098e020c07181a11b2a0e8c37080250dbe457c049890d01ba0bdc546408385f6012417d80830966002436e86e105f20fcc3368343052e0d5c13480c70966314c2b983a906f635da2b9cd9f096e368a14bc2f90966002414b83571b1212dc6298d8a85f7020c01286df0dba1b8417d8573229a1f4c1d18bb11766195c84847d3810615cc8a68bad1b8515ce17d8083096600242b9807317920bdc1ab87d31b7e12d46e047d38966002401286df0dc20e8c48880dc8ae7020c25980090dbe1f4c2b9910b1b86201c6df45738dbe3fcc2b986e10dbe009417d83a3121a1f4c00486e71aee37745468b51069a))))) (q (q (q (ReplayFast.packedGroup 6 0xfea0dbc34920fd04460888eff068e3dda088c34d068a3c4a064c7b70fb501e642b8752804b1b9c1fd8079211600240128cb31b82367c693827504f611d40348d751ab20d3410a82570ee2202c39781f5219e42cc67081bd014f022c07082c3008e027a012c1950222422c04a86e70d361a3c3718091019209d4140827b06de08cc0fa90cf031e42cc16b81bd039626e4012837b014e1c240db80910dbe07bc2259089096612dc23585871aee0d3453f444b8d2e1a1c37185bf01c233246738cc7069a0a8454185af19b1029e01286e30dce0b5c119869b0d1e0dbc04886df1aca33dc6678d4d1afe44a402582c1042a095c53f877108d2202c39780a686f7345c6618ceb0e12038459740c98012329c04881f52166072c0de90cf2116002436f8c9f19161c4c6418c8705be01a40f7804506f6027c39588590e66032425b8ff3196d0dee00482bb057e26e464d423380d201ac688407980121b9c03c823306f6323a119c07900121b9c119837b194d08ce03c86e706f6112c1d18079204e1b9c2b989b50012327c37386df0dc61b8464982cf046515ce0049000889701e481380090dce326c1bdc27507f509660fb80dc8107053c07f40798dbe3fcc0418d41012234c469a8d43220234e403c8009191e01ac23a86e707f609ec6978259117e331214ec0971fbd021e1408d448107020c6e080870dce41f414e83fa810f1b7c04381fb1af1021e3738dc30a7e0fec0048ca700de1a1c34b86e30dba1b840c7827b054236f42e0837b012e0bcc15c8021010d0dee6a98d950012329c37386df0dc6360c16782bd158216bc3a542a180ae3fb214ec0090502329a0ddc2f30cd9020e36f8ff30dce0fec04186e322460a841c281bb02fe07dc03a911e84b30b0c070908884670af454840b980d60962041c0b90dba020c04b82f30dc20ae4109802108ea1a6c34780d903ee19b41b785c5200a07ec0fb8009192e32dc645806b04b203ac1a690c281731b74041809705e61b8415c80292005020e0f5869b0d1e1b7404180d701b219b42e280b91aea36240fb81fb06de349c1198de681731b7404180d901ae19b434d868f03ee07ec1b7829d06f622fc05c437b83f607dc2e284751ac2362c689806b01d60d34861825c853b0a741bd8572853b1b9c37182d30d361a3c1b780090dbe326c6bf8d611b16344c29f834d21d229fc13d8708810711d40f5808d010635d46c4806b04320e8c14e800919660144004900519650a766c48d9f0dce1b7c37186e105a6338415f80e115220a7454b877710b21ccc06485771fe6379a041c6df1fe6112c2b9837b117e1b7c7f98009010632da1bdc3a308ea07ac04686e70dbe1b8c36e86e105a615ec1bd82bf01c22a444518a950a7e11ac6bb80c9043244422bdc0090dbe1b847fc8809190515ce1d186df1fe6002437386e30dc2327c6d1853f21d209ec1678d4d15220b0445f8cce88971b7c7f9847503d6002464d8d7f1ac2362c037806b096e14fc874818f172e002464d818f011a332c07080c90e621ccc42b88590e521d5410880e1011a06f40cf827b00061c2404f43a98e6e03221bdc6e70dc60b4c36f86e1199e339429f8a910e1209ec87441bb80121b7c64b8c8b197a3fe465b834d037508ce1a680eb05d201ac36f86e1074608645a88b5b04be15d4119877086af131406e42a18d1e1a5c2fc80090dbe325c65e8caf1ff242bc65b4293a1a6028a119c80b0e8e05320ddc6fd16f502e634d868f06de002436f86e1192e322c6538ff92205020e29f80090dbe1b846ec8ca6804b009417282e31ad900961ab8d828013354401280090dbe1b7437080831a7202540dd80350172357c6e040b9804a020c3d28d390dbe1b8404a8009037603bc67e816b176243ec0888091017235b48138d83151a187c1198293052e07c47f98dc2852f019c8434293896612d45e48dbe8173009404187a5017207c48098dc28173020c6ca80250f4a34e436f86e1012a00240dd80ef19fa05ac5d8865b0e3a215c39f873105ba024407280670192051c25984b70a16162c6e14083804a002404180b900e6409c54682a1052e1b7436f902f0132009400486e106f60a4c69f437b8dba1b7c04c80090dc20dec14980250012019c36f8d351a1642146a380e3097a032439a884b0f8613046dd83fd080e34f422f84450a1614342c58d4286f700940048067211634d48428d4701c612f406487310e6a215c425871d0f8613046dd803507fa101c69e804308be112a150c073099a0bdc84140b98106009405c829780f2132c5d940b988ea1b7436f8083205e0264233802500121b8405c90ed1a7e35cc071908b037603bc62940b981061b7436f809900121b8405c8293837600d46af40b988ea02e4233802500ce351c69a8d31054212f407184c11b76101c69e845f1b8e437c007825881731b7436f902f004a002403384cd172636ec01a840720f234f469a8d3f1a6234cc021845f01c601fc38e88570ed21c3c2e586711a89020e012811106f6020c81389e52116260c1bd8083204e279436f86e1012a00240dd80ef1762422c69580b900ce0a4c6ed8d271a0a362401f816b011e42b406484b3229a201c6f3429386f6020c81389e50dbe1b8404a8009037603bc5d8908b1a56019c0488293019212cc89c84b70972201c6f94293804a0444813857300ce) (ReplayFast.packedGroup 6 0x34e26cac7970655364e18a90249b1f0f7440a85b10cfa13d22a5c5750a95362e27185089b130e3c1a04d87885a14226c2c1551b071b342944d818d9a0da26bfc3cd04920d026bdc7eb09f535de1e686f48efb209c3be4d75885a17026b9c227052135b6366815506d135962cc86309ac3157c23f85529abf15846aec1ad0aa935662b785469aa702340488d2709ba1ffc3f584f69a9b04ac2844d4b8b3a166c01c4d4989c6154a6a2c3c90de9350e1fa86f49a7b043c0e34d398b3216fa69ac7e1100134be18583aa99d308741594ce58122023c696411199d204446728f7e9a5b164c3124d2b8c2a34a61cd86da9a4f13742a44d2585e20ee48714d2380d61f1c892909d225e003c05c4d1b812212e44084d1781260372689c55f0ab1208620284528ba320842e84d1180ba02c21f3c3a307cd342e20184611a13111c683c1a100fd34160fd83569a0701a428688472036053267ed0db0e5133de02180e308c601fa679c59f0c6133c63f4846b07c133ae02880b099d3044478d4ce781ea15ea672c34d06923ed2670c57d09d2154a66cc64d09612f0e0f7834d02891c4e07781f5039606ca2f3c63d1785169e2d387128bc317842f386a299ab159437a4cd38822103c3514ccf87aa0ce2665c4ad03be02c2664c4c308a9331e2e68658998b1014661c51f0fa532f680380a0996f18fc31b4cb38c761bd2657c5990b7909660388258995716442da4ca781be00f403d4ca38a7a068a64fc3a303d6067264dc3ed01b9325e3228fe09793081c5e44c9387fe1112647c66301b9322e32286f48e1b1c345614733840601c43994c878a3e058401a84529907007c7f64c5385ba172432c4bc985f2402a5e1c5990c6d2ece31d863697630c2c1d24bad83be2e5a5cdc4c309ad2e5e33986f483c7078c25680b096b7101421b4b57806e10e25a8c6a50de92cbe16e85c9205202e2576c50d02992b060198250952f14740b24a958c6e16642d382508e431c8403f4a918ac61bd2546d01704a129fe388878c9473190416740ed840603b40af42d185f2134406e42cd85a21bc41664a0983ba02ba4f2c5bb0875278628787f98ff221124e6c72100f5272e382807a9373101421d49b58c820b4a4d4c3030e49260e0ee81df0de925f620584090d45230603d88c112191cc616d82bd042e1cc21b6c0551fd90d961b2869506d9002e048800a8527022c14948c380d6426242ec06b135121660298fec90af02445cd485180da437a425c08f1ff921260488d4a83370ba40cd4847896e2f0a421c567206920f62b2903490771b8481b48398116230a41bc0091ff101fe033807e80f7019c03d408180ce020203ec06700f90676046819c84af01ac12b40a38116028a14fc08f053d067e046819e834702340d1444980da1122223c06d088d027e045809e88df0244237444580da1112226c06d0899096e035825a84bf01ac12f425d80d609720a6c0690299051e0348146829301a40a4414b80d2052a0a2c069028911b6048846c88e3024423840a181160282151c08f054511ce04884729063214442147f790a21fda3a7c8510e9d205e42888168e17212c385476790961d9a408c85722a11f4642b88308f73215c3e847ad8f721eb23cbc7b90f2d1e0e3dc87828ec31ee43b0480f9022203a401c81110051fe640887f88fdf20443f747e390221f8a3e7c8110f9d1d7e408875e905720f441547e1907a1f823e6c83d0f99206641e88188e232174388482790ba209a40fc85d103d1ede3db883a904b1edc41247bd8f6e1ef2405c80b1071208e40588228f47202c3d147a1906e1e82383c8590e0d1eee42c87ba8ecb21643b2468390921a0a422c8470d0520fe42286828e2320fc34140198e220062385c70b00311c1e383801892db0e8c0f582e507c124660358de0921b03ac03490cc914743844f0485b878e418a404c0972079201e04b903e8fb7017c81847d380ea3fa2242c099090902de04980b68167024c05945bf8d4e16fa19ec6ab06790cfe355833e8f8701cc7ec44878132121a245c099091518ce36e863284db01cc13642b9812e0ae2158c09705610ace04b82b2856b025c15a47bf812e3f7215bc097056d0efe37083be8aab1b7c2aa46378dba18da2abc6df0aad156636f85588aa71b7c2a9445580ea11520afc07102bd0596038816482cf01c40b340b1812602c2057c093015d02d604980b482c701c40b1416180e205822dec6a70b79170e35385c28b831a9c2e045098d52142231ac6dd0c6918e636e86388c631b74318433b8d560cea1a0c6ab06810ce635583388db71a9436d43c18dc20f021dec6e1077906d604a81b4836702540d941b9812a06e22adc6df0ab5115e03a845688b301d422c445380ea114a3dac40d20291e9602b90048eef01cc7eb4771801232da3b6c00919651da60048cae8eb7002465547558012328a3a9c009193d1d2e0048c9a8e8b002464b47438012324a39fc00919151ce60048c868e6f0024647473580a23fb2399c2f920051cc60478a088e5f01c40fb817f02bd1cae2cd841682f307dc038817921511c4e2d280388e1f18fc37a465b8e42196a384c6f50c920e341284687879e0b3a2bdc07103ee05f40af4577a1ee1dda2b9c1fb0421116e03a845a88eb161c2c484e90ab111ae40587b48897038c0b7907e86f71d6c3b842338de6)) (q (ReplayFast.packedGroup 6 0x3dd22c1cf6b1eee187c7be45118b2616cc1bfcd951039043612082cc8207346c00cc86f0032404c48e40899f323a6c15f8faa803321bc3848e7900321d444739029019e033406586c50d8623f444990111216245c1f9892112f2246c33686511e3a0d1c7e6401990de1c24067801912161b14295852f0db63ccc78484d6803321bc48988e72052033c06580930062007404a850b0d8200641e8820f020602244838f6d0aca160c48084531fda07947938e110a0e117c78f41038ad615b479b89108113136c28887f7101a163200cc0cb003214c4108401990de2224473850b0e1239e436788a72052033c01889071e66114c0c581690126025c00c8e311d4e0afc75440198a16244c43080cf019602640498089012e0254086810f0206231c1e6833b0d42006404e81bf1206344c48885830ada3a6200cce511caa393c72c8e5b0432100c00c87a306fd224e04c80970d222eca437ce8d10de420a442c3cd067121be384894f20521c2447a8e79110a227c4498f0707a2033c0658093012e02547b685650a5607944578583041e04b472e886f11a20dcc7cb82bf1f51224e44f88850e1239e447a9029124a3db42958941112524964428709124a224c4a7c6c50ea1249644f88850e1239e447a9029019624944a0852f0421250606780cb012a25942c18ef2924b1c2473c9029012600c400e8eef11fa22bc4a786db124a25d44a0809d083610dc4b549758abe3ce24b5ce571d260d2473b489f819e026404a856b113e155c2af84d6913f1c2444287510d8a25944b5856f12e9221644f88850ad625e479bc099012a15842ab4885913e221447a4f098ace3ce2783c20f0a69221628587091cf240a406780cd01960fcc2c4820f110939e6066802f04da3cec477c6c30db5221604b80951d323c741ef83a3110a050c784489f8a1623d43849029019e0334065802f012a3c1c2c18e790d8609b41f989791d323c741ef88ef032e227a78ecfb71e3a0d247c049799e6e25e42b889869e6f15b42ba899e9de7065c74ccf451de60d2479b4e798e121d4272ece991cba0d2473c4f3b819a00bc309826c9e7302640498031003a185421d867309613c1e384850b0ea223f606780cb0132025434985890ab523d647e88f49ddf032c81b852f0ac2084247ec70111f93a3638186ff133d3a1e4228e7f8fde13d273dc7ef108939ce32186f49cd70fcc1fd48b38cc219d2384c39b21061c2468d88b29cd316cc731c8190f25346e1e7908093270c24082832c8ef30c2419647098736420c809839b21063c1c8148093012e02541c68f3907ee398c80a8eef071a0fdc73180cd0132024c0448097005e1c244c987791a360b0c728834d1ce5346e780834d1ed11de613b826d04ea1de24c9c093012e3e241618e7e8ef317140f583db07be264c7418e511cf63a1c6fc806910ae038c74085eb0ef23a224c9c5c50586011c7808e1d1f1e3e3403480df1a163e2c2f58f910ef312e43bc470987320e341fb8e63019a02640498097005e1c247a98f491dea39a47ab8f4f03d60f6c13b826d04ea01a40708f590b8a385442b8f550bd63d6c4a3cd1b212d1c263818099012e0aec00e802f04a2179c353826f07a20fdc049802d012a39ac38481e5128e04dc7b689929cd7159c2b08993128d398e15d80990126007404b802f052a398c1d18e8d1e7639aa731c2950576026400e8097005e398c72f8f3b9eba094279cc3991e67032c1084eef9cc23bbc79c8f3b069a0b0c799826f1e593a3616082bd1d1940fe3c783109ebb179c81f4e638126025416082bd1cc539ae73582bf1eb942162c985b29e0f0334065809907e600924c9c099012e23d44bc8f0713253d267a98ef5069a3d227cec4690a853db604c80950aba42121a7c6c1069d3c1e14a84691f3a3c1c1a68f6ca1231374847c10b2099422e1968f2f8f2e1fc272fc093012e025472f8f2d057e3cba840c093012e4202842c4e30ab1420e4cc8701137d420632382d2a0ff0a541d5862320fb20ac3d45075903216c2477c98707be23ba685c4b51a15418e049809705a540fe381899291671c0c4594d778d5635da81ec56f0a8940de04c8095206313a42ac5029805a032c80dc18102bd405637f88fca0271c0c489500b80ba02ca114c22904561a8a800c6a3045640927fec0b307ae02c26e8c4b5080611346e884729ff312e420185cd08993fc60758d709fd3121c246855f13613f7e04884b710213f7617481f3225d3f660ff83b903653f5e30e82b29f6b07e406e4f7f89a2116278dc21d0561148e275852308221a8a6aec4e91ab93bfe2c985b49d871ddc1434df385ba0b847614def8a7e11b204fc2bf013d2a1e02f8136813f027c5438bbe9bd717ac13649cb93961cb26f3d007013d378604b82f101b93776071807a9bb7039c0758e329bb312bc32380b29ae301a46b8419d81ce06fc0f4819d2226051a6eac6cb0d45372e16d82fd0aee2efa14fc2db042e0af414f4dc7897a171c2234dc383fa03d40b34dc18a3236fe2678458931f13244c7431386260f5419d4dbd8772201a6d8c1db0de9369e1f4831b077936962c885b29b47136c27b481f903e204a6cfc127071e0cea4d8c4e90aa904ee07781b2826b04ec00f8134887b10f44d8498f881a115221ec701131d10d621a80230879367620384369b331a442df4d398c2a) (q (ReplayFast.packedGroup 6 0x14a20c4c0d103b606241084863897601940f8850d10c6340607182dd102235c438e800300f5268e06a802b1b760fdc012498d8432230a4c4c2310662398c2db496785c62b0a00ac01508990a4e16e821505860a4a0f0c01b03c10a4e14980a308821cb453a80b892ab0f3c16b48e18056006c35486a7087521f628388bb0e9f141c3a747cd804e006c35586a9026d1d3e015801b0876192421b45f79c5a1174712417782ee17dc4408ffe8bef05dc28286a9031634020bbc1770bee1d3c2fd80d509ae185c3088989131a22044ca86b10daa214c42687cd0fe6119420c841f12aa158c28484d909c241b44b3474f80ea3bac06a80d11dda22044ca86010c0626344c4909f0b1117de037873901aa17dc22f846113d21d3c7738edb09ae20367a984a711c11d3e75985f7910217dc03780731c0205dc4ca874f1c16172c301898d213e26223a7c06f0bee1d3c701852d201d1d3e03787390e9d17de854806f0326380a0bbc06f0bee220480a81771c06064c3a7c0d509ae3d4c0378c8513450cd606a80270036135c7a988bb0d52158c19a41778bee22042c6880d0e9e05dc0c5887c9d93165c2df4ebd845e01cc03782829177009c00d813702661aac78e45f78bee220476b818d0a76141445d86a9202a009c00d8335866a2e5a4ddc7011375340680a8f531eb922ee2fb8ed7117634042318ebc9d833d6c7994ebda02a220403a9093031a372429d8f531355340603a8f531bbe4054440818d0a7626ae2828f5c917717dc76b90151102035422f84611176374c0c684d71ea6268e7b4853a917717dc76b8881212517de76b80d5117617dc22f846113d23b9c26b8f53094e4054470cedd0de917de45d8ed7202a220406a80d100ea00ac00d8eeb1a023bb426b8f5308c63b8425386f50bee26ac2c4909f087614b47ad45f78bfe18044d1842d201917ce2fb86910be522ee76b90151102035475984d71ea601d47678ebd045e1c0c47086f3095a390c16b82c31175238603a87031a022e5c30b83cf1aee238275ec0751d793ace76b901508be1f644f4c02b00361aa4353843b19fd1f6606a84d70ce23d4c85a8ee91d9a038c4f487d91dc6127c48b47d980e63b042e682eb097a01c475780d509ae123c7a980d301a2019401380290122100c3ec861d0c3e3b2415982bb0792422437a8f8503d2159c0da8eb293d301cc7608ee90b9a0bac25e848f01a600a44f48ee308061f6430e861f05723b224f4c0731d823b340718ee905d6123c0698029093e128c5cb8e41079e0ac476482bf158627a441c50b5894e2e5c76ec1931eb53b5e80a80d501a601d40398029216a3b5467c8ebf09ae117c230848f1da63b6c24e84a70ce23b5c5cb8edd096a100c17585cd0fb2187430f8ec705720f2415950b58316405444080750a76141c35490b39e9242be857846308be3f12857cfbb08c23ef24f2c02b0036279273cce791283004422641e183c202ba0eac0d1004e006c0ea8941078e04e2856cf95057e3e9a75ec27d1d79272e01e89cb014142a64408538a14b1a9c73950a18abe41426c3c4e10ac6361a84fc6090d923bba84dc47f0c6121f6381887ca133085473b50978056006c32286430871424e0c685070a75417e201846c9fe307a47f8505181a2009c0da8da720ed40a630b843a93571c0c4d5501581aa034403786df0b0e1dc2470c8bb11c208c44d15013846216da7e6c2dd1c41342600b80051a113efe32185bc9f6f16442d84fa989b641b27cbc55f1aed3e463638f8f87121b6a7c6c64b0de929fe53f832a9f030dfc6d248819f0222027c4c25f214e05327c2c6df01aa135c7a9905e9f03035406885890a3625c279dc5050de90cd619a83d10261220679d806f0ee222040b486a501aa135c7a98f698ac63d7637a8f5b81a23d661e882109ea703547a7c64509ad3d26068821107a2035426b8843172d3cee44081691db314d44d7c6c512e30e6c3a848f99c563c540b58ed89103186c440839d1e7225c4478870111f125c606880d50a5e162479d86db0d8625c47a48443135d25c64b8870112cd26be4d7870113193d2649b870112513cee03a807300e23f0c79383491f092206439870111013ce636386da9e6f1e3c1964f33894e1bd278fc3c70de93c761ea8fe09e13158437a4f0782163a64779cf2f05213bbe03a80731d53165c2fa47f98d7a1fe48364ea789b63a6482890429d33042c6d14e938c5a18bc2f74e7985ba348a73bc2dd118506de0b781b690a3214405c4e5d85720acc18d8e5b87920efa72cc2151caf0bac05c4e4fa0321152717c4d108a93846335859f0bdd1f66237865910161f626d3c3cb1fc1367629f81a2813f0b6c04f4d9583d203ac0a64a4780d207c43f449f9839a02ba4e0c4eb12f31054351497583de05324b5c55f08ee33824b2c5cd0c3e1c324a0c1d5027524964158620924320ac4004855878a369a2d6c78d0f2e1c4442a85ad0da9246e48d89211382042c5234921820a043c4fc491b93a628c40838b18922f1b841e286f492231384485c6cd0d45241e20f89038b2616c2480c6790cf641321c1c383062523f620e86030b6123d60fc8de091cf11fc25848d18bfe16442d888c78926227e3f1881a912716fc2de80631b3922262c9881310df209c310486187ae193405682d28f473efc717845f1f8d1c2670d8f7308be) (ReplayFast.packedGroup 6 0x137427a418d8036268c47081ce822308bc2db40c18ed602e2051c3990037006c0b4806f0eaa075403880c11c1a346422f80a31e1d0306004801b02d603040378ca1003605a43aa81d51e9217da060c06f003600240b5875502d23284051c0d51ea63b0426b4065932a1bfc4cd401b8036030403287490f9207540378e2507fe17dc0388e0d00e6386c06a80d100ea19c43d184bd0b9a1134285850d0b1238aa032c0d509ae075403780c1003617dc0398e1b00e2383400480e71786388c6508755022237f4032849f0145044625680a387ea2e5a032c1d500de006c71484b50122123c00480c11c4a01341ff85f700e2383407380731c3632843aa80650136028c7a984b10de63f341448e211c2603840f490b88183002403780710036383407380731c3632843aa81d5018237f40228337091e12742538e29096a100c05187411786044471181e91c260634089cb970515028e039806f1c36034c03280291b9a1b940f0846f1c3e187415982bb014603847104111803601bc00480731c3601c47068ca1066e075424e80e71786051c711850b0a1a38ac44085810a66138c689818d1f09030606a81108037075406a807508c2006c06f80c1215e3a6c088c4ab09ad030600d80e301be075422f806f0eaa3e9439c8e8a8037002401f807b03aa1184004803f01aa034c03a807300e20194014871d0e3e1ee4372801b215e3dec78b80e709ae123c24e84ab1f963a6c25a840308de028c0f0861d05760acc7cc401b875e1c7c372871d0fa2002401f81d500de1d5406a80d300e601c4014873900363bec72a84d70ce2123c24e8f1901463c4c78584bd0b9a0b8432c861f057618741598f028037425c470871f05321c7486d8009007e0754037875501aa01cc03880e709ae12742538b970036051c0a480c1018a07a40898f43031a0442089c48f0e3a1ee4860871f00de1d540398065080611b422687070a7a09548288f348037002407381d5007e01cc037801b0052142c28688810a6613cc2168113064e0f3c1288282901b07c432dc50d028d0ebe0ea845f00e63dcc39290eb0e3a1f4486280d300ea01bc01486710f463e9425e85cd05c20c04561865905763f5c7c941d5801201d4039807103aa0ebc7ba8f1102d6203485786711f8e3e9c17080e30cb520360ea800900e201d41d78f1102d636b401f80d501a2009c84b84d7091e129c2558e9501be01ec38f86e5014206f40df8f41122e06ca39cc8e10036332c5cb84ab1ff90ebe0ea807500de1da439c83af039d078e29c856503c51ce603a806f0ed2073c354900e875f01d44708ddf066b118c6e44289a1422e5a0eac07500de075471341e1811e086438341d580ea01bc6568769039f03540c981cf1eb6135c7a98fe0839f064c0688210831b034401381cf075e06ca0c4c5bd02ef1a74284400981aa01d4037817703aa002426b8f5303c20a240c48e0900de01d43b4818d135622ea0c4c2891ea601bc39c83350312381a19ac3350e720a247a9806f08ba062470543358e723d4c19a47d98a7614e4165c56303c7138428441e181aa135c00481d502ee01d4039807100de019400d87551942380c7138e1b1c1a389425d85f703e214341ff86711f9a1e8c71085cd089a1f243ec8dfd03c6128c5cb8e2903c225941658e1e8fb3022c16e80e10e751ce62b580d501a201d4038806f0056009c34c868f0dbe1cfc6dd90790a52143441b8960851301bc013801b0d561aa4642818d026d00267a9873908c60a2400481d500ea1f6419a8ddf1dda06260c68188866b035426b80d10326084480783351fca159c28447d9851200240ea8075215e3b546d6818b1e911f3638e807a8e9f0b0c051473980ea07541448fbb1dc206346e480090e9d1b662cb85bc85130a240b4846108be00240ea86d90e721f343a7cf53031306247ae46d982d2002403a8dab21650a26230845f02ee12ec0ea807500e601bc03286d903e2143414490af1ee619c43d18fa50b9a038c73c8d008513075422f84610512063439c428982ee075422f84610db214340f884bb0e72217c004807300ca0cd41448f828e7300244f487d91dcd1b660388f0f1d5e3c840c6807100e63bf43388f230b9a184443d433781aa135a144cd011f5d075606a84d703aa05dc2b5807500e200ac013801b0e72141c3a7818d087604dc19b880d0b7e1b6429b82890d321a3c294428983aa0a2439c480d831a1a5c43e473983aa01bc39c88e110190a4e10a82568513063443e41d591c210640bb807500de00ac00d87551d66425c4318437087612741498ed50512075437a428980de01d47e0856b00e63d042ab853f12a2185c144822f049213ec46989e58fe21e5c198429390c601bc0bb82931c0601bc015801b086e1274714848f1d7638b44f28ebd1c313aee201806f00e238340398e1b0976034403280270b96211c3e08dcd08da14f429f8e13039606d2149c177097600ac00d8863086e1274037875500e601c4032846105263aec7e58f171ef602440f8850d1f5634040b4887c9d7700ac00d886320510a4e230802b0036218c21b84ab091e05dc039807100ca3aac75f8e3d1db607c401e80df13ca3aec1498eca90c701bc3aa88e102ee01d403980710a0e380c76a8eab1d7e118476d8f4902d214b44318eca9d6700ac00d8503094e10da700c6a10d2a)))) (q (q (ReplayFast.packedGroup 6 0x4e609c824d9e1e186c77641398272034c153824d0c2e3bb209cc1391cbb0edc4e0cc7f0a9f1c0463443b78e061bfc6354139854e0a940698e090982121c01a8023080e04e42a78f1d076e043c37dca630e02295a1dbc487080e0a3c2338f2118c2301c63685931a5a10844148ee50df61bdc76f8ee9076e06ec1dc84130dc2155472e86eb17060c2435d883109b630ec36489c09e431c0463b8c131a5a10846bd88289e3b2d343808b3a8a9f0a9c152828f08ce1c0c37f8b3d181229646318421021e34b467f88291a8a1e442a78e071cba2e1278cc22f0655093612680351df909362cb86090b7e16f412684072032121a789c5970c1216fa787c60f1d093bf626084869ddb19d426081ba945b28a4516842120753bae36485ee9dc7103426484869c1315840d68e0881a7034c7714ee7832a151a771c3c909460b4a6a2c6e11a893b5608d80389d8315d42a14ebd902e3bfa745c4c10919340604c8039026234020bdc023080e05ea6a6c563085e3532706c829102e240a0bdc5090a6203bc09840d381a605ec2b383d7015a383475e8ecf20ee07941078ed49c1b0a94706418da0b20eaa0bdc18d1d823af41e784d509460b5c745817a9dbb03640af4ed78dee150a76aca8705ad3b3e01980350572036c2464ebd81ae036475e40d5905634b2015c02b01a93b3627580389c1b383426a802b0919035606a848c9c1b159c04c84d51c1a069406e4ec18cea13341798ebd857200dc2464ebb83fa03d40da4eb3909e1e3c1ee832d1d4f1a0427b4ea59faa415c6d14e5d87d23972745c48d0056378236cc60b0db13a2662c8c2b171e310c50d856d1d4d3a163618d28938f043c08589c69cf300e41918e5789da1a8a716c4dd1a4e415c27a4e2b89da056c6c14e2998d215bc62b4e25893e2d4270cc6850de90636152809909aa12340158035031a127c706c6e101ba408c1f6868d1cb506360fa81b481a7034c0c64d2f8e021c0c5e540d381a6157c70640d3813211ec70c80ad07ae06ac8b48d9d01a5089e6978227062138662af81ad1c1b3f9c2aa46278b2a19443134e0b883e40ea0c6c18d0abe382c2aa40d38572034c01c4e0b8d16157c36f90229c13155434586df1a89381e1ba87789a8f318c37f8c60831b026423b8d47031927964f284fa9c07185c2e14deb84460bbc15c418d879e06326f3c0ef0271367e30b85be9b3b090c16b4d7f98461bfc6124d658dfe29626aec6ff1679351e1788fd903fe009c06e418d87f607d40c64d418d5e1ad4578409f81c2027a468c41d11a1340e0358fdc8e9f07c468143e785ca0f9a225c2dd0895011e023874e83c301ac0f04d3f83da3672473c55f11cd244635489109a7307ec2c4454b89be152a425c2e51095212625a8848908f01b442348a98aba22a21d7c201075d34ce1e68d9e9a630bdc6f54ccb8ac235725c9c6431a712b0e1c68d7e9073037c41c494b811a1b7436f80911a8240bc69f808f1a66409c6988b931a8e1a5c347894a92631b7c37081b9006a1b7485880d9091a07fc01248a18c7a35921c1c11f07051efe17787be8f03191c31d86450efa02d4059892d0046122a3bec9a101650b1e31d87811262022c048864315863a8c45082c70efa19bc24b8ccb1d49377630884549b5b07d406e4d098912121c2718d01880e1422498c6430f02228456182c70efa0244045808f12623a1433784971d12332e3ee882719ca1bdc4d34bc383024082498c8a10c8e0b1c3be848f0de21bbc37486e30122022c04787390cde2e5c2608497090e1f7420689309343008401189598566036c24349318be6209c21e85950c4922962e688508f0322843c086470efa1bc437786e90dc6123c05a808d0122023c45281cd1e7d229624780b300b6014439c8b97050d1e06450877d091e1bbc323900b016a02cc010802300b61e04245848701b60acc452492d8de21bbc0d688ab8aaa1a8481248a58efa02340478643114a22ac0e68f2c915722ac496841b12b122ae11888aa914b0234048808b011e126479e87dd0fca06b45628783116e2292163c77d0122022c04782c6916f02340478d2e8f03008c02c8d8b09150b1e45b8643134208c416387810fc6126420e8930958722843be848f13d3131426b49ab89a6268e17980dc929717342fc843c916f191c45b48ab884222aa452c08b011e2454452894984620b1a454c1ad10f91df6321877d0c8a25223bec6450c8e022c04788a90c7608c44a582c70efa339246fc31b06cd228631d88df0c86236c672882d0fc6024404586451196126432388a1011e20bc3c189a30b5e0b1a4d1c64311b618ec46f8ce51052205c2c98645119616c420e88c893371a7c2fa49658b3218f42df48b184ba22c403d48519a1221424b0c4d312a3081c2c348e180be04e2469c4211dfd17de01e85f691770854174825690fb138c2aa487b8d4625f4431c5a30071217e20287d2906f278c4ed8375143920261f983c520491e8e2eb8e2e8e73088c404471f85d20d1442e45f781be379c03d43af899615442c34397872e1b6a19bc63f0b4a11f43184299807e3772144c21b04d909562e68e56831b064c10840d18d521a9429d40a38ac6142200dc68b0d0a14a2004c0090036028c0c680d0839f073405840d1839e14e408080d1039e095429d41cf93461a940e7425589c214242b2821083ab) (ReplayFast.packedGroup 6 0x3d6c1188d55083e28c65f9870117c928b637f870318c62f9c5688231083e3552463c9a11e3922ae031843a90df10846c747fb84d23cfa2a7c1bd02721b841e2854f16a238942b4454f8ff621bc37f854e90df443c3fdc13914561df406988c710de22ac1e286e11c4a1fea41fc701157e2a0456584dd06121aec2c9883f106220ac3ff8ed70c411fee3808fcd1eb608c485a87fa91571df406988c710de127c45590ae918f21bc09c80d3118e28ae20a8e8a918f1c0c37f8c6315a208c43fd841f17cd034e09c80d3038922ae1e286e1093e2d447d78bf30462107c3fd486f8dc226843be83c5093e427a3eec10713b51df609c81c58982122209cc1c514c204e432386450efa071452287dd02720714233886f0b2622ac11888c7013a405420e8bd50e022f4a511c50d1c8d231e3228a5a9157191c52a486f8c86309c3808c1c8fbb04e432386450efa0714321878108ce29ac5848b1d14562c8458c809d0b2610d457f841d09323a7c3ee86f710dd1f961478d2c838b04e4322864708ce1df40e28a430c8a1bbc45c87e51156403c60848ab8c8a190c3778c0b013a3e1420d8be88fcb191c7eb41c588ce07143f288ab118e04e432386450efa190c52988ab038a1f9409c86ef08ce02747c2841b14461c04516482390461f1a516c64317c1288e09c86ef038a1f944558467013a3e1420d864317d522ae09c86470c8a1df452081c50fca04e4322864308ce043c4558f5304621fec20f8a231e1e1bfc5e74a2789b61c42511c6450c8e288c3638b5d179a0c248058d5c94471bfc3228c0f1aba3a9c41448ab8c8a190c60682311f821fee0878f2d1dfd1f960e281390c8e19143be87e50ff6289c37f8f0f14491fee3fd88ab08420714233810f1459287e3238fcc915704e432386450efa07143f28aab0dfe3c3c55447fb8272191c32187fa8fcb191c23387e50b2622ac2108a311446289c6ae8829102e16c42ff8a1e9463119c0878421145b35ec510c7df09251b1e18d885507d21b1c1c4873906cd24b6774881a915719143238aa515563574414881720f22a623f2c6450c86191c5518ad714422b4c0878d5d10521fac54d841b09f5071609c86470c8a1df43c08467125a28b40e28a370dfe3c3c51a41c588ce04e437786f10c8e1e0432186450efa24b45168a3114d2108404e84990fba1f9441387611a5a0a3c4558195038929a62338781145a191458a86ff1e1e2c4a518cb430dfe3c3c5a04a2d8c8a28c42c98a6908422bf451b8a331aba20a441688170fd61f8c2d890a10bf634a43628a2c95fb10842c9809d09321f7c3ee8817104e234c6968621057a424c538c6f71d2129a65188645162a2c446ae8829102e41e457e4a318c8a190c5878b43167e28c46ae809d105a1f8c581492d8272191c322864308ce29c45348a79084224b482b86ff1d0a29da496c6470c8629c42c9902314e6188441488170b6217fc533477d8dde1df449650a18b2a428421085b1093217f404e8a34a143191458a86ff16252c0e24c841b1605415e30786ff14ed3e9618486bf0e2104e609c8f190abe1b847d28ede9ed30c241954f339cc60cc209ccf190abe04e4703c6a7122d04e678c855f02723da44e0cf930df7359437d41399e32157c09c90a1021e381c1db90571fae08c44e08f930abe2e3448b83090d163ccc19749c19f1e2702845c73911bd3a9e3c887eb1d4e0cba703c1391e3242842af8e0720ae422c85782310abe3e4c08790b30e022e0c184832f0f26206477f90b5883e2f92859cb9106120cbc3c988191dfe107c5f950af9f263f32845c467021e21547a0828f032a34b40e1875f1059415e2af8f931eb541468458e989c0f043c37f870318c6415c0878e070f2620648288be69c0f381c5c24f338f2a15543af8f32a0af164c38186ff15a208c482b8791102e0cc4854c6d30b65415e233882920ad42864d0855f0dc20f1484fcb511e39425e3818b3ca1272d1c58390798bfe241a82bcd2d051e2152828c603120d40a61608d2c9f1f1b1c30d8f8ea047437453c50158932227c2da500f884202747c249258c9e24943c9500b90521e441974a6194c230aa7f3c791102e0cac2d983710bf61b6a05bc05b016d3f863678ede918f08c421088c711a53f761bf88d29faf2b743808acc92f3104c4bc4fcd95be1c045674fcb845e3c4a0e4c7950ebe07227e0c41f17a13ebe7c98c769f4f0dc43a84f839f060cb27d2c3c516a13e4e35289169f0b043c24c87df0fca1fac3b084f91a7a13640ca85549f073ba43ca4d5d8b2a194431049a18e0635724acc6ff16851df64ac89a10efa0f2c0d681e5041e04da558c68b0de929165268701148929863808c2094b72fdc3808bf494ab2ac43808aac948729843808a549483290c3808a4094a7296c3808a529ed306b448b868b0aa935963818d64982330143808c109ebb301c3808c129eb731dc3808c609ea730043808c0c917322e45a54f49962a1c045864f4396861c0459a4f41878a0c6c1f483be9e7f1b2c46f4f3d8462234a799c19503853c6626084d692b300cc01a8958882b105420386170b7910de21b85c09c130c2478c413981a6382409c83c91e453cb640d881d0f2e1fbc776ceed065d3c8e16782d31e43016c0584eed8d0213e2774c7ef09f5093644f8498827304e41268edf9afe0a9e38087031859)) (q (ReplayFast.packedGroup 6 0x138c2b086e121ba42d610790b4a1cb2af45b9823106123f9c349882ea1c70c2436088308f9f1f3c40d500f890e008c295900ea1bf0f2c18a839120a2072c19d4dc39b86058c019832313bd414e8298fd4a1432cac58a84df08d2104c85050dd8ace434286ac3092145434e20c85b4a1a319145a850cf8b26188a800c6e12002277a58cc561035a0f2c6af855916323b72866c1ad0796344c6af847716321622863c2310a211d363c7874c92432484310507b86120dcc84850558bfe36927b4c2311ed1279620f810b06e627923f2c4690842075471687ed032a20ac3f2902493cb08c44f24a4189be15b45208cec83a34154409409f8432027a0d4c1d103520c5483d50c3989e1bfc58150b3a1662ff285bc469216d42e659e8ae7164a274485bc1430aea3caa85ac0210066403a828c31507224142859cb75165a281c1b990b2a09b0c2426e904ca1672dd45968a0717ba0c24085841b1f05074635383cb03a142be7ed8b629e9327d47ed89f097d31c047a48b4b1fb62c1a0e8c643122e07445f450a19656276c5788b232085427e1cf8534a127136c7434ea588d23a92845c0d909ad104e2098fd4a0f3132c244505789d61a8a828c83b0671413e36d86c50a69403e09b900ea093403c81ec05d03c940a626f856d2085408e0858ea49faf1a5436d4f1d821641425f4c6430c2a3c7434a8d28835306a42b08be89f97132c2434fc1883640ea5e7c10b20c12c4e3218f1289eb190c2e141a9918e2c4c7e081a90e062c0c60584dd0e021c0c72e8bf308362f3c4f784f498171c0c7ae41a99f822c4c0d48c0b1f963bf46268c69180e3f5c5f24fcb8dfe313c26e86ff1cba2e1479f83090d6a0dd40ea86430fce1fc438887970b2a0cac7e58c66a017213c36a4fdb89ba3f5e20d846909ea124c4f7c7e10fd906a64638b131fae302c8058e5d16063d747a081a909ba11a40ca83871fb61ffc71687eb083613dc08589eea02b301c77e8c4d1fb631a2807c0b303c93e167c28d27182611a463f500b854e308a7ebcb131e8206547e086ff1cba1c0c6278f3f181211a471641a990aa1ce47a081a9034a0fa446f83650d9a083c0b04fc198163b7a7d7c057050d3c7678e883b0b7d375635385971ba93e1626e903c9ea7185c12585c29e7f302420d8be69e67167411d85c09e3b1a7c2ce89de9dfb313426e8c229dd313e46114b1981962c6276ec4cb0b110aae74583bc845b00a411682ab01b93b5e04a802f13bd1abe35786b50d622e2a57fcaff0a112c8e5918b330ada2caa591c5710ade2c8a753c095012e0f0274fc1a913bd3a2e190832300713a1604a809303c939fe81784891dba14a2739c4691e55389674584b09b4f28441b98b809b1f1acc35a8b6e9af710b46a2c407090d30461ba837913b9303e35386e1064216743514c0b8aca2fa61e586a70dc239ca5e7cc13179b11a42494b5d86f220da5a1c60b11dd2d061f4831b06de237c1c38160967f17d42f88b1d89a2114a58cc0d7040e413a589c6a70c9228aa588c3e910aa1b341c2908a960b184c4774a43a0860cac3c787f494831ffc3fb904291530e6c78a47e3880e122a209c7f70ffd093602c80ae805700ac58240d382be14a2015c0d30aba138c2aa8195115200ac35484131482093436385311172290c3f18c110e022b745c78b1114351f8e6028acd17022c44508441380563972126c6471a8905ee37087e280570934069817b038a00ac35486450ac628ac260848d006e00d401184130a6234020bdc0d30aba22a412684e30aaa05ec5208efc962302740e34b0f8cd219d2126c24d160b29040e24b03989a1c0462d4aff824214e2551c6cb0b461a8a54dc5750ade30ea538c6c90a71290641680d2943f277c34a8a4093bf40941df82f1056527061ba837913bd20b635486450ac6245a3f1c31b12211e0634f83bc849b034c354846709c615744548555032a245c32387810c861914126882d168228d45898a77169a164c04e87e31a5a18844e0841d1609270680a82bd14e120b606988a90df60934069882d0d52157450f8916905b034c126855d0d52245c32386430c8a270441682310b261aa42ae89170c8a119c7ae809d202a1c0420e8be4905f1e4440b832f153616d2416c55d0d52245c3218f5a838f0c2408283732092071a3f1c82f105a1d843f18aa29383119c56f8c1318ee08c404e8593202a256620e8bf2849b034c45489c1049a1bfc51b424d9382034c2ae86a9122e190c23389590dfe164c3228647162a29e404e8b07083a093447e49c181a627044548d649383034c37f855d0d52245c32286430c8e119c4e085930e063024568809d0462405457ec41d17cd2b5e2ce823b0b7d2b4e32185970c1216f2565c6c90d452a967998efe9547027424c81c7153710640808508953331b46ae8c6494d715742718a5b80c61df602f8508882b190c20a40d38efa034c1e286e114b529a630d839b0509034e0698ede94c31374483490394c2240a483c41f120e298673f881a94b719147124a5384da0a0a522c3f71c7904e63f0882b11a640a424c40d381a604e432281c4948318442f749c198ee153e3818c6281a7034c352854f0dc21df451589c10de63892516c41f09e928ae3708da681a704e4515854f0272034c37086fb0796231c0e285670dea13047f5848d006e008c1288a2d1f9a) (q (ReplayFast.packedGroup 6 0x1f94350868d0d3e0c8418d8b830d8e20dc6038efd11a606b42b085591026119c7718827153218843278a1e8fcb0dfc0e88acf02722cec1188c690b2631b441f8e9f0fca3bf441b8b831e8206540d2884d10aa1ce44f2483786121aec3418797065e042c38d47e586fe2b3c1188c690b26266463683cb035a1f947a090251076277c6038b830e7208b446983090d7630ec513881283a30dfc0e88fcc8933026c24c422d879606b4812822b077e0fb4665857d0459074641f813906fe0744183868d0636231c72e870104621b1c7ae842111a6206c40e87ef0f2e3bb4195810b041e20da0e8c83f02720dfc74f88c71cba1c0411888a9160625ac5c88f41032a27cc7ae81d11f0927ce7a081a510aa1ce436389e58d0a2c445a0496b86fe22a458187010272231c41f907b041e2872454c3cb027206b42b089df216a1f961e581ad204a277c1158739077e0fb441d8ed70d8e08b4345896b16310cfe366838b20e504e61bf883f07961aac72e8fcd0b261f943638c07084221148618469067e065409c90148fcb0c541bf8e5d0d5620fc1e58701108a316c36387e5182521363638c07202a07460e888d2908b0c541e581ad107640b241fc37f1dbd04e63ff8801102e04e219fc3151dfa31a4812883b051e0cfc312810110521fac774483187320fea401ce0d219d16b618483750e223a1c2d6884d065616bc36a471b841e284a38bc30906ea29fa363c6451455124e360905a86ff124c29584930a5e06a486f86c506fe1b1c1e586e11e861c5c5be8c1d141a0c247d390dd2002424441847178352124c86f837f1e8614bc36383cb0dc21c045c38c27142e41ec86e900118a1124e1bf86c703520f2c37084930a62403c5028dc30b021c5c62f8b7d186a318c5068c4721ba00ac0a185751ce6300238bc3cb0dc21c0461f8b8718ea285c62881430ada43740158f2b08d23032249c37f0d8e06a41e586e10926317c5be8c3518c6307438d84db21ba300438b8b3521ce311c23485750a861ffc3f590e31d3216545068c5d073a2c1238bc4db06fe1b1c0d48b7d0796419c8288a0d032a06b40a18c470aea1c5a249c37f03520f2c3708701187e31d461390dd181a124c8738c511fb62faa249cc7507960c541c89051067606b40808ea518a10dfe1bf852b06fe403c29884930d8e0f2c5028dc30b02200c61c8b39170228446d38c4b18d6050c2ba88a890070dfc5028581079614c43638dc3201e159424986e10b26437401589e51436200c26c868109be2acc61e8bf9046211a441788291aba3c3c61b480390062d945c28b6f08d215d42a1880110563c3c6ae8b7e9007164c184871b108a200c4f98373107e08c45688aa115660e6c2ba84691f9127ce50189f3142a11a476049e5957e2dd45968a0704620c241b9832b0f2620648768efe907f0c241b98a7f0e371aec3608c3c86ff124c363871b21be14bc87d900106fe2b346108c0516722e045088da7189608c426e84210612042c1958f2f09f10dfe0d4871b21be43ec800852f09261b1c1e58831162e0dfc26e883f13ca2d9241fc46921fa08c441f8ad093cb0c244f98373211d0dfe5fa8aad16d227dc118837306120dfc5e94831a166306238dc4930d8e437c38d8c2118722ce41078b81061228446d38f1c8e371b1c24990fb21be40044f289f510622d945408ae716de2da42348421046215d426f871b1dfd20c6363849321f6437c80089f513ca160401583cb041e1aec2c98dc314360c2451084dd0e2220c440987e70ffe290c5598f3d17f1290e26e85751d32150c23489f294432fd460a90b713ed286e5868469217127d62c98abf185e30645ba8b2d17fa1b0426d90d493cb30f46358c4f167a309426f8593187a2b445c28c090d8208c418490a311a5124e4f2852b13ca403c29885650e021b1c1e586e1140a43745108a5509262b745c78a1b188608c418483730ada137c52144938e02124c5b38b7316c611a469a44938b261c041848ac9092627d41b98b4a89270c242c9870108d21074829849321ca1f7a5a5c309155643bc5fd4ac98e022f448828bda94ab2ffc5bd8c591592282c184837304620cac3c988191dfe10745ef4a21969642845994a05a01e400427190cc93cb1c0436383cb0dc2281436290df0a5e305c86e8be913ca288452a907b16ce42bc5c74a558e023d2450d4a218e022db452a8c2b17ee2f5418482310b2611a420e8fe7144127965bd8ac91836282c4f28bde97d31c045908be91665305e86f83cb0dc215848689000940b1b1c1e586e121be4374873820f0e02440c60b90a1140a2d9c5b98b6d13c611a48114c179d122d2a502c7012206164c8508309182e41ec4fa91051409305e3808c1717ee44162349052a2072ccc6198b7b1836282c18483731e392f4e4698bd2a1fb108446990fd103544067318efea1fb1fbc0ea50f7a1ee31aa69ac41d1faa34d424950538d82137c829471b8e36204a87dc3cb0dc24372807c3cb062a04b41c8833aa0031a941e586e1035a158487386c5199613a4297857d0afe11d48008323201d39ee73d84f8962f164c5868b17167a2b9c21084dd0d763a1c18387e497fb2cb479e8bfc97a73bfc20e8bd2a1ef313c60487e518493a7e1e580331d3d43be26f86c1046229fa876cbfd083a2f72874c30906e6042c19650e7879606b458c86a113be) (ReplayFast.packedGroup 6 0x199c7754c0d8d261a5407f473d8c8610c47a9413797ea159c30b86430d4e0f4433a8fe30dea16f424e842d004a083c09b873c98031b2c1348b3e97ff166c21585bc8e37158438d4bfd8c8610cc7a94bfb8d3e1a441b44bf983060d92449c5e90d4510de3218599112610da5fbc6170c863c4c2cb826917ee092c5ad471b8e361564670820101b92fde36585f497eb190c30b89d297d3167411e85be97ab07d483b49c1953627046264bd389d6105a127c6cd20ad08fe127823e858b0a541624bd1888631125e2c42b09ca14225c7c6610c652e063648e568c431efc3104437953210da5bfce6f1ec20afc7ab4b7d9f0e3d441618e7c95bf026456f4b6f840e0efa5b6c6df13be242a5a5cd5100492d2626285888c4317cc31087b4921713a44854b4188ea155a59cc415090d2cc614a83a496531654328907e963307f40b04b178c8618244594b11843a0ada57ec31506752ba60fe80f502bd2b7e203803895bb122c2cd84070b8110de21b88a0959b2acc17c8c78886f190c2cc8a17004200dc21b4ac981ce051a563c2f105712afe6dd8024847f0f5411f4abb9dba1562559c2f90cd92a862678454943f287c56f4a998b32190c4508637043a285a540c56109e206ac5408a899f961562540c5610e36155424381ab2031069e0d3855494ab1a547778e8a847f08fc4fb8a5494ff1b2c4ef86a294ab046419d4a43880a27da520c643056e285c4504a2781f21a8a510caf9052a2d2250fcc7f052a2f2a28ac5150a36405a50dc6cd1cad28662df869f0671285e31b86650561281608c803893ef0c5c18c803893bf0c744ef49f58a42145c35149f389d21c6a4f2c4c709ad277e18f803893a7135c2638674938315c46184995978e19445e24959825a0d02499c6cd09da0c7c351490389be15d483648fd8d9a41ca469c15506c9218e08f834090ab14ec6c28532908b05746c1484181e203cc351483f8c821b7437a4827863e0d9a3fac56719b11c6e2b085528e2f0c2c1848b528def158448b468387d6326a09bc02d026d128625086f48c431b242f845f795e20ddc4ed4547835a156224cc2c30bed124e202845686ff0a2c1b682848647002449943218d9617c20e8c7e5067104de00e81371d0906a626f84928273136c20f85ff1205035606a81a902720dfc6a341a593822ba41bb89d282731c0c06a837f03523d6a06ac37f1cba074409c81a501aa0c6c18383230dfe2b445c2882d04620dd46048afd22020caa0e8c1390aca164c0d280d506360c5418386a106fe0f2c5678999132a2cec5c18231105e1f7c3ff882918da1aec4168683180e074462684df08d230ec3108a990c9e1bdc19085470a12065420c849903c907460d2837f01aa0c5459d86a10272159456783070b2608c44178829132a26641e581ad1abe2c642ac857d08ce07443108a990c9e0c8209cc3230272069406a831b0d1a0c1c1bf86ff1dbe2b445c286c704620dd47ee8c088647035418a837f118d069619181a48c4b41e473f43238e061892190c32306421a7c1e5812b0072113c0e58a1e8c4b189409c80d506360c541bf89588c4b164c06a831b060e1a841bf8b190c4a2a2455d8ac70d8215b426f88410fea410c10789ce8c4b0dfc06a8307062a0c6c2c981390d422c643128565046220bc3ff8701160631147ea882d08d23d72312caef16521b04598856d09be21043fa904311a507462b2850903ca129468440d581aa06961bf8e5c81ab069441f8565104e07441bf859301aa1bfc38b84e10a5a28548618ad106f220b4118896b181220a42348625051e21545c2830906561e4c40c88fd17cd1c5e1bf8685841e14e206ac593034a20fc2b2882703a20dfc1e58acf189a08c406a84e118da20b460384690d0a20bc1848b1117051a163ff88290c4a188414786f71dce409206ac82703a20dfc5678231034a20fc62685931876137c06a8b830d821a0a06ac1d106fe069441f8c4d1876137c42a8f41051e06546368a9b105a1514603880108d20352341c3090d061e5c19583730e3516b62728b3e89b31b24351822d8b42218a0d2c37f1cba164c09c882703a23a7c1bf83cb045a1bfc76f90c321ee2b4436384dd04621a140d28b11170a1ad42d641a5827230f43598717170a21547a08739034908b62c98139104e07441bf81ad045a3d0458c8d8f09b21bfc76f85ad170920de2d182630be9209e41386ff106d20fe116883e906f21140e88837167921160e883cb167a1aac363884521ed21362138508904f07441bf83cb0272209c59d41d18e0607420d2c1a5168107460e8837f0272213458889598e0214b43548b91143a2d3463f8adf06120dcc2c9823106561e4c40c86c70b6a2564609496b902e1e44198832b020219fc8698508909b0f2c42688a987d244d2426c701109a0dfc0e88e9f079622a40ca896b032a311467687ff13be2e341078a411431277e26f859321c62e424b5caef16522904469c20f13b122a629e883b077e40942c08c45169a31fc56f8b9107da1ce42b684df0b2608c418486c102ce3d343418ef90f2e0d24195484d86fe2134581822d87963b5c0d6883b13be409439c822c909b1c041bf813918b620fe2718b1883a3074441bc3cb104f04b41c6833a8fcb08e4123803883a31c0c09cc37f03523d6c1bf83cb107e04e40e88c6d18d22b3c59d85930462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c0628b2f881a132403a85c907820b746608cbf1bc238e410c8967165e1dbc3b990c5057a176c3db871d1c6a196430e8ee3093a390467b8df50fa609ec1b68cc3203e142c2748e3d02d238c4625834901ca0522864c1f303d6391c2a88e32a17301d42eb8e49078219a46824b7798323912397c7c70e4a2ddc6e3417f83ce1cbc0bf80f502ca38cc80bc1ed0a3a391a7f7c2191fde09547214fef84320bac05c89190b8a0d0c7f780350af52ece2e683ff097a1132403c3ad07ae201a090c121027510462f582f709a2263c22a8411176619b277bc4e1202d394e463810f0df53936144828c9b773f34524c6ff146f1c0c5684a3394660b0415e8e529467393415f8ef693ff1f744ff45278a4e1a8a2b0c9df1b01069e2b081a68a87137c2a149b980ba26e24e3c6611b75270e4e18a49021628ca3eec9c70fba28da808d0111a5142de2c38b4101b942d607d81b2a16718ec3328674a0231b1434984c52022162484582011d3d42be01b843aa15b13845654eb9825a3ae2850c4dd2097412c1975091883231d275cc3d51d0b159474249b58c92158c2168c2a87833a341e049218126025c4da454388d224842a14b418dbe033c0658099012a2d0274ac2c1057e3ae270ec6950d3e17ba086c3c70126025c0868018901309a4145449b813a126a1e0d0830bf603340658097012a3e4469483c10d2a202270bcab30ce9367e3218d9e9c2b033c066866d10f90f0e04b809506360f0a6fdd0ad1d2937e604980971bef37e470a8df7057a37ea70ac2bf0582385a4cdc6951335364e15e8e3a8b5f38d42d78e40934b3e3c4d245f58132025c5d943c18206025c04a83c086cf09a42fa869f06cd0f061e283c0878f025c04a83c71b250bee42382fb1a7d37e66fc8e1505863872847c4e90ab531d632485bc90c709044314b518c8e2d420bbc563085a05dc63a507f806a13bc6898f390aa5179e04b80990bcd08f62ce823d18e9401e80388389497292c509507b86be0dfa6b5c6a50d5214ca68ec0e703e2051a687cd0f1ad60d2468e4d0f868e0d1468750738aa24022834c0e70291419e24d889f0b6d416e33f832aa0b306b47a050578102414e0d08aeca0a312ac68850438dca0282820c1ef1591308e52b810f184540de37586a70d121aa43748097003a00c40498099019e40dc31b843b1c4a135a4dcc6a70d5226e2525c701143928d6525810b146940e6132828aa04719a480150179c5e14a280ac30b07570a541d5500f8ac63712800c38d07f53fde35483d719a9306628c87b496df210401c4b5787b20e925a2c02116ad2bde122864b0b7d119660c803887bb08045b741d588ca0f740ea4a7394e62bdc14a8b44935326a48b04ff18d521b7c2ae86f4957f2afc20380249fcf0f7c18683a49f3b137c7ce4b8f8b3e2e3a7f1c6490b853f762b285089fb719846794fd785d209727e4c3d107f5229625e88a49f4f0bcc15c4f97898611627c3c38504d20a127c2c41d0b61144e34085129ec308142c54f57934a22f411888e29ea700cc0984f5181d6051a7a6c22905613d2615f82db05f93d0e01e807c9a8b13046a24f3d83663bbe00f8eee874f0c341d34f39840206ca79bc063007210ac7394e61811e02347304f1d8b7239ca6e5c217057a372a060c2e301813bf671d8e350e6238e2777c03508713bb601b8035064a25f2774c5970c1616fa58cc0f51631058e64181629dcf172472c8773104a181a76ecd23088e3b5e00880171185369e2038fca90fb190c6d3465f8c7a21f20f0c4bf0cbd03060f080c09d830f3c1fd46878c8e1a1a752c3cf10613a7e23f8d129d13080c0b24e7f82163cda73ec385051539ce03182509b33199c2f843958c7619d219cc39504923f5c19c86f11b310cf61c9833c9cdf27dc01c81150675395e08384fa9c1b168422785f4867b190c1248ad71fee16fc19e840b00c2045401c4313825a0c4a6e2c6dd0c7e2d426e1c5bd142e127421b4dbb8b3e17c25d8c28f1761198e26086630c6136c633186329b33366436d4da78c2e19d26cfcb130c2e19d42df85c3098e166433682f7050a0a1c1cc82a087030e048354d8f8dbe3e5a2a2d0590a89361614782c116fd35d60fa809521e5357e0fa81b29abb019c6e24d35869224621abc06f040e0d5a66cc09705de0372576c4b508061112115c2b5056208ac31849bb83e22bb243ec5990c651f2e2ae887c87bb0f743e5492381c601fa440c881124615c449b49298aca4102478c6f107f5235e46b89bb00c9235e381806490e73dd42868f7880cb019446b88730c3601cc037839f0515235e30d807300de23c446b8395051523c6494837106e63ce44784ccb8c8e19d264dc0b105ad24a6004892887cf07ac1f3444b8692112a5c7c63b171d1fd605687f490c70f5443145478ac2151a63ac6491ae9011e070804691cf18fc4734be98c962fa257ec3c715f931ae03490c898d30f446d84c63868a22ea62fc5cd1ff2445412e4c5d8ede1c8c03d8005017131660468ff0989701548344c4380c240e40994c3f902a16da1e9c3d304820ce261cc4df032e151261bc3d30de930d618c833a986341c482382909433190c6cf41378c86185c09b83d504920e3450c4c2b812602642584c27812a02642ac4c1d8d9609a41b5c15b06d50dbe1b4826f06dd30664ef8a1a982f053c1b54c1588a2) (ReplayFast.packedGroup 6 0xd0c0f380e300f61c743d781f91c7e0b4607182df13520f8415d82bd1c720e843df429384e638d20cdc28100ce07dc0fa81fb03f238c47198e471c7e097c71b827905da1bf404681e701b21cec0cd87b70a16143432e8e430b8a1162140c4bd097e12e47218b771c8d097e0fc801504be02340fa8e3284bf37d471f82ed03ce097c0b78e3d04ee09bc0fd8e3b1c9238d472380e3008212fc37e8a471aba202c23084630cba390c72085c51fe9097e6fa8e3f05da07d40fd8e331c8e12fc12f827981c638ea12fc0eb011a079c6358297068e010454d425b85c238ea0a4c075078203746f082d905ea38e471b8e3b011e086416880b901c639dc3b983570f6e118c6298e410c3e39145978fea805300bc014825b0bd60524721425b8a1600dc11a8e4304a7143472384d31a7108d6268845a829738e416d8e3a8077190c2df4015802a392401d86531c7e052c721827504e238f411a87a51c8216bc22e8823200a135c00f8fe30af62d841a38e30846b1e9401d82650296390c00a8e4904e20f040378e4107fe08d471881f70c0d08d601d82711c6a3904027814b1c860ffc00a8e4908ba16bc03783c104ca341472384bb0ca638fc0f983431c760b7c28684450f821f143dd9147084a0f9424786fd09ae131c725414b9c76052c261803b04e238d43298e3f05be07dc00a8e49078201bc06e8cd904ca38e467382bd042e38cc17f85771095052e718803b0ca638fc13a8e3d1c760d1c0a5403b802a392471b825303221e9412d8e43052640141b68e39004600ec71a85af043238bc2e289670ed61d946c9823484b7288c72387a51c82094c71b80151c920f0403785cb08ba0ffc25d84470f8e42744b38e3905e6096c71881f72005096e71b80151c92172c3d28e4108ba0ffc5118e470976111c3e3909d12ce38e43e285db04a6096c1a68e3f03f2184a12dc25b002626ea129c7a51c96390400a8e491c6e17240c88aa71c6a16bc1298e5908ba1dcc72188250986181426b86cf0fb1094e71a85af1dcd005612f8e43002a094c71f425fa1a6175c71f82811c7a38ec1a2825f029638c212fc4c302fa3fb40118ddc84a709e412f8e36802b005472586531c6e131c1294653a00a0bd40fc806f003a015402b8e4104f239243298e4307fe181e80186071c95194e03781f907820bd45d345d78986094a0a5c1ef05be052c6fa80e302de194a0a5c2df06e207bc0c88a2306da3fb4723801d0046052c3d888af07ca036437e84551c96175c2f58284829743c40a5850b0fa5052e03a81ef1b2a052c4ba8e3302d205bc00180131bea288c3d281f51c8e0db471a8b1d0f621d9c53a88bb1c6e09e47248e3b0b5e08d415e8e390986336258ec16f1bea05a47f6802306da07d404a81ef1c7622be03a837105be0f9437e8e4b09a238bc3d180dd04ce0a12149c4d100de025c47a82f31c7e037412c82e903ce07d47188e33069a22bc3a3846b21d642741498e35043a38ec1f083a105620aec17f48af9b2a142c80280231639097e13f8e35050238f46318a750f121dbc2ed8e3b068a0ba400a8e4b04be38e404b82f30c2603640fa81f719864344719461380de337212fc27f1c6a0af417f425384fe38d410a825300de07e447a8e3905c60a0471d82cd04be0af412b876b0ede31ec2ed8bbf0742184c72180151c960be406e90cd012a007400c88af1c663fb40aa90d08c2701bc47a8e3904fe38d471d82e3042a0a0412981f904be095c3b58c7b053e18746418e4b0c3e39144c786130f4a1ed477182cb032214ea641c2f90f46134401880dc85a30f042e585c91c860b44725425f868638dc71e83491c6215ec0be8c82801f036c06b86fd0b12391a006c1ef00d20d34006912f030e29d4009825e801b00340078f88a1e7023c10c8e76a1df097c8538d94a1db38c41af8e3ea1cf0b6c8b34a2786be059c07b8a26a1cb057c71850df85ea330465f803301f6437c3518a1b0d9209b286fc0350066025417a80730bc609b47178bc91c5543762308e48a1a336547184a9b9c7a09bc71a48b18c3a0ae213dc27b1c790d7637f8a9a8343118422381a122c5060e04782e5225d053e0c18df5017e031c259815502d20d7472184bb029e391a1aec343198232fc4108f9708a639042e286cb19a6010c1ae88b11c6d053e0a78dc69be70b7471d4dc78302441a511c7a5032233042b983d113d243743ec418f86be38da0a4cbc9144500563278dc71be638c471d90d102d2063c71e90d305c212f42e6834904ba1dbc3b985db0f9200540a450d19fda0a847208dc700aa38d48698bb30b9a1f1c84e8e589be7392c6e3817d0542390413f8fed1c6a007c13c857b1c7638dc6f98343176644541494dc78a16371c28690d121ab131472350d384f238da866c50b219a43446e3ce3103ee371a868c50b0a1a391c0c887a50ae6402429a85651b15433628580d909a6391c2868e311b8f06440b08d45803e4012661c06f04b2037471881fb1445208e13884c30982131c7218e451c96208c13c8e489047100c3d286078b8e39042d7845d1b8e208c303498d811e2632000c25d10ba431400087cc989712746a247218ce239221abc0bb0b92259c3b987b706ae187430f8e45189640ba1abc3c105ba314c25f8e471986001410c8e3905e20d5c3908df49987172416e91170171196630e86589897)) (q (ReplayFast.packedGroup 6 0xa401a81491c8e12fc0a88df5033e390c06381a12132263471a8e3905e238fc38f827a833f06842e69099154e38d20a8c1eb00d603d4719808d005244bc89287e9213a004c0a88e430b9a095442e8017000a0d0c22690870a1605a40b24151817a036c0098c87006a05442294149850201ac0d081eb017a03d4719808d01f203dc01480350fd242740a48e3f03d603d4719808d005202f406d80350026067c72185cd10ba1c7c1a18e3d030a2a5a0a4c0db05e238e410c8fef04aa37d40a48e4283d702f406d80f51c6603e407b8029006a009c01680bb018a07b40f58e471c7e2f2400a82f51c9637d471b81491c86229422f8e4113d2147424e8d131ec105260098cc1197e05242928e490ba6116a0cfc52508a5031e2e28454817b00b4013801301ba066c0638e390966067c71f80bd1c6e03d47198029005a130c39984c51c86392c72385cd03da26320cdc01504f237d2063c0f51c66066c26080f51c66023401484b3017a38dc03583a90eb21cec06480c701ca00cc72282e505720e8469f90d485cb391472584b3011a00a4035873b01921fa4405861d11420b9429f8e47099e331c72142e5896600d400f847308e2100424784391c81031e25980e50066134426984cd1c86391c722853f1a7e100c063425f83d600a4072803504320e8c4c68967034612d43b5853d1c8a31ec246861d054508d624684870abe15520c7c235031e149a0f0c5250469067e12d80f51c6607ac1ec80bd1c6e03dc01480e5004e00b401980131c96037426184c50982390c7238e450b9a1bf429f819f106a1f5c0f088490c3a080c71c419f898a391c2608e450a7e1d640cf81bd1785080e15c8e5b056502f605e82690406390c05e835f1c7e056c07a8e3301f2009c016801301ba130426384c51c8a156c7258e470a7e1bf46198c5508862f7a12dc027005a004c8014203817a03dc07c8cc1197e0d8c351815b006a179422b40bd81f203dc0198cc1197e09b405e8e43028b17942f686a2817b03e407b803304da03d47198029028a00546fa8279017a066e0f690d4818f11cc1d088b0817b32fc6608203002a37d472584bd00da171404680bd018d052e87590d6828b009c016801301b9031e38a908708c2010406340bd997e33041018e4b097a1714046801302d2059436486a30baa392423090170e2900a616c814b04b6392c0198029017a198413640c3802626ec0a68e470a16162205ec31f0686096c725819b1c86052c01480c3017a03946608cbf1c760b6c16f8e391c7e18ac1af836106aa1a8c7188e3d01fa38cc1f2816f028a23042ed80410e4638d48b1827321b9066e014825f063e0b9471f835f033600d42f5823509da437c07f42e5863e052c0148035198232fc17682e51c9638e42f5862b143608d212fc029006634c40cd414b8296066e12d8e4a8297131c16c803303360ae40a5419b805a0b640138029006a007c6608cbf1d16066c33682038bc6224a0cdc035074200a416c80e5002603e427880fd09da38c42468e331c8a19b42e285eb1c860bec2c58e46831f13343148fe8828f01a4035818f1c61031e71a82731c9102fe322867480f3008c7f6401380260f92014cdf31c6d004e0098e49033619c4725401384f201e40148e3703ce004c72185cb08c23b74174825e802700a471b81fb1c8e01e40f380bf1c8a02440cd8e4b03f238fc6818a75028e0ba41a6885d04ae1714009878b1efd02fe20680291c6e07ec2fd80d901ae330465f898f0f6a407c2e280c71c82010c231807f0e3a43144b38e39017e40bc7f484e9035e07f611482b8817f167c31685f080f307ec72384b71c8a01e423181fc80f30a0472580bf03f6391c25d8e4300f21c7425b8e4500fe010c0fece41018f12748454079a18a01e406380291c6e080c2e289670172097471c8213002607f4718834d04bf07e471f41fd83ce036406b81fd040a38cc72384b71c8a103431682b9091a0e846514203840607ec7234203896e263c722402983ce00a400a81f703ea07ec0fc8df51c6238cc7238e3f033605bc0468e4b1c7a09dc1378e491c7638d407182df0082080c6ae84bb096e390c72285eb131d080e23184611c82390c2f58ff4805338ec01481a181c60f92014c029028f07dc7184029834238f413a80291c7e0b7c6fa83e10e4a43ac0fd8e4706ae09bc71a844721b6097c72581f51bb60bf440682bd1c861f0c71c4029888e436c1ab81e7040607fc2bb8e311bb6390c12f81471c9600a469841a183421e24382842485a300dc22a41a186e20d5c00a81a11c860b4471a828d0bbe1ddc8738e3885a3086c69890d71c95068600a8df507c21c14033844721b60d5c0f380d70aee38fc16f82fd05a209cc1448e490b8a07ec72384bb225e00440d042d185760b7c6fa8371088e1f443d7835703ce035c71a828d05a20af41a38e391c62088c3bb82b3040a17142ec861d1c8e392c37e81e08aef079c10181ff040e38c46ed865b1c8d111e38e842587c20f9600a8df487c30f8472482731c7638d4071916087c338ec1ab80d901ae038c67b916322c239042308e351c860a242f588211c96147c12f8e3086af09a400a8df506ae09cc71d8e4901c60f8438e8cf722c6390423083e487c30d0c86d83e086af38d41ab8e3a87cb3fd472143e183ee07d4718890d1c650d5e00a8df50082) (ReplayFast.packedGroup 6 0x3c0d0802904e61ddc1af81471c6220440f48e331fb20ee46de88070572190416b402985ea01cc8608013198232fc2e285df0baa17747218403089a142c5138e31108e341472340278c3e38ec14f82928023004c039872521d60f0406e82f71c760544725400f8292390c0078e33002212ec25a8e47075e3912008c0111c8e030c01380c91c6e052472180bd1c6200a4052819b01ee392c2e6800d1c7e0bc471c89670ee61f247fc8bb31c8a3fac72040f7804e032471b80bd1c6200a407282f905e638fc71c81ef069a195a052c027019238dc0088e47001e38cc05e8e31005203942a88e450122066c07b8e4b05f238fc0f780a481ef066c0078e330022391c2a88e450a7a009c0648e370292390c05e8e31005217340068dd11c7e187c1788e38804f142c0088e47004e00b468280db1a71032607b82ef1c72023c0148e3b034202f4718806905ea38fc0f7873b01920bdc72580db0022391c0078e330292390c0c1850b01f64024722853d1091060e07b8e3b034202f471882f51c7e07bc1778e39011e0044723800f1c6600a40728d7102d215cc0d58ff281f7132c83940f78022391c061c027005a3412008c19b001e38cc07b8011068600cc0618e3705ea09b46928e39011e171405e8e3103e2052472180690052009c39d87c9108e35d47224011818638dc07b82f5017a38c40f881491c8614340078e3301fa03ec01480e50066330465f89bb0e921f240cd8187011e02440088e391c8a11341dc85c51bd609b431783610d4503de0cd8e3f031e052472180e5017a38c40cf89bb0e921f2487880c31c6e07c4286800f1c6603ec03480290066061c0c180111c72113417785c501ee09b47258d810dfa25ca0c7c19f0292390c07280bd1c6226ec3a487c9018638dc0f8850d0052063c71d8445034200440c3419f818638dc05e8e3103e20524721850d00520d0c1a38e3b1c7a068413a826f031e37d471a804100fe1c9c0f08d5d0f9217144a0418f84ee09d472484611be9030e0618e3a81ef003c71980350066023c0488e3901ee3912061c0c307c905362e680168187068405e8e3103e20524721850d001e38cc01480350066005c2e68e4b0186023c0488e391c8a0bcc07bc4cd0c5a0ae40d8848c818702f4718802903e206dc71e81491c8614340728257030d005e6918ed70899003e05e8e31001e38dc0a68e3b0186009c016801304f238ec0d080171c9602f471881e9011a0524721802901ca061c28582528187068400b8e4b001e38dc05e8e3103d20524721802901ca004c17c82f31c7e38e41a683a301ee0a8c0d184bb0a7a35e472340178336052472184bd001e38dc2e680bd1c6207a4046806900521fa439d909d0f92030c71d819f04aa37d400b8005089a050c84340c38292390c25e80bd1c6207a4014808d001e38dc2e6885c801f066c0c780bd1c6207a404681491c8600a40618e4b001e0bbc17a8e391c7e0a8c1a38e3d04ee09d47248df50b8e347a007c08d017a38c40f4802900d20654007818f0752176c0a48e4301ca00cc009826d06860c7c0c389bb01fe142c72384f10f65030e04680bd1c6207a40148069001e063c1d485db0292390c072803305ee09b41a180c2831f05247218027005a004c25e8e4b05ee400a007c195033602f471881e9011a052472180690052003c725818f002a12f413b82731bea204471e8e350e3a05bc8b0400f801e0bd412d400f833638ec05e8e311c7e097c72485d91c9609ec03481491c8612f40f48029011a1fa423580e5030e142c0078033054638e417283a105620aec0a48e43097a02f471881e9011a01a4014908885cb02f4718808d03d200a40348cf0854702f4718808d03d200a403487e908d625b2007c2ef1c72003c1f3427b817a38c41a382771c7909e625980dc84bf02f40a481950bf6063c17b825a818726ec72384d30185063e6068e1d0bde1a7407f4149831e052471b8267004e00b40098ba6829302f4718814d0291063e01a818f08a9095e1a681eb87ee38fa0f0c0290eee38e40478d5c831f05241a180bd1c6200cc06d826d1c6e05361a68349148a38fa0a4c4c307ca38ec01a845309da142c22a80bd1c6203940098cc1197e146472381f1029a176c0a4816902de38f426b821107f2325a0a4c1a10b8a02f47188029198232fc62e8e37028a17ac07d8e4b1c6612fc62c40f78eae29d410c80c7869a095a05ec02901ca00d46608cbf01ea03dc07c8e33011a02f40f580c71c960be417982f71c7638fc71c8e3703420e8c035825f0292390c0f08e47031e391469f84b7217d052605e80c71c960bdc71b814905e638e410c80291c7602e42e58e4905f238fc48c83451c7a03d471983a3034209f46e58e34829302f40638e4b05ee38dc03580f51c660be471f82f31c720e8c10c8e3b034207ac06d808d0052039401a876b14ea31ec85d912f0546068c25a861d0291097e05e80c71c960bdc71b82f31c72086471d81a105f238fc06d80f51c6603e407b8029198232fc2e285e11c86097c1bd80b8818f031c71d41498a7a123472240c78292390c0638e37017a036c01a82670a3e116a0a4c1491bea019c07a8e33034207ac0468029097a1fa487581518342435a0a4c0f51c6602f40638e3705ea38fc1778e39074606846e582711c69031e0d081eb017a036c07a8e33011a))) (q (q (ReplayFast.packedGroup 6 0x8c440a878f06af416c2d9434d80261a7474f4349833616a4822802102610d1e2cc80130c9202f4473805b059202ba1a2c5fd1f0101d603a8a42867b06cc0dc82010aa50c0e04d8a331dea0b0c78041198252046411642fd93860bf4083810f13a90bf64fd810516350bee260848485f312dc6f742ef9a0e2bb2079c0f31d990b961c5826507de234a151c62320fa0e920ddc1bb15660ef214fc5bd195e166c7124293879e191c7f8428180b202c213dc52d04f105ce082837302e61d343bc4279a042135a13bc6151f2109d6669845684bf1c0c604425d938231b212dc63f2135095e3238d9c84ab13842728c0084a718ec7ed8b8f1ff63a4a111c6dd1965086e3328c8e83d710842d841e1885e028a0dbc3cd1b11068e2d0844f0bdd06867dc8f9907463d1a0cfc05504a1066e01a80230261063e26084a30911061e810858883071a4c350836882ff1a9c7c64161852a2df20a8c3d1078a06ca0a7c08b05b60afc844414d861608c480a8295129206fc197414b8c2e0cf20a4c10f1de613ea0a0c6df0abe1aac61b4111958a2ec207bc2951fcd032620c811080ff159457f40718c0616da00bc2070b11005632082a90c6d004e23f8cb680230f2c37086a919a9003e32582451e25003617c8fb4800f0f341c040058a2e14841124001800a000472180751c76004471b82dd002a37d40d080670026130c0038721078203741798e39011e0034897898d0e0a171467b8ff51c81003600380011c8601d426180130e420f0406e82f90019001e0008e43098601d400a8df51c76004471b81a10026003c0068de11c72005c2e28ff51c82010c00387d50e0a29d403d80711231001e0008e430986005c2e2845507fa001c7228e4b002601d4007800d1bc238e430f800508de009e2478b9a802f001c7228e4b0002390c261801300ea003c0068de11c72187c0088e37000a38ec16e870c801f38ec0088e3705ba06840038e45002a37d403389471c95003671f84c3002607bc0f98e311c8e14942c440078002390c4c785c5002200047218e3b000e38fc0028e3705ba06843da850b001a03da003c0011c861034261800500ea38ec0088e370342004c6f08e390fa6263c2e290f30a3e306471881f11c8d00160008e4300ea004c1408e4b000a391c25b8e4521ea19a44c740058502392c0008e430a3242e47bf4001801e004c00080c5000a005c2858161029e059a000c00f0026001c1a1814b0002001c0138e3f002238dc1a48a4480e30d0c007801302d204fc8724007800200546fa8e3b0342004471b82dd00e203243908e4b10a2117c720825d0ee61edc003807f18be391432c8c4a80ff05a400780130a16050403f4007802238dc03880151bea38ec16e825d218a1c743b987c900020684007801300f6001c226850b005238c40f88e470187131469c4001802238dc0388e3b05ba00546fa81a1001e004c00280170a16059c0b0834302d20002038c5cd0291005e0028071002e12d425d8e450186391a00bce3b002238dc16e81a1002e05340a4c5cb0e42392a061c4c5002a37d400990f50186117c0a440c39c76004471b82dd002a37d40d088a51c961c8417985cb1c72259c3b990c50f921c7422480071245001671d80111c6e0b7400a8df5034238c42258e3d000a17140618e4b0e421184064885709763914723815103d60d347eb876f218a176c38e89750006248a0a8c50b0b0203ec2a683f9032607942b940c39c76004471b8e3105ba068400984bd029a142c2868b491c8d00167188e3b002238dc16e80151bea068403380c31c96173425e814d087a230c42e8811000a050c3e640c39c76004471b82dd002a37d40098721098e172c23088571c8a030c71c8967218a1c7467b81499c82051e24e84d6818724bc66e407f82c238c2013c1ef1c62004471b8343068a051a008c02705de38e417b8e4b1c76068400a8df500fe39240088e350e62439c30e861f0f1239143828c4b19ee3902008ce3b004e01fc7248011002a37d417b8e4b0342099c4c78e4321ae1184875872e8023086c71d80151bea009c1778e3905ee392c06d80cd00e6003c722861f002233dc7208063007210142058e430c7211842e3826717d901fe01382ef1c720bdc7258e3b00fe390c2ef898f0186391203fc02705de38e404782f51c7e0bdc72582d91c76068400a8df500ce12f403f81491c8a312c203849d1fd6187432f84392192018c3f48e350ef60a7a0a4c02705de38e417b8e4b1c76030e0d0861f04e63bf203fc02705de38e416c8e3b002a37d4720804308be068400a8df504e601fc71a8725057a0c0a013c073002643d472280c3004e390a061c0730026130c06e8031078239242ef8cc8804f01cc71d8013004e391c2628cd901ba38e41e087211c96187c1e08e491c7206843988292804f38ec00a8df5001e004c01384610e42392c0a480c303e2052e80d8e3082930b840d080151bea019c4a34027896a02440398e3b034200546fa81491c921c8472582e1004e35740208292804f00546fa800f0026030c0f981f11c7e38c4013815f0e3a05a48b141499c76068400a8df500260f0406e84c71c96052c397414782fe38f207bc51f1c6103262308850818707c40f990ec817b16642e040a5880a1e8a014c18102c1009e3ba8029004e38e2014c4b91c76088c04b82f50122) (ReplayFast.packedGroup 6 0xe142fd88091f0e015413486cb07820f4c187820d045a0fbc6cc80dc862b138c18a430f871609a436583c10bf60c3c1b383650be213440a9866901b91fee10380dc87a70c7c60b43158d521b7c5358a8c82330fa41c287fa822b0fc406e40f389b6043c82540ef871a2bf418a902d0472091c1e986ab0dc203cc4ba84d90232167c08e811501dd25d60798aca826713ac26c40ef862a0f14816838d048e20ec57e80ef02650f4e18a838d07a525064948a30926f3d3c33a492f83f20842496c3cd200124a637f8da8924715dc2b7857517b119ae3358e11099233ca0e3c09d032e071a0c6c2950319121e233848692330e641f0490b8d5224a20c6c46909be065c0c6854880e7145c354856500e50c663818be280e70f2c0394127824e0c6247ac2951a59239e0fb816491af1424461c4e10a7123067768438917709a430288ae8cff3af43d342558d3a0952232c5b50cfe1112004c00908c91e2e004878a8ef300243bc416f801205ba127c009049d1dee004877a8f7700243dd471580121c5208bc009022d158600485608ab700242ad445b8012116a0ffc00903fd133600484cc87c300241f0414b8012052a079c00901e508b6004822c89b3002426c41198012046210dc009043522ce0048c829163002487a400d80120032457c00914fd22960048d4a9143002479b48938012408a440c00919b90aae00482aa90f70024801486f801235d2431c0091cdd175600485d490bb002456f485b80122db211fc009047d1a0e004868290af00244fb48518012277a426c0091a012126004887a908f002447a483580123782412c0091a2d208e0048d04904300245e440dd8012037201cc0090071139e00484e690173b84772850d1d5d201e26d86bd0b223a1a3fcc6ab07aa088a3f6c86f20151f0e118810f20c21fb43f888190f2e0cbc198867f21511e061e885671b8906e608781b907010abe02e8a08855b1a9c1568693055d0ab60048e9f035e358423f855f0c761f0c10d82ad0c691c3e0048e9f1ac211fc31d83b9179218d21a3c2a90f020052157c0090c7a1fe42f385990e1e0abc1a347f987963c22157c01308620abc1d8816e8fd31a8c2d3c0090b4d074600481d08e1f157c38744f18abe11fc31f8d610aae3f9427881b2884700240948a04864309ac190432387fe108a0f5c6450ee501ce11180d480df19146bb4065820e07aa004c00906e201cc03788d70c360a2a004c06506461bfc004893680cb26bc004888100c91f962ae8d8a8fbb14f424247d787ae02b432682d6817702ec03e47d38fda164483a47d1825a0f547ee86a106751f3e20f90928f07018481e414d9026207456287830f2e053218ccd33036e1f3c18c85310fa2235c3f247d1873234cc3508629079a41ac42d84d701b6036473547cf879a049c1c7906b02191f36318863705e63d323e3cbbb0dfe2ef23e1c4d5216d0626324842d0ac606223ddc6a70dc2303c73c454f8dfe153a3bcc0951b59198e591877916591116222810f0cc51ede1e483bc88cb139c284424f849e11923d9c7b31e4a12dc79347b3897612d4795416f8dbe1a8c27884ef007105b60b78e2302da38120b7c16b02de3b423d8cead1e1a05c4707478b812e26aa3bdc00d04651de659e857516491dd62b7856d17b51dce3548a908edf0f141de476b805617823b3c06f00a62dba10cc35f04311d9674a80008eb3016c05741eb884224b40f545f18d2a1a7c2f84757815a1934712474d8e761644851473b8bfe16447c2473389be15b43fc47318bfe1482041c31f010506e6797906081fb06e48588ebb01fa00d406c84550a511cbe10090b08e43184445942cd808e43e48a04245848a13d433a8be912ca4144166471f8fba27fc526810516411c6e016813081ff056c07f4545832e13742a283a68ac303344ef85608e2b08dc12180388ac31b348658560828b08940a2826906491c363868a35020e041458f470d93fa271408789d88dfb0914701466589f63cbc1c046639e5e0cba0fec6950d1a1a6c35081fc8cbf0cf42ac465d8e02311232dc703189d0bb64e08c5a822f045c092803883e707cc17640c785d2031a32cc6a92159195e23d907e8ca703847a446398c76198a2d8c0330b6118be25a905e84eb1a2413a41418c9a05020d1c6c9034500a60fb80288c53158c426461f8726218a309c2211e39181e06f8f428c0b1b2470645e58c8e25522f0c55d1a910a060eb82808bbb18f465745d98c763f6a2ebc08b1cc10ce630c83388bab13a438d45d38c76285a2e0c64705ad16fe1758c5e8b63007c54045af81c6342a2d0c6df1215162e18e8aa28af7101420785088aef2f5c5ef857117b9156e318863709a2268a2a6c1e91ea10bb6176914a83ff07fc6f045278aa21d8a13ac6910d3e1a5c13a4525880a10e2290c7cf1fa5145e3238ff6899b19242168bff1f7e1a742ce8fdd1a9a3b521f0c3e1199512363618ea904de3b22243c1950ab111ce1e88ff0830f07ec0c3447187ae2d4222dc4c7001911265fb8ad2888f10b45694445821e13ea212c063215e09421fcc5b31cc60e021f3cf9b1d3a0afc7d643e58afe069a166c2d7059a0f247d343e1898e0f3c00683fa8753185c57b4303860628cc72843a5828605ca1c0c30b065d0dee141821985ea09b2060c21901810da61f4831b1ad902f631e80bc86c7)) (q (ReplayFast.packedGroup 6 0x204c76f8b0309ba1c42530ce5d0dfa1c0c76f8a61218523de50d8ffe81df049c1c680ee8a8b31fc5c68e290a89177e14685df05050f1e52a8a1b0c8a363c1c68127079a24b40fc8fff15fa14ec1e388f685d70f3417543c793f6161a077c92d01de18440fc83c70515286e52a856300dd23de7ff833b0d421a5447b4075943601d252aca5514fe062c0034a7f879a0e3452a83fb14fe27ec26b4a7f83162bf252ac3cd071a40ca4f8c70316c927ae0bc8c3502bd15be4f589f10ade27b2312c625006a122a526c5071885291e692908e82672e0409980388cb31b742cf8658872f00d421d431797221c045c1412f8aca159c21a4127871a0c5c09383cd025e0e5a522cb1906c9290e31f89cc890b36c42424a35890203721e3c2f507e500661e38018872f0c5c0938539160a186c1cb4a338e0227c24e6c5630961172632089548a6f14dc2e485cb1f8d14de7ba85c71ef90e46787837a871f0bcc1584317879a0c5c1c7838d068340741a0406180c210ea18bc31706da0e3e1c783170a6e0e4447783979f22108a1c7c3170c3614da18bc31703160e3c1e6833b0d2a0e5c29943e19a360f82442c49f1e310c5e30d853285d7221418b837a85d3038c4e642e385c60bac1748f9e92473dfc20b454594be30a45e3854518ad1dd606b82108aef248c2bb877517cd22264449084944f00fc01e800086f70dec1fd4a239aa20fea50dc06100c60d02097c36d1fda04bc1a04a1788860a547ca49fb81b631e200bc207002e036c1f9423d914a2144488400982ee26d421685630c922f14712805b001208f4057440789c6264c2038558838f191c1348611038e0b5a16ac09701260b524ecc3cf1fe1092636f8f088297052c124869f1431275621687e49327138c54487ca819303241c9467b865619ec36a41298fa23ae4215812892b31d8c01544f58c2e13d2122c617048903be1e380ee8dfb153c7ad43218b460c8232bc37313250d1e1e483468c97192c37e45b18abe195a2cdc0350b61094e2cd82528c53139431449078316076c282813490c7190c6e1485787120fea0a7c0e1029d1236305848c853f192414f44cd81363612155c9b5099908fe75382aa825308fc09446b58d6a0c2483786d48cf319e448345138e6a0b5a1eac38d079a0fec0fc861113b10eae20f841d1739032606487d087270f544ac42478286144c1a741b78726215c0db41d1861a0eaa0dbc86300660742091c247024606da41bcceb1d850f5e1e085fb0d2620dc27340738dc201ca12bc3d70152095a4d4c1af1346155c35083dc934706bc2ac4237804208dc64d46d3879e18063238f228be3393414545b5820a30c2211c28d05160a2417b82f513a908e609482470472108a094c3d5199e0d04094885688470f542118857067515fe33e85b488a317c422d8232848b191c1224431821e3e0a007c9290c0227ec0078928877b19343b941498b2e1da2007c6d3001e05220e3c735050d063614a809d1d050526369814915a6190c354818d0a06245a0c6c9a3031a1b4c58982490bf605242cb876915a61b3c09b86430dfe0ef433a86671af610c40e343bd8d9e04dc2fd81490b2e1da437f8ad30d9211446bd83bd038f1c0c8618d65118e28546048ad1038e2ef21dec4e10aba154c2ac89a90afe42d20c6c1490da60ef40c689a2877b2c4c56984330bf6190c5ff83c1078a295433a86670cd233a434183bc831b1b3c09b85fb0292165c3b486ff1626092456986430a5a19d43338d7b08621c0c72e90c31aca231c6048ad1177a063461e49a381ca2812218c4e30aba154c2ac820108611b4e301854e829305247f0418d861206320a4c9a315a6190c3538149122e21f433386d294130c2c07946d3894e135a0a4c9a316262b4c20c813704921b3c37f87030da6231c6b281491779281637f8703170927fe185844492330f042fd891893fb1b3c29d49d987e62716133837e9347153c3edc60312511dc610688928edb165c7548405167d1da62168c748e9f092c11d8038861f1a9c36e85991265054e1c383f102a60d92072c30f01ca2fd2218c58916721782214cfcb0055094e2148fbe81cb094c07286cf061e04dc32183c10bf614ec29c8bff085a06247f185bd1992017c3ed88a51c56056c366836f104221f2129c6cf061e094c32184310a6515861e085fb07c110c61e085fb17fe10b40c485bd0b3a045a135c4d501b9094e18780e50bf6094c218842909aa1582129c38702aa190c2de85dd17f60fbc832887c81cb0c3c3678ad31626018c2cb86cb0b8a190c1a183c10bf627144ec89fd17fe2cfc428826b04e226a44d1803904a616043f18b79157e1db4072877108a60d7c3b4874f0e7d27f622489d995a6165c2fd8429180127164e286cb0bf6165c22884d6938b17ec365859708a22b4c5898063085a10a429d8561878221441c381551ada15841f889c4915341144994319878a22a2187c30f06321bfc4ec49fb8dfe1c0c63349f7908a14e24efc4e10a5127665f5860118e10c662fe860306310f9627483e493ab23c433a422b845618d24e2c3c101b9270e3f28f3d0f95114633384510bdd26ee1e085fb161e03724d5c4e90afe21124d4c6a90dbe138c351405380a614224d1c6a909ce22ba4c6c6f10ce925d62c482010ab117c6377867486cf018c7d7430f8bf60e147c3880906da) (q (ReplayFast.packedGroup 6 0xd161f488de85fb094410e8a94829718fc2b386dd07962ac417e407f800e1f6c03f892d041e01c2043d0e107e501fe0a586a900e2021c2b383d10d9e083c32281eb08e6088c1a28fe51a9a01fc7f6875507ee00942608abe80ff19142b380a303ae05e4258807f1fe640bc4ef437586ea3bc40f88f4486eb07a40f68f14868f3b0413e888119950d163478e1885fb11fc2a3408782961aa403883d10aca088c03980870526145c0e289d70049052e038820f13f9021e043807101aa1bfc84b8a3705fa0eda043c11f116501c600386b50fb6001c37f80710626052c32683cf105a01c42b186a90e06359437a8ff1177a24c40438c4e82970c4c038882d0296268417e8a48810f065c39b80871a6d0c4e36789a11dbe1e746b242fda18e1c0c38b414b876e0bf41898071079e052a17ec2fd13410c4e4d086ff146e08c427c401588fe00541a3869d0e1d01c62d5800700e20c4c2fe800f023e19e2189c31300e20194117860306120dd41a28679023e1c0c2888c048c0701c44f8414d829a4212189c81f00e301c4301800f0d9e047c37f831280e301c435ac9a106ea2812098c05f158204c2038c6ff00ca01c411784f98e061b3c5028309068a1444633811f1cb9113e5a28e7280e31bfc5838065045e1074038881910a6350436a42f18c220f8212fc42109f108662cf88ae80cb367c2a787db00c9047e31d872080cb1bfc12f811f079e1bfc4a880650e06191c34385e519d60bc41cc8ea507c21ec41418be703f20a0411b80b10c221074296802318ce086461e8b4908ae110c4058fbb06523d92178c6cf0df61c0c40d8a1506e20e1408286b51409047e37f825f0dfe254436787030df62b44118809d17ce107483340659b3e1b3c37e806512a21b3c08f8319041a1bfc2278231146e191c68d8687079e3a9417880dd046e2b1c31c869d1736208c42a444f8dfe1b3c38186fb1dbe3cfc4ff8bbc823f047c4a8800705fb1bfc36787030df63b7c38c879c823f17ec007863b13a501964a8806506f2113a032c95100ca039400386cf0dfe1c7c3ab8ede80cb001c6cf80650bf6003c31d86750cc220dc05a86cf0dfa04d42fe82fd0dfe000412f8a37013a2972032c007125a367c36786fd0d9e1bfc12f8065023d2546367894f800e231a3b3c76700ae1f9249bc6111f0d20de1e78955106e0b3a426c037006a008c426492d8dfe17da156c5e7055902f636e80bc80df00c4037412989c604a2203c55d080d23462ae899290c714b4468410d8b4a0432360c67110c505160038144848f1b0412347cd8dba1f3247bc00715190ab636e82ac91a314c403f48b38d5e1b5442788150dfe22cc1b18adb153e1cec55548b3968e001c58a873b160d210e0fa87ca903f1bfc58a481b9d82408442340659dbe01946b2480f9cc6404a350c0950132155a2d0c5a109d21a8205ec5e7017a0c3c11e47f98fca045c29c46a186b614a21e6c6cd079910ce1c28ec0847b10cc215823c889f1bfc08f4133826600e4350844f0a511fb61f48ac68fd30e1c5fc47d187a209223d8c3cf1a220b5a3cec10f0eaf240475986d48e332cf41ba8b848bef1b3c5ae85f68e23401c653406580ca19dc3f646a38dba1fa20b7c8a502dd140628086a2895b191c1788f23095a0b4a33cc703180500264ea80088c5b1c643ce46218ace1d5a30fcbd117e517562218340890b121409645d3813a419a2e7c46911a10e361c68c728b67141c27a45b18bfe31922c6c4691e491516010826c8a472d144be85a88903093471243d58eca3ada1e3c01d078d0f3652283be878f00c421d8c2a874f17d434e8c268727065c2a4414b8c7e052a1c8c98f0bc22a842918dbe871f0c0c0b58df6836f263c0db833b806e0cea1c6cbc1052a2b520b6c16d0f610e0e4ca8bca868316442e7881f0b650cee2d2812c867318b415b431397de2fcc2fe8bea85db18fc65b838f0c610bae314855d0252197c2408d0884bb09fc4e942418d8629c211cc535129e14ea0dbc4551c5e263c06d822a832b18445c7859f0bb21984310414b8dba1dca096c63b0ba618c2094c0350aba120c32f41278b62157c5a0803882473a34841411f8e062852086c47d196d03be7ae86ff04bd03b63808c64819303b44fd89510a5101d655d855480df0f9451a85d48033270412e82ed0ada3112003c38d000e2a9c00383cd0681001e00c81270d9a25c400c8007071a0c4c1c1853a80330e3400c83cd144500660868019000e187c00c8007071a0f3411c8241006e0e4c037401980320ce400c8ac3000e0e3400c8129023e14ea00cc019000e0e341e683fb019227ec0068937071a049c00380c9135e01d2064cafd01aa076c3fc40758bf60f341c68007041e0fec1ec812701de14ec1e6833b0d2a0c1c350820f041627ac00c85650fa207ac3fc807520920f5429481950ad603246a381230e0631da091c6ff18e62b546378b2917810326064881310362064562880f10a616340918c6d170a285435783770da9048e37f8b83074e2eea077c007041e04b429d406f872214ea003c0071aa224b2003c007135e049a003c06f11ee001a037ca55021a0e34037884302960f341c68a5500de0f1c0778843021a0fec0fc86451b1e286c21182eb11ee048c0db85fb116608bc57e833b066e0c1c4a083d914c2151437e87110cf23b7a388c593210a) (ReplayFast.packedGroup 6 0x8cc05e86170c862ff45ff8ad710a200e442d8dd50722056c7158bfb0afa385a05ec6cd09c61a9c31e8599017a0c3c0bd87cd09061d3a119cf8f010606240dccbf509c6192421685391e661f9443187f9024a08ca0c4cf8f0581020e7c78083118d045e12981170311020e172820f1f1e0b94160870118b6298c18c8d9f0c2e190c1068bcb045e42c404181b91859020e125823b17fe045c27380830e9d0b967c782e505810a7e216829e85cb04dc3808c5b143a298c18c8d9f020a2f2c1179071208e0e02160c06f0df908ce23d85fc84570b047c5421984ea124c2de419f8992156a0c3c60b0db505c61288e730ef904ee79685b6810b2abc0878a24800300043b282c31d8901be003813b00de3e3c04a80851e82247443f81711366346c2c988e3078216ac7ab88bd07f20444080810b1136256c1e88e8482e305c41e7892082e3001c471887f0782007401785ab1eae22f412885f50b1e0fe47f681711bf1060e5128105139d01be03780851f1e14ea0aac31f06d504a623c84c7045504660ae81fb0306360a037cf8f00dd02ce1f483c510ad01be18c8119010a04ec2d5837100de04a429c847309c2001c09683fb0dce1dd481080b304d611540fd8844825b066c314412980de09e2059c6a90d960bc4308893709da095402a88f680df0f4410583fb07de09ac10583d107f60fbc06e85ab0a7201bc2d5812907a20fec10580b30a2e0f8433880488167138436686a9000e16ac84a88c71cba3d747e68b03046211a40968049115241dc1728fed016623dc1418b7f06b225e4245412d8c9e258426888891b0617ec83d406f84160f441fd83ef01ba15941498ce11dc601ba094c00705e2184449b84ed0cce0c840cf4119810a0dc40aa8119063218fc10883f106523b040db81fb03ee060c4fb411982aa02141b88119043204a40fa8f4082530fc4003863b1d8208cc0fb818306ca2fec13087bf025a2134242411982aa02141b88219023206bc7a0411981b20464094818708aa26aa0c3c187108508660aa80850421046627186dd0d521b2c13481190b3e162c094821914d60a0c354876685cb159409587831fb90556354856507a2088a03acb1900e901be3668007062a0f941e890590d5224dc1fd83ef01ba01bc2be88d10b421c4c2d48b450fc9032e11880ca829b107c58440cb8bfe175205ac41d0a421cea042cf8f010a04ec0b4834306fa1e7c86d80b5012600c4016801d012e00bc00385ab135a346c7ab8251117a397c49a8e4f121a032c0aa8302810b02d401785ab06e20212065c96f1332238c06780cb003a00bc2d58443029a0f0c7ab82510b1226fc2b88f66829b1af42c8891d06161ccc4c08f6d0f9e256a088c231029902d609d80b5000e16ac1b88f8f041e0c641b484f9010a13c42d383cf0c8e3b042b083d9118e1bec0878a31083e180c6328bbb05ca3edc117881302220b3a301c41f0e0231f43e984fa8b4f231c37d8fcd021e08c4172870117e6107c2d342e598ca2eec172859107f1169e3808665179513c67c78ede810b001c178893709da021412844ed8c2220221e9cac711a50da605a833d9f1e14ca194c6cb04d213b205ac18b027605a41a1837d0f421c8c1078371065202d41068319067a42c41e9433d841a14b45a487e5093a178205ac0b5079e191c76086d3046e1fb205ac0070a62083418c85ab0c0614b4377833d0b0200647e688c70df63d74118809d032202d219ec4e30fca270c1b48eef1b4e0cf2194c531027605a41a1837d0f421c8c3cf90db041e001c1b886dd063208342968b4909e20f3c14981eb09ae006485886390d3a169404187150302231c2d383291e62243477c45a79d6a243475844f18c76180c10683190c7614b45a484f121621b742b186a91a86169a301c5ab000e083418c85310a5a2d244e180191f9a231c37d8f5d0462027405a913f04ba39c205ac169016a02dc7488001053237fa05ac0b51ce10cde272833681db03b463e45fd815e2732009cd6104b6004c74f82010f1516c630f8c7c8acf0d64141436989c601d2172c5b117c904ee74680070dfe04ec3678703118e0de450a413b800e04ea121c05f04a1065e2ba8c3882771bfc09d820f0486065c36787032186231c76f8d650f862b420cbc13b041e090c07286cf06e2065c1b484f905ca0ac438188c71dbe35945688bbd021e08c433283f90842163c2c98c09002639720cbc13b041e090c18c87030d9e231c76f8d6515a230f45de8231141104ee37f86cf118e0c641078243027628dc1078371048614b407286cf0da21c0c8618d65187a2ef40cb84df06160834858856707a70f4c2d3c18b030218a41b2818304ca09840f08083203203722b3c58100ca02dc604809d1cce399430885770e9a319a09dc52d0d9e231c51b84e30aba03942d58703187a0c641068075036604ec4948033003e1f941288419126e404c3988c6689f30c7413088fc89db18444e342198dba086207fc4ed01fd090e121837107c1090e1b884f906e2090c367853b06e2090c76082791aa2145a121cec107e20fbc68d83cf04d6083c3238065046e090a27ccd1b1d8211ce1f783f104d50f4e1f7826a8487090c139820d079e0c643238ea51a363c8c1f780dd158e18e434883d30b4d0ede06b80d90cd90cde213833708fa248a086c563021a109c23e82c90961))))) (q (q (q (ReplayFast.packedGroup 6 0x20e014850b0136022c0a38f73007a3afc0058e1b01be02ac0df8f350106132420685190a3e1de47bc8efb05b20cf407381f10bb635c439184bf22aa3df43d18f7a8107386c28581471ee600f475f800b1eea1c24172871d2182436c64980c501062b2422240ab9c36037c01e8ebf028e3dcc026800b01561c240f18280815700a401e8ebf028e3dcc0268b9b0a32123c7bc80a119fa0cf2014c147007a015401487b50e1100a601e81471d7e00a479a81bf00aa386c7b9804d00160a042478f1880ab40140c880550a7203a40554029811600f475f800b00523bec07380fb1ef207c443782d90f6a3dd4041850d08aa35c207ac80d0a1a1d243e48c92805303d4014445581c23dba19ec03d1d7e002c285851f1a3a3bea199ce1b1e96002c24c8f6e828f13040a343238f4a386a17cc08b007a3afc00580e703e235c416c877885df2e6c4f488728503181c06f8cbc83db386c005808083cf3df41708f6e807b00f40c5823883c7123c248908b228622c47bb41d98666238201ec00b007a141c0ec8b9b13d23de42f0901d0e1215dc296856e83b300f478c412f85861c4203ed0530c0d00f624784f30016359c6b4901d0a0e386c7b98043031600f47ba870906461ef4393807d00cf038c7b7403d89fe141c2b184c30c8a07ac0ec8f590eea15cc0fa81f9000e20b476087cb025a33bc80f8cc91c4a3d345c7400b83c6386c0b4803d042207dc77d816b1d7e07e43ba800b1cea359c8458007091e19147608907122e3dbc0338839008e0afc7a58f1b1ed5019e0b4803d042207e47b881e31c3607dc77d816b1d7e001c7b782df026a141c7b985731ef2079c0058e7501be019c045872d0e521c144088cf7097e3dec3388f7c807b078c6b38d69007a07640ed8112807b359c6b483d103da00f426b84a7191500f61e881e31c363afc0b58efb03ee002c73a803d01be05a426284c309823dd47bb81650a1627cc17784611ef604bc0f280f520ee0cf4574412f8c2e04ba0b2c06f02c907b60b481d683c705a4150901d06da02ac0ebc0e901f3078c29d40e984721d443498fdc815708448458a690fb1002e0f682810156002c8028e1a80170a042518f77095e123c0f681cd1e6a075c75f80e903be06f40b48d671ad205ac77d80f900ea350c7bc8f711ede12dc29f82df01c6002a140c1ed03ae3afc0ee81df1ace35a487f8e1b007e2e6c7ba84d70982131c5cb8f771efa3dec7b785c70b5d07b60b4821121fe386c03390511ee6079c0fa81fb03f207dc79a8f791ee23bec046816b1d7e0a047b7848f0946038c16f8f77080212dc6f482f880eb07dc03a40f982d207dc0f68f7900eb371c28e80f900ea160202cc05903ae001c8154449800e04d2222c51d1df510fe1858231210a0a54288881306e22b145ab83fa87f33c3c60f43e5841e3fb20a5c14b01a90f560b58710879b185c2ee43c393f62acc02441c9820a072432b41c3820a070a0adc38502b50e5e41285e48723246c03f870c871f16ec21a43819476043c5b5437f821e04ea1bec4c50ff50dbe27e843a86d70e3c000c00107a90da60108f5286cb229463a43458a7a1602042c08514ed0cf61f483c506360f341a2426f8b2e182c361826f167d0a8e1ef82a28673213c117903e86070c0c5ed43298c36064421143218736186c1f0431587361a9431d861b061f114448b4307891a2c12181c70117b10b96513807c8563289c03d421d843a0ac48598b10853f08740038250850b08c4655424f879e0ef2125c05b1ffa3c846ec8248848b127c2504233803e0e5a03cc07908ad0756033806d1c4d06265888284824f00cc00f825081073dd425d8f7880df3e3c29c40539fda0a840294031800e01bc11982691e1e1b2c04180951e820f0401681890c1a3aa421f8031067e0c1c2968d9f15a604dc224822f0832049c12286ff1276261c0ea895e8063062411982690d961834754803101050916471895b088a226a119c08304660622037c24500de0dc4134860d06fd00c6067803108a50916041806f0467179c70a406f800e01bc041887911ba0de44d24083800e020a10cc4eb17a614a42658586817b214401c824f126202f20dcc3cf1e45055636681548107020c0c480ff826e091205ec31f01fd02de89f80b70519020e04180bd1f1e01bc1b8815b17c1020e3818f8f01062f9405ecf8f06e202f40adc15b02f606e205ec0bd00de153a0adcd9f0c2e056c12582328373185c3218ad7063221f426381b9058219b4559826520721fa41bf41b9826e367c12580af0372190c30b89d30ac60a7a08bc1170b3a1da205ec083017a08647c7806f18c20dc456986091626018c119c2690c0a214460e874e84333e3c0378c6102b7185c3218d9f10fa131c0ad825313a5056e12586cd0e9e2144187815b15660dba05ec0831f1e01bc630817b017a3e3c0378c61037214ca0bdc6cb15a6182411940bd81063e3c61d8c65088616047c7801900de318409b8643159e185c10c86430c2e2b5c18c8d9f10fa3ec4125817b015e3e8415f8ea08107020c1b88189017a0cf409b82e4824f190c30b8ad70e7a049a172c6430c2e2b5c27486cd0d4e1b7c18c8d9f10fa092c26382c105ca165c45d42e58632274c559866d024e099441342c18b321b02119c2690ed905ee14e862b0672290205ec08303121a9c36f837109c6) (ReplayFast.packedGroup 6 0x284152826a81431a341e490810f6e13543414015802a0f24322855f0dbe154423b86f507921a341ee8e5b106a409200ac55f0d4200542af86df079219145588552802b00540a0802a81071ae426d8e7a8103190c3538617061d01d6033807501020dcc1bb8007167502060188a131822001c4e8407580ea019c1b98371142a23bc507808113da1b6c3628a030d5a1a3c43b8055142216541f089c9004e032c4f38a0d078a1144852405586e21b6c34880310c72015426b40818c9e19441ca8a1080eb0dc436d86c50a6a0dc4003806713a223bc01884230db61b1459281430d221a3c59b8b0102c601e42218f290bfe2cd43b4808080cf00c40338075010602845c1408380620de404140a186e21b6c349803111de108c05086f305424074284904e814300c41b888ef08460fec0fc82110f4a40740744083800e2b9a03ac701000e01d40414099806201fc0d24083806217dc5c84075800e01d40188b8715e200c41b886db0d8a2dcc35688ef17160f845458b630bfe02d40658b670c9e02fa040c643121609e203ac07500fb190c4e9407580620dc439e8fed0846052411c40678062277438089e280ab2c144b8861b08461a4c11c8fed10b20782028c70113b500be0178097003a026412886410c6d012e01b802304a1011636186d91dd2061c246806316b500fe6bf803f06422ab201fc2bb09e200fc1e2804501aa3b7c1cd8f0f07f60ca44974045807e255c18a8ede807f3b7c5d1803f184218ec39084f10736186c2118191047100fe2788b69184a3b7c1fc803d8b2a1944013402985120bdc8464027852a0c34151400b8096386c02280291eee024401e8ebf001601447b980270a1601547bc84b7007e118c7bd851f1df6039c0f880c501f500fe02a8f79004e00f475f804b1c3600fc022833d0bb61c8c0f64055804e14640224027808a00f402a802701063de202ac04500aa114c207845900a23dcc0258e1b007a118c7bd8b9b0146051a013c03d1d7e012c70d803f03da00a47bb84b7004e01447b984010e3a1ee4236853d0aed009e013804480ab130c0224051808a0144285885e80a301145cd8045091e01446628efa80a3011402a8e75098600a47bb8051014a3df425c804b1c36019c07a8f7880cf012c70d80df007a3afc01f800b03e20be45648f350e8206fc821405589562e6a028c28b0097011401e81910f4a2e6c11c82cb00a9011601e804500a2012c0be82a103ad012e02881bd008a07dc7ba803d1d7e359c6b48e1b007e012c23087091ef606043388f591efa019c5d68e7500fa123c25384a9014201d40f28d430e523de45748f710f5e0d0c0f9407d9ad2359c0288e1b00961c247ba84611ef601140fb81811eb22eb473a81bd0ce6242c1c78332809700f475f803f009600a47bb8f750016415a028c04503ee0604108404b8a1601140fb818102c9011604080450a161e9401e8054808b020403e803d1d7e00a47bb8f7501761d046e686e50c5e14f40258f790a7e3cd402881bd008901460fa8d450369012e7ba80291eee100c25a8efb00fa030c22680bb0e82373423785950c3a18bc29e874708d61b9485d85c5010207ec025878b1ed607740f18f7100a23cd40da872f003e00d41e2823e80a3193c0148f77007a3afc0058541074625b40ce86bf069639d42e880510ac202ba0f1c4d3156507760fd878b1ed600f475f80e7037a077479a8c9f12c23dc20eec1bd007a3afc022c1cd1cea3dbc02280e10141012e7ba80291eee100c25a8efb00fa030c22680bb0e823734237861d0e8e11ac040803d1d7e039c03680911efa14dc2c186550ca23dec13f8f4b00961c1c10981dd1e6a07a40f184c5108d078e7b883e307423b0415b41dd80da00a47bb8091007a3afc073840300961c1c10981fb096a3734237861d0c5e14f40898f7103de0f8c1d08bd52162007c1f2411387722b1a05dc0291eee3dd477d807d0186100c25a844d010200f475f80e700da02440059069101a153482083431ef23cd47b88095104214dc7bd827f1e96012c05d846f0faa1c2c10b8d251ed502ee04a8821005202ea061c03d1d7e039c0148f77080612d400587c10f8a37342ed846f20d220342a6904106863de479a8f71012a208405dcd250b05020677d8f7500523ddc01e8ebf0016386c01f80c3010202ec57640818186020401e8ebf1c3601f477d80e700523ddc7ba8403096a024400584611ef619c47be80f51ef207c440687410e9237343e4846f089a195407dc0671ae103d601e8ebf01ce00a47bb80910016359c6b489e90956129c25480c51cea037c6b881ef1a863dc2061cefb1eea142c28680c31ef1020601e8ebf1c3600fc03e8efb01ce00a47bb8f75096a002c7b9870901ea03ec7bc850b0b0214f431787d50e0a020203ec03d1d7e3bec07380291eee3dd425a800b1ace123c03e8f73092239d445f8e1b0e1203d47bc84c501f6142c804824b050503ee0268c9301771f143e485db0e4e02ec564407d9df6123c7ba81131cea0c8c06f803d1d7e039c0148f77096a024400589e905de3de403e81f108c203ec6b841139ace35a482881df03ba1e9408941478c1e14ca07dcf7b018b19c40f340ab92ea1602041c519099e135c2298dc10b02157c2bd8b050a6500a60148e750982128c26b4029828e00f401480830322130426b82cb0471)) (q (ReplayFast.packedGroup 6 0x55639f80310eaa1b7c36683430a1617140aa8529205e00941aa8d0d0e8a1cdc10a875305ba43ba0aac6df0d2e1b3428c8763004a0d544b085f880b30f3c02c82d682970f3c0a5864b0a0605fa0a5c6970751043680e8508817b1a6c1e783bd063600bc3238ff70a5a1dd40fe81b8805f02f4017405d8d523cea017c64100ba1a7c017802309c2078408682fb13ca18c2086c64113b103f632086dd1fed00be32086dd1fee017418e831f0c8200bc296869f10ba18dc1c2881a805f017418e831f079e190401782d5007218a42708fdd079e190464d402f80ba1a7c00380fd0bce00ba07ec05d0d3e0c7418f80fd02ba0c6c01c810d0296055434f831d063e00e428c8bd3099607ec2c3415d8c820f3c27085651fba079442e82c90c6d043602e810d06a60d6c760410d821a017418e831f00721a7c32086cd09c214a4206855a821b017418e831f007204348454133865604e207ec05d063e0c7418d869f0dba1b3427086a9012a00e40d0820102ba211409984050fca3f7407e41a180ba0c7c18d86410dba3fdc0d94155879e1aa4281883e80bb14b436e805d02aa19041e7838514723fdc40d4155870a055413983e080bb1b7448885a5079e0174490871480bb02f432086cd079e138435482d50d460e142e4805d107a142205ec3cf0d52141441f402d834200d400f802d00661a9c2dc80bc8343062c2838448812f0c4404f40938782024c04b80950342022445341b199f233ec37a4175828605d43168350835f203c7b441a7957a194455c41a5953a17fc56a419d9172003c84241878e02027a0bec41b02e504b600a8563025a0024216848082e728cc4f640558c36015206bc0d7085105be204836e823307e408c410d8c9a04320a5c4e3029503c607881d8815f1ac40574117936a045a0b2c38b09f104ce3648132828b17b40a240fd8e5e03f20a5c03505d5027631d81b6808b182c321809d15a6052c2158044828f2d7c3808b628273004c4d08b3a80270c8400940b78a0610d204ec6c30c1e1b6c589825304dd004e4d08b3b0c3602744d08b3b002642cc4b285dd0c76051c46c8f9105120c5454c839b0516127412e401393422cec04e9011160218ec0a38b3711b22cd42ff831512e206dc34986910d8a2c9422189d31fa2004c331409d9172268459d809d06e2186c3a880750a5e1b0c2988b25166e2c0401f8139016d027604e8b37028f26847878b3a816f2cd432189a102ca2cea04ec5c51172268459d8a6f02de2c340b9809f01aa28bc04e8147167a19441e2861b12e20e6c05b8695065240840dd8e9c82e722e44d08b3b14de3e3c573803d167905be4d08b3b0c8a059659e81651f1e2b9a0b2c8b90ca216544d08b3b14de2364013809f0d4a245c30d839b08a1051e4d08f8f16750426018807e819b051c4a7409f8f8e005c30c809f07360424827409f8f8e027c00bc7c7176a3e3c00b409f8a5603340b24017802e01fc5dd4017800e2bd430d839b1a521b1408489e7002e027a0b2c53113cd03365d48b9502d2244c32186151f1e2ffc03a8b530286052c5db8f970886001c5fe8ad715ea00e40b2878d0cae28f40668e09173e3e3c3218b931772166c5d78add11ce16320b2c00715ea2ea45a987990fe6091c1ec839b013d052e5a1826f1d910426297839d02121b5c3a84109975214c401f800715ea2e541ce8f9111de1b6c5a98bb70d261a4408487e71c163f0481d8bb521222e7a084cbbd175200fc26d8b950fe63e9448185910b2a2ebc5da8bb900262bdc21b409f97522d4c0a18fc902e628f200bc71713ce052c5a98ba90286244c1ec8e89069e1e6c3c78e7f0cae00fc51e80171e2a2ef44fd8575175e138c3e581a7039607fc06e8eab1e060bd478581cd0212002c04f8e54829700c41b98b528293377c22f8dd2828f00c41b98b8282830f3c41f40fb882640a207ac10514ad03a6247806481af00544ac40cd8c2a0aaa028c05113a1032e18c807e818b0a841b685c280533e4401440c388360c0a05dc8b90ca22d3205ac38115dd02be35b86bd1889028630b84f505420a32015c0cd019e19b200ac0150296028436f855f0c8a02ec00a802b08fe02d4156829f009629ac061402b81421b7c2af864501760054057804b0056031429383c5122e1a3441d40c5802a02bc05086df0abe191405d804b105a030a015c0a1002a1b7c2af8645017602bc025802b0ed6030e32288ab0eb212c2057c6450abe381a050c55f01421a9c1568a1909ea1cf434e869f0d221674613816f0362312c68940a1814202d405740bf8d1a0ecc37a40b58c8a157c23f83a7069a18d40d7821a815f191405080af0abe0f14416891713520f1c346876f07d609aa057c0a10dbe157c32280bb0056154448b86ed0d1a4092050c3c50dbe157c32280a108fe02d437a80af08ee1a341ee8835077d02ee3558f1e815f1b7c0578554816b1b7c1da85510dea1aac01540af80561a2c78f40a58af20aca050c0150c8a157c36f80a10dea0ec41d683b50aae40c468984e309de02bc25884d50876008405240af8abe005432280a10dee1b7c37a83b50aae40c468984e3075a0ec4057802109aa0296052867105e60acc8088532814b344c34e855f0aae1b7c12d820301ae11d2050c68b1a260ee42af854713461bb44188210802b0054322855f07921b7c37a90811352) (q (ReplayFast.packedGroup 6 0x19dc734400582d200141e283fb07da08440398238800b05a40028001003a008481a80870282047c04e8093011100860b48001003a14ec41e805502d2000400e8005007a185c29d8047023e021c0a0809d00a6040c31d853900ea142481087750ae61de412c89b10a523034348805d004201e47f582fc80f318ec14187770ce218ca02ec8a114a5014e0b488c2808f40d44618052807b007408f863b08460a8480e87d913a5007608f8f8f0ea2186c0818693209e108c42c845105421422002c0010dba18ec48581690471000602a8169007a011c30b86110002007400280790a760f441fd80550eaa05a42b28517011207ac46b844f0ace017203cc00502d2015401e8047000201e4044801d012a0b2c13c40958c2240842c2809382320842044c1690a7101e601e800b82d214ea002c16900aa00f40238001003a185c03c80050d520e4467c400582d201e43ba902100aa00f40238001003a1d5430886170a7614e427090330de60f3c1fa8509056a0abc2c281d500160a0c1368033006e084c0028b45044a357c0b6836b091e146c1ba823511f2024c16f82ff0f0e1e1463d86e50112387c4258e128113038c41c8fdf1d2d002e0b4902109c214242c28775056a01543aa8273009605c4309800b0066084c10f85151abe27d41ba82350bae19b40b682e30112024e7658f0b02d63882044c1d5011203840718dfc81130c143c4878514ea204406387b280f305a402a803d008e000400e87550c22185c1e8853b01f207ac28b8b45089e0dea00ec7550c22185c00e807907ea02240ed8075810e01d403c408986d204d41bd8ac703d6180412140798c22185c1fd8ec107a20da412182830eea09b200ec7550c2e021c03c8ec111e231a41b4819b04860a0c132801d00de40846ee811904d609e200ec01d0e35021e354853a80f307e43aa861700f2021c6a18647048600cc110821f00de2444543408783b6084203cc7550c22185c141836106b201d40ed83490a0204d203ac3f50eaa2e5a000c169007a407415087d9008e09fc0b487350bca3fb401082b70542407401e861700aa250403a806500f2000453b8aa915aa060c20e8ed2800301545be8001020a288203cca5f144a058451f4075a03a03e2033c3ef0229011e0b4804700ea019c1b6893680cf011c0b480790cea27140334079808e199c03a8169054200f480e87d909ad01d6023803d0516202413182670206019c33a85e91a62224c41181690a7607dc0b489df0a71019e85e88f0808f0f84023828d08460a2c1308067003a00ac43e825080cf011c145842300aa40e4033835f06c205a414683e1007a01bc03a887d00960df466489df0a7501d6023842320724192033c3e107f6024c4c683b710f5011e1f08095007a01540b4873500ea0db40b4873507c2025401e80550142011c00781a516fa0e342ff8b99052a2fc2023c05502d23eac74d8f990112194c3c386e51ec6019c56a8047014e29dc54e848f037a041420e8edb149a3ef203ac0ed001e3eac74d8f9901120b6c3298a9315b21e243c3829b14ea1b9405c800b04e2019e7b18047014e06f4074403d80aa05a47c78b050ea2186c19086ad0d8a108c04a807700f21cd40b1803d00ce0c2403a81431e2e3c2c7888f031caa194c3c48a75010e172c0ba40878612259c0ba407582d21cd404a8087156e2eac03a8c40810f0c0c0b481630e6a01e404a8087157a2a3c0d383df01623f1c5668fb2816322b40b4844101623eac74d8f991e2e04fc0a740b18bfe172c55a800b04e20282043c735011237ec2e385cb07ce002c17b85451fd9019e39a8079012a021c0338a7d169e2dc40448dfb052a172c5be82710015021e39a8b5517122a1403ac29506da2df2033c735012a019c53d84431f8a17fc541836d0141019e6fd8443028d00f602a88b9007a2b8c5708aeb14ca285c572403d9172015401e81431e163c447818e5514e60afc2218a6680ab019c1b9894f06e22c1430d803108460c843a886c502d2015403c81631172021c01e814300ea2d1c53c8b0715f6110c14a8f05012b1ce40c4403d964e2cac536803d15e5021e19083c501aa40ca03ac70102d201d403383730129020e2c8808280cf021c0338379019a00c43808b9080cf05a403380958c36253a043c1690c36019a01ac0350aca0f3c04a81e5015a13847ee80fd080e1f8c04383f7004a145a043c20b005e145c03980871d81025628b852d005e138428386df0d2e1a3c36e86e1012a032401286250c42082c0bc8218812b1b7c36e902f0fea2e6a01ac035023602c201ac095006a02c6149807317a902562708fdd012a02c409b8438816313842b283cf0152296c2e0409589c23534056864d00e6025401783cf10c202c469280390356093c36e8ecf004902c686c82d680d301fc37e402f8a5a00bc02c851700620e141b6875480b314b44978432805f14b401783cf038d00be1e780bd00b2052c0178647059e0b5c39a806900620e143aa40698d9a13843548911045216a4011897d0c523f74058405d8d9a1aa4291891080b3191c02c83cf00b9016602c83cf0a26141c01783430a161d0c3ad873f009e01a40aa83fd05ae074c4a587371b2a03ac3a08707042a085c3a290270e95055601887550dbe13840aa815d0ec6009410388a282bb1b7c36684e10a523bdc81780490049) (ReplayFast.packedGroup 6 0x7c42258d6f01d2375c17084bf014e000c01040f59ad6006c35386a91fea101445585de80f7031c26186a70d521aac6d08db300aa135c247807b1b9e26e420288ab19c604bc6ad407b8d5601546d080e30086118c03d8ded0e4a19c487590d71be103ce6b580f3196a006c261850b191207c435286a90a7640dc0b480df031632145648747213a328437683fb041a211c06e8c9905ea34d464a40f38d4a1aa429d81851942060406640eb80623282074c5eb05a234c206fc6a50d524032027c0e301be3332020c0411952013c648407780ee035c0a44041808601046aa40d781ae0cd465640d788ba118465440cd8d56015435386a50132292a064cc95195a173465d40c7818e001c4a08f0f073601bc1948172818f3e3c4a040c58f6a156c2cf8274807716647df803b0c7a1a9c11d8675094e245c16040c3813e295c0618c311899030e07a813880a3014436a40298c2a190c0148191018900a601486150c862b5c33a8f8f1a620e6c14540298c861854183839b051600a414640a783e2029a04bc097027100ae2f3802a8173281418b40b389ca1caa023c6cf0e06039401886ff01862b4400e86fd0d4e267c059831901721b543588c670c12165c5698b13162e087472e82951b1a3e644998387008d030e059870301ca00c437f802f007e1b54003813901861e7450a820f14b102ce38180e500621bfc0598c3c8187042c48040bd90f6332a05cc703013d02ce35986d48043008414b40b180420b9a053c0211ae102860109088813b001c1c28004812b168c59f40938e6a077c3aa898308e2021a048c617022e14e2047c10f2141023620e814c81171c0403c40898e02281a028c703109e1e3c028407997be01d603a865b18b6022403c8c50811301d432d8c5b073e001c59985311f1e14bc5828c1b16f630cc62a841f0612201a03cc52f18660e7c0038b330a623e3c3a88c1b16f61a441848a19045e03cc1078a5080eb01d432d8c5a80eb001c505806f8736001202ec2bf05863d52029c02f00dd014609c87170265011e11e853a808b0dc4826402180421bfc381899c807b105406b4021807a0084022870113790116003808d008a011c029805110d614ac436817309be15b467687ff0fee41b4787843c80a3014c02882c70122023402e8fd51ab225cc295895c80bb1a94046809101161ffc40088050fee1f843b087ad038622dc787843d00ea0174295888f120a1b1c24b893c80eb024426f856d01f641b447480b311fd01764a6890900222242028c08d01220144466852b119e232426f856d19da03ec3ff88c50fee0e248368b050879014e163808d0122023c6938e2d1aa6200420c882b00a60144083888700ba232c3c088b919ca239446d86270db210f202ec091011a38b420d88c880a702440468d27100a1eb43ff87eb1c5a354c3528bcf021e22dc43388650d8e01e2023c0450d4a022c46a887100aa011c4b1852b12a6249c163810b00ba243c05988ed00a607244a18a2b1129014e048808b00a501766b988b6808f0114438805511aa0234047804712a6017448788b7044e1e9c3d487ab045e1e443f0882b0ebe0a440e18101112a0f4403a900f02ee25fc672897a80eb1594048808b12861254163841912161a64284405d91aa01144388055008e254c37080b311da0e9444a82c71215011e74c8f070fe2243c3cb80b321d223b2022c0450e022612022c531058e0e7429781690d4a0234048808b008a20143b087ad008e22dc03a8089129a38b469e805d14562242044c56d09be0e742978531008a1ffc3fb8b05087a41b43808938808f01143ff87f70fd6233c46488cd09be15b45168fa9008e236a03ac0450ffe1fdc3f58905121223fc26e856d145a3ea448a8047968610f2022c08d0122349c7ea894c807b00840468091132e25dc022896909be00f40038013058e15247c98805013e1eb445b403d808a25a426f808d0122001c2a48013100a1eb445b803d013d0116003852b0a5e0114009403d933a02cc00388f3002600f44b4852b0a5e011601f88750216354a01ec6bb0dde023404884df0aea152c0d487ff10ea1fac3fb85310a1e24ac01f84432076382c21e84190db2262a010c08d011600f43528021000e0114023801310ea14bc2988969125600fc1638f930fa2157c44b89451a7a41747e04047808a008400386a500ea011c3e88701113901d61e282c71f263fc42af807501121c044ae4089811a022c0878d3d0eba1fac27d8da300bb0174297807982fa21a202ec0c3127d011601080070d4a02340458055008a0b1c7c987d10abe017408381c10eba1e443f58e5709ee1a0419688c90836232a02ec0910116221c445888d0216014e20d84fb13de1252022c021000e02cc1e286a5008a0b1c7f840458116233447582c703921f444474021804218ec30d901113a611fc6b085e10d2613a484f86da80430084003808d0122022c04780530026267404f8991112e22dc3d487ab10561d7c3138ce51a7a10f44c5803f0a560112029c0530e02247a029c05300ba01d638088e480bb024404788b70f521c0441589a71a5a26da029c08d011609dc38088e5113a23ec45b81c90f56220c3af85311a7a2572023c007058d00f64de8701132d0086352800707a20b1c124401d8e06001c09c8109046201fc0728363109e039401886d50cf6)))) (q (q (ReplayFast.packedGroup 6 0x364061882d09ad030e760820d01d60dc401282930026001c07f801701861c0403f85b500d5005e6978016801f1c0400740c3818604e2058cc0b0ac60a9a017c82d004a397407f86fd0b26034409c80cd0526071401780f901e900be14980130b2600bc06380b1083a03ec3ef8bcc81f71e4440b86571f0a246407540f581a2004c234809b01ae160407a84df0a861ffc87186f901620fa47e740f98ad61dac00c40f581ae3e7406840f38c2203a2007c00f184503b6007865c8187003c06140b5801e02d2075c00f149502ee00780ba810b003c04240e9801e03b2073c00f0b610066007801881cb003c1c140e3801e287a06fc00f11310376007899881b7003c4df40d7801e30ea068c00f180d03360078a568197003c57c40c9801e2bba060c00f159d02c60078b82815b003c60940a9801e2f2a053c00f1889026e0078c6c812f003c6164093801e2d62046c00f174901fe0078b4c80e3003c51f406b801e298a029c00f14ed011e0078a3a803b17fc063401b89c6004a007c01b001e153c023884f0f1e001c00e87030632014c6cf40658d3a2152029c22f012d007600380310d69003e084808d01360074007806500a601fa007c22f001e007404680fd045e024c03880e5008e213c40a803d0b6d003e003800f00fe011c42788150f1e01aa029c20f00a5024e065808d003a024c012c0250a2d024e04d808d003a0a4c00380930dfe2e82049c01300e2011c42787fd011a0074017809b01262c5458581971451024e04d807100ca0ce4023408d80fe031c00e8047109e1e3c072809b000e024c11780cb187e023418883aa81270f3c323806505ae0e141078092814337ac1c5816507a5026e03f801d079e1934831838508e60fea00ec6ff003a28da04cc5530025022e3e5801280d70d5c0ce4025841e026437183d10a26026437183d1059e409c16b80a90fae0aec3a9809b0e8a01ac16e86df0dba0fdc0e780250e6e122483c88331bca022a04cc09901370f4451140998dbe1b741fb8025031e082c1e886e3068e0b4a045c4b301410226322805a80ef0f4403b407d86ce0a1c0b7807c810f08c4198400380060912041c003118101f600188f680f7000c0a240798006136203bc003044501d60018eec80df000c420406d80062122034c003122d016e00186f480a30264028405580061b1a028c0551495008600380548037016c003801b004204dc028800f062501862af801280a3006c2cc83a90036185c00d8051000617744b28643093a129c48b8a9880a3006c0108d9f00a20e3c03e4051879a006a010c01b00b6001c6cf822f00c20084223882d001e1abc028406197ea006a02dc0070d69013e0018a5b11ed013606d812880371b3c03440158006158c32683cf105a3b04178822307861dca009c01300360052009c01500260134298808b007d01360448078802700542798ed9041e004a01ec41d018d002607f803d0c8604b42168009024a17f2009c0151f1e004a021d055018d005600a8b0280830dfc01dc41f018d00de210857f04bd004e00a8013160500862cc80ff0c2e1da401d401b800e01ba009c08b003614c429780c7000e004c5278b75007e30bc184810f1e1e31240148c47083e020c03a401b818e001c00d852b0d8a022c0098a4f16ea00fc503830900aa10c420f80368037008400d8078806f34ac6234021800e01bc500401b8e02001c0098a4f16ea0e9450340158dfe01e2001c6a5010e064406380030dda1a943548015003632b40108ca901ae0ffc65c84c50ce214cc28e90371912037c1fd8fff1046211c64282f5193201340738c9501920302010c01500061a9c354823300423224102851d220e059c0c280ea80431a9c35484350956008400a813d0d4e1aa421a848f003632b464e86890dda1a9437486ab190203843388cbb093a034417084bd0a6632c43188169059a142c6488c59115609f40258273191a00dc65082d3192a044c68785be8043005435486a70dd21bac21a83c7003632b40368c9d000619d424e84ab1962320441084b501c232940f780b0802b005400dc0030d4a1aa428c8532802b00544f48002802b031c35286a9002a01dc00d804308be366c338853b1bc605a417082e88037031c03b86a900061a946cb8dc901c619c4299853b1bae142c28e816905c212f46908c591a76365c3388dd705c205a400d804105d1006e6cb86711bae0b840b480e300061aa4355801b19ae016c01082bb015a0c046f3878919fe1c1414c402180b627e200dc6eb0dd2026c1d784b0802b123c35386a50d521aac00a8d9b095614ec66d81690e220aec16184251aad005600184c50d1a1bb400d801507ba161a00dc0031fe612ac027849d0d4a1aa429d81690d4e08cc375848f0d1614f432f81bd0036272c66f401b809e05a431787d50e0a062c158400381be000c3528181010d000e07986ed0d5635ac285801b098601ec001804300420154066903707f60834423818b01ba0b6417a82e91a2a358c67a8d7d03e22b248538d34804335ac00d80c701e6000c231804300f61a943548d191b2236dc0f886711b720b8425f800b1b22038c01040039ad6006c07986eb0d4e1bb435486e9000634646c88dab1372101421a88ab19a201842478d4f03620b0c1ea400381e635ac00d807b0986142c07a8d9701c61aac02a80311a42) (ReplayFast.packedGroup 6 0x154322852b0a5a002400b80c30bf6017c00c8075023e19d4008829d059621641268131050e1044009405f905a0156295852d01d6008400486fd002e01b400a805f005a001c02a8e5d118e1bec0338105154901562958009002e005406186c90bf619642cf81950cc22e3c31d85d90cd63bac0d183bb0fba1464045402d81d6017c01080c3000e36ec37e8055032a397405c802d0462231a016ceff103a1e5c7b4807f005a032a02fc07b0df9005e003801700bd007e6dd80ef00ce1bec01e85d2802f19142b1852b001201b427080690a5a014400f8419059604042b186fd0032231c0338dbb00b2431c4b5808300c639743ff86fb049a163c33e8a430166119c1c98016803f0024295805101d6158c37e806900da00646dd88c70106007c4c44067918e08c403a405f8a5a017c29580090dfa03ac010806d00ce159402a8dbb010701dc4638e5d00b2431a033c52b01d6008400486fd0df6019c08288c680cf36ec463806701dd017e2958014801304dc0048d8704f500265fa86170a5601b422380e90a5a10b44da8643026e03ac01085b300be08bc08083651f7e177408e858f1cba002407f85fd00fa19d42338925066101f672e80c900a601fc06580bb004d01b6295852d00d901ee01e80ee80e301c4087808c80f304dc02a4073841e03aa02ac05500e6001c107805101d6006406a80750dfa047c76f894f01d201e421080ee80f3042c0624075803236ea037c0d9019e067a036c09d01d5019e01e898880c708c4734808680af00ec09d404f800e193c05d80f30ce9011e03f810f00d500b633f80f68047164c01383850191007e08281af008d004e6fb80ad009100460088f0f01a100462fd801100c6015c009853903260a32009c011085e007c01180d12116135c36484e1098a130c29680d28023008c00380d1005a00443648013009e1a5c2cb8082809f17ec00880d1182a00b426b401381a21b2427083c1002610ac2cb87ba80271b8427080d1078217ec7778b4508721494116885d00f2068c60a866f2116004c0508e010a5a057a009c6e100ce02fc009401181a2217c1eb802d0046004482880072116450c5a4806d07e62fd47778b450872217419281b30bb200e41018e5d0df603bc027801908d20d746dd818d015101b6016908b1692450c068885f07ae0044828806d17ea1bf2036c0070b563bbc5a2843910ba176407c8039009f397400380ef003211a402582b31b763a8c2668fa28073019c04c403581da035a016c02d01a217ec254867507821dc429c402d81a212742ec842d0952109c0089051000e0f042fd86c9005a099c131826b0a5a00e40ac80eb0542006433a80a5024e2d2c2f1806f06d636ea016c0d10d9217ec00c852d093a10b41508b4b00f9008e00880d1078217ec12a826900ea008c2138851005a0cfc1508e7c805b034400885fb04aa01d401183c1084e214413486cb10be30042f9822d0cd209ac0ab88b4804709a436583c10bf6008c42f876d0be6266c77784c70cd242ac036402384d20f042fd860508722c4c016874e802303442fd85650022008c217812b04ae013c01a807584d20d9a027cc4b017a065404883cb209100d600880d10bf6176412b842f003e083c5a583670416035427e8539048201ec0af89e913bd00460688011041e0902008c0d1006a09a413383c1026e001c2fd804f002210e4105826a802300440d1404f81a200d41348267000e0f042fd885f009e004420585ee8023131c337801100ea354455f404f826e10e413582090a7100d606885fb006a1a4c34e84e10b5900d609b85650bf60384261840510be407c29280350a5a12741508b4b009e0a1a070c0d10bf617cc26386690cde42ac48540df873203aa068c0d1018610b45fa40d19f1e17ec29882a1018f0e6c21140c5810e398c14240c381d2007437e40bd89821f72053c35d013615b405340b3812601841768013013200cc79c40ad88c2031a050c53d0b0d004e2ac8012812711fc0094091835a004a033c55d0025013631f804c80cb169419b40298052024202ec42b01650016003800480030e14107800101d5016e04086fc8093012402d8e81057a3a3a02dc05d0455010e37e811101be011c37e82310b2a016c0098065102e010a032c231052a0c2c3bf87a71052252416281d11662433c47a80e103320f6c4a3405b84620c2c271855d105e1e9c41481d1090e23d202cc30b0612024a024cf551cda0afc7af40258886031a00cc0150a76009400c8ea503f20f3c10780151a36191c22d804900b612b4442826b0c0215a45238532804b0f3c1078ea51a36191c410804906fa12b402d40199d4a346c03384c51a363a9403384d5079e005468d85331d4a019c18c820f0c02028431c8b9b00c9005606383cf1a36191c1498025002a00c402c80190b020e1421982f11b6a0fc407483bd0c0208dc3f680c51f86039c221802f8e02035a00ac0bd004a0f3c32380c307320bc407480150092016c1de84d7095a180411b802f055227ea017c2930026001c06380ff0dfa397415c802f0e02173c056401581860e642b0820d017a009400380c701fe1bf41e78d1b0c9e003410d8e5d13f6005401786010e020a3c056841d1005030e05e800701d60fdc00240bd804a346c76080c307321dd405e80d104fa1a1a068cec107320d1c81083968187)) (q (ReplayFast.packedGroup 5 0x3c075820f0006005400580090052030c00386fd105a03a40578e5d0b2a0094002803100fa36ec118804301ca0d02002c0e9004a003c07583990006002401485631f2e20b4003800b002a36bc044820d16923f0c053801b011600140908151014600cc09384a5056e01246dd400f8006002401480c30dfa20b400a80e9001639742ca80070042027403e8059218e36ea005c63b0022000c00a882d009a0024007845701d2004c0538345002e00c41c2800b1f85005e00388c70006004400a882d009a004c00b84df01d2009400480a700521bf42c880af00b2278200bc003001200d2009c5630012006c04980ab01260012008cbf50006005406180070dfa1b74485801e801f000c00484e50b4a003c032801100ba105c05b863b002a01a419d40118006002422c863b00dd003e00c847d0dba001c001863b1216105437e800d8186007a005c0e7004a00ba002c01b0071000e00580df001e011400380470032001409388e10dfa253c1178003006200dc0098793009e206408f80e901863692001c0b9001a1b8c3788002801b001437e8045003208bc4a78047001e004408f8e5d0b26184402c8675001a193c04d80c1004e027a008c0e9003a3b7c02086fa801b003c02280070032001437e8047129e08bc30e8593001a19d4327803f065e1c04008400d808a001c00286fd008e253c11785fb210a3b7c729803b1e59000e0078045000a040c37e8047129e08bc1fd81f913f620d400684d7091e191404480030cea18d42fd80131cba005c02b80b0802f0064060843f013d003e02280050dfa011c4a7822f063202e4184801701de003c76f40058c86001443e80eb098e00ac0118068805721f43278045000e0064023894f045e014c72e805501d200ac2ca815b00b200fc1978085002201c401380b4807f39743c9882b0c4600fc6dd4055808a0014075887d098e185c3218047129e0154018817b04d2054c47e8013137603c476d4055800a03ac43e81030ee1014e321861715ae0b0443e404f9b763974588803f1d8d011e0028072808b3b7c00280eb1b3e1bf401d820f000e394c00388c700ce1bec7968464807f038c14a8186806f0c440388330801f0c9c0078421065e3cb43ca87ef006d008e1cc81230ef5005e1e286e10112018400980170e02033401f80dd008a0c9c04084510dfa17ec0338040802f0c24193809700d6036c826808f06e2019c02d4013864e003e0078011808e025a004c055105a14ac00a801100aa1914295852d01d6002437e80170186001c029807f0196001408f804f00463972008c0550a56002400b80c3002219142fd890b16f2082c4dd4011864e) (q (ReplayFast.packedGroup 3 0x161cd80010a62000c7c888ef0542108a001c61b0003001400380030012005400084470ac6002c3658611126e09a412a804b012a05c2005c001000a184432286750cd2000c416810304d6111c37e811f1cba164c3278075000e005401f88c704620164195820d00a100060018007001600342b2807900ee0002006c005023e0032005cbf500060054002811f00160034107802c801b001c5fa86fd00ea3974077803d001e1c0403f800d00d5003e09c80cd001b08c424d889f1dfd002e0038003002a2fd437e801f000600243424005801600145fa400b8006002434280050dfa000c00a8007001900160018009006a) (ReplayFast.packedGroup 2 0x20e6c00182390322001a001c001000a000a003c0011f1e0004787861b018d000e000861b000214c400187751a521a4c787839b1f2217c481a810c800700041cd80010aca001c00186db0d2614244778f910a62216406340078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34515 : (runProg 6 (evenMask 217) (s34515,get4 s34515 0) p34515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h64 h80 h84 h96 h100 h104 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u104 (R u80 Z2498 80) 104) 108)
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
  have good : Claims4 f s34515 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4868,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R Z5732 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2674,Z6735,Z2674,Z2674⟩⟩,⟨⟨(R Z165 u20 20),(R Z4046 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1016 84),(R Z5215 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1908,Z5954,Z1908,Z1908⟩,⟨(R u57 Z2947 57),Z6975,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4376 u100 100),Z440,Z440⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5356 u100 100) u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2169,Z6142,Z2169,Z2169⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7227 u88 88),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4644,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R u96 Z1421 96),(R Z5490 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6456,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3533,Z7602,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4931,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5770 u112 112),Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6829 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4191,Z269,Z269⟩,⟨Z1047,(R Z5261 u112 112),Z1047,Z1047⟩,⟨(R u104 Z1953 104),Z5990,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2963 121),Z7019,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z479,(R Z4420 u127 127),Z479,Z479⟩,⟨(R u121 Z1279 121),(R Z5381 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2225 108),Z6202,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩,⟨⟨Z623,Z4679,Z623,Z623⟩,⟨Z1447,(R Z5541 u127 127),Z1447,Z1447⟩,⟨(R u121 Z2547 121),(R Z6522 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3585,Z7670,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R Z5005 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,Z5807,Z1771,Z1771⟩,⟨(R u126 Z2807 126),Z6893,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4250 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z5286,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6032,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3034 57),Z7099,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z500,Z4520,Z500,Z500⟩,⟨Z1340,Z5406,Z1340,Z1340⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,⟨Z3424,Z7355,Z3424,Z3424⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4745,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1497,Z5575,Z1497,Z1497⟩,⟨Z2611,Z6580,Z2611,Z2611⟩,⟨Z3644,Z7748,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3918,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R Z5053 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1828,(R Z5841 u112 112),Z1828,Z1828⟩,⟨(R u120 Z2852 120),Z6920,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4306,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5313,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6080,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7145,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z541,Z4590,Z541,Z541⟩,⟨Z1385,(R Z5448 u100 100),Z1385,Z1385⟩,⟨(R u126 Z2384 126),Z6404,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z7516 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z695,Z4809,Z695,Z695⟩,⟨(R Z1574 u32 32),(R (R Z5687 u100 100) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2651,Z6648,Z2651,Z2651⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 Z785 80),Z4879,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1694 65),(R (R Z5737 u112 112) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2693 120),Z6741,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z194,Z4068,Z194,Z194⟩,⟨(R u84 Z1020 84),Z5220,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1921,Z5962,Z1921,Z1921⟩,⟨(R u121 Z2951 121),Z6981,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z454,Z4387,Z454,Z454⟩,⟨(R u57 Z1239 57),Z5363,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6168,Z2187,Z2187⟩,⟨Z3320,Z7235,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z584 80),(R Z4650 u112 112),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u96 Z1427 96),Z5499,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6472,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3547,(R Z7634 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4941,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5784,Z1744,Z1744⟩,⟨Z2757,Z6842,Z2757,Z2757⟩⟩,⟨⟨Z290,Z4211,Z290,Z290⟩,⟨Z1058,Z5266,Z1058,Z1058⟩,⟨(R u104 Z1962 104),Z5998,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7042 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,(R (R Z4486 u100 100) u112 112),Z483,Z483⟩,⟨Z1302,Z5388,Z1302,Z1302⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,⟨Z3372,Z7276,Z3372,Z3372⟩⟩,⟨⟨Z631,Z4693,Z631,Z631⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5552 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2556,Z6536,Z2556,Z2556⟩,⟨Z3594,(R Z7694 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5016,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1789,(R Z5818 u112 112),Z1789,Z1789⟩,⟨(R u126 Z2815 126),Z6899,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4267 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R Z5291 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6052,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z7110,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z517,Z4531,Z517,Z517⟩,⟨Z1349,Z5413,Z1349,Z1349⟩,⟨(R (R Z2320 u46 46) u61 61),Z6352,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z7489,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4777 u112 112),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5583 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,Z6602,Z2620,Z2620⟩,⟨Z3651,Z7756,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),Z5197,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R Z5848 u112 112),Z1879,Z1879⟩,⟨(R u120 Z2858 120),Z6947,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4323 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5321,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z6100,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z7151,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z546,(R Z4595 u112 112),Z546,Z546⟩,⟨Z1390,(R Z5466 u112 112),Z1390,Z1390⟩,⟨(R Z2396 u112 112),Z6412,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3498,(R Z7567 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),Z4822,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1580 96),(R Z5694 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2657,Z6668,Z2657,Z2657⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u80 (R Z806 u72 72) 80) u112 112),(R Z4885 u112 112),(R (R u80 (R Z806 u72 72) 80) u112 112),(R (R u80 (R Z806 u72 72) 80) u112 112)⟩,⟨(R u65 Z1701 65),(R Z5749 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6761,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4087,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z5227,Z1025,Z1025⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z6989 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,Z4392,Z461,Z461⟩,⟨(R u57 Z1254 57),Z5368,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2212 u44 44),Z6184,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,Z7250,Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z4659 u112 112),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u96 Z1433 96),(R Z5508 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 Z2509 57),(R Z6494 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z7642 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z4946,Z882,Z882⟩,⟨Z1757,Z5794,Z1757,Z1757⟩,⟨Z2766,Z6884,Z2766,Z2766⟩⟩,⟨⟨(R Z295 u72 72),Z4221,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1070,(R Z5276 u127 127),Z1070,Z1070⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z7050,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R Z4499 u100 100),Z487,Z487⟩,⟨(R (R Z1314 u30 30) u58 58),Z5395,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2284 108),Z6244,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3382,Z7317,Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z4707 u127 127),Z644,Z644⟩,⟨Z1478,Z5562,Z1478,Z1478⟩,⟨(R (R Z2581 u54 54) u58 58),Z6548,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,(R Z7715 u88 88),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R Z5035 u127 127),Z915,Z915⟩,⟨Z1808,(R Z5827 u127 127),Z1808,Z1808⟩,⟨Z2836,Z6905,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z327 71),Z4280,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u88 88),(R (R Z5297 u112 112) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2022 71),Z6062,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z3078 64),Z7128,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z523,Z4558,Z523,Z523⟩,⟨Z1365,Z5423,Z1365,Z1365⟩,⟨Z2336,Z6364,Z2336,Z2336⟩,⟨Z3437,Z7502,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z682 80),(R Z4792 u112 112),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5662 u100 100) u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2635,Z6620,Z2635,Z2635⟩,⟨Z3661,Z7830,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z5202,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1895,(R Z5856 u127 127),Z1895,Z1895⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6956,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4342 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5326 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6120,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z7178,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z560,(R Z4618 u127 127),Z560,Z560⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨Z2407,Z6420,Z2407,Z2407⟩,⟨Z3505,Z7588,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4848 u100 100) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1585 96),(R Z5703 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2661,Z6706,Z2661,Z2661⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4899,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5761 u112 112),Z1712,Z1712⟩,⟨(R u84 Z2707 84),Z6796,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4113,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z5247 u100 100),Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),Z5982,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6998,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z472,Z4406,Z472,Z472⟩,⟨(R u121 Z1271 121),Z5376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2220 108),Z6194,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3337,Z7256,Z3337,Z3337⟩⟩,⟨⟨Z615,(R Z4668 u112 112),Z615,Z615⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5530 u100 100),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u121 Z2538 121),(R Z6504 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7650,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z4961,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),(R Z5798 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2771,Z6889,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z302 7),Z4240,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,Z5281,Z1075,Z1075⟩,⟨(R u7 Z1993 7),Z6022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z7084 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,(R (R Z4511 u100 100) u127 127),Z491,Z491⟩,⟨Z1336,(R Z5399 u112 112),Z1336,Z1336⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6260,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3388,(R Z7332 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z650,(R Z4720 u127 127),Z650,Z650⟩,⟨Z1487,(R Z5568 u112 112),Z1487,Z1487⟩,⟨Z2596,Z6566,Z2596,Z2596⟩,⟨Z3620,Z7739,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z5041 u112 112) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1816 u100 100),(R Z5834 u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2848 u56 56),Z6910,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4288 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨(R u108 Z3117 108),Z7134,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z532,Z4567,Z532,Z532⟩,⟨Z1378,Z5429,Z1378,Z1378⟩,⟨Z2346,Z6380,Z2346,Z2346⟩,⟨Z3446,Z7510,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z690 80),Z4797,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1553,(R (R Z5673 u100 100) u112 112),Z1553,Z1553⟩,⟨Z2646,Z6628,Z2646,Z2646⟩,Z3668⟩⟩,⟨⟨⟨Z159,Z4028,Z159,Z159⟩,⟨(R u84 Z1006 84),(R Z5207 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1900,Z5864,Z1900,Z1900⟩,⟨(R u57 Z2940 57),Z6968,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4366 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5338,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6130,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z7212,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4624 u112 112),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1410,Z5484,Z1410,Z1410⟩,⟨Z2417,Z6444,Z2417,Z2417⟩,⟨Z3521,Z7594,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4862,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5718 u112 112),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2665,Z6719,Z2665,Z2665⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4869 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5733 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z6738,Z2680,Z2680⟩⟩,⟨⟨(R Z166 u20 20),(R Z4047 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5216,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1914,Z5956,Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6976,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z447,Z4380,Z447,Z447⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5357 u100 100),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 Z2173 108),Z6144,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7228,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4646 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1423,(R Z5492 u112 112),Z1423,Z1423⟩,⟨(R Z2449 u112 112),Z6460,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3534,Z7610,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4932,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R Z5772 u112 112),Z1734,Z1734⟩,⟨(R (R Z2741 u54 54) u61 61),Z6839,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4197,Z270,Z270⟩,⟨Z1049,Z5262,Z1049,Z1049⟩,⟨(R u104 Z1954 104),Z5992,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2964 121),Z7024,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z480,(R Z4478 u100 100),Z480,Z480⟩,⟨(R u121 Z1280 121),Z5382,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6204,Z2232,Z2232⟩,⟨Z3355,Z7271,Z3355,Z3355⟩⟩,⟨⟨Z625,Z4686,Z625,Z625⟩,⟨Z1461,(R Z5544 u112 112),Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z6524 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3586,Z7675,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5011 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R Z5813 u127 127),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6894,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4252 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,Z5287,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6036,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3046 121),Z7106,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,Z4523,Z503,Z503⟩,⟨Z1341,(R Z5407 u127 127),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z6284,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z7356,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4746,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1498,Z5577,Z1498,Z1498⟩,⟨Z2612,Z6592,Z2612,Z2612⟩,⟨Z3645,Z7751,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z5056 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,(R (R Z5842 u112 112) u127 127),Z1834,Z1834⟩,⟨(R u120 Z2854 120),(R Z6921 u88 88),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4308,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5315 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6090,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),Z7146,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z543,Z4591,Z543,Z543⟩,⟨Z1387,(R (R Z5453 u100 100) u127 127),Z1387,Z1387⟩,⟨(R u126 Z2391 126),(R Z6406 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,Z7529,Z3488,Z3488⟩⟩,⟨⟨Z696,(R Z4812 u127 127),Z696,Z696⟩,⟨(R Z1577 u32 32),(R (R Z5688 u100 100) u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2652,Z6650,Z2652,Z2652⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 (R u80 Z787 80) 96),(R Z4882 u127 127),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u65 Z1695 65),Z5739,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2694,Z6746,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4075 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5221 u127 127),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1922,Z5964,Z1922,Z1922⟩,⟨(R u121 Z2952 121),(R Z6982 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z456,Z4388,Z456,Z456⟩,⟨(R u57 Z1242 57),Z5364,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨Z3321,(R Z7238 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4651 u112 112),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u84 Z1428 84),(R Z5502 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2453 u127 127),Z6484,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3550,(R Z7636 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4942,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5785 u127 127),Z1746,Z1746⟩,⟨Z2758,Z6845,Z2758,Z2758⟩⟩,⟨⟨Z291,Z4215,Z291,Z291⟩,⟨Z1060,(R Z5267 u127 127),Z1060,Z1060⟩,⟨(R u104 Z1963 104),Z6000,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7043,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z484,(R (R Z4487 u100 100) u112 112),Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5389 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2271 108),Z6228,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩,⟨⟨Z632,Z4702,Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z5554,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,Z6538,Z2560,Z2560⟩,⟨Z3595,(R Z7695 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5019,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,(R Z5819 u112 112),Z1790,Z1790⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4271,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5292 u112 112),Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z6056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z7118 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z518,Z4539,Z518,Z518⟩,⟨Z1353,(R Z5414 u127 127),Z1353,Z1353⟩,⟨(R Z2321 u61 61),Z6356,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3432,Z7491,Z3432,Z3432⟩⟩,⟨⟨(R u80 Z679 80),Z4779,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u126 Z1536 126),(R Z5586 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,Z6604,Z2623,Z2623⟩,⟨Z3653,Z7757,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4011,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5198,Z958,Z958⟩,⟨Z1885,(R (R Z5849 u112 112) u127 127),Z1885,Z1885⟩,⟨Z2863,Z6950,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),Z4331,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5322,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z6104,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z7155,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z548,(R Z4596 u112 112),Z548,Z548⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨Z3500,Z7568,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z4841 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1581 96),(R (R Z5697 u100 100) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2658,Z6672,Z2658,Z2658⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4887 u112 112),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5752 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2701 84),Z6769,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4088,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z5230,Z1028,Z1028⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5976,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6993,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z464,(R Z4396 u112 112),Z464,Z464⟩,⟨(R u121 Z1265 121),Z5371,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),Z6188,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z7251,Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4660 u112 112),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R u84 Z1434 84),(R Z5524 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),(R Z6496 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z7644,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z4947,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,(R Z5795 u127 127),Z1758,Z1758⟩,⟨Z2767,Z6885,Z2767,Z2767⟩⟩,⟨⟨(R Z296 u72 72),(R Z4228 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1072,(R Z5278 u112 112),Z1072,Z1072⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7060,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z488,(R Z4506 u100 100),Z488,Z488⟩,⟨Z1322,(R Z5396 u127 127),Z1322,Z1322⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6248,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3384,Z7320,Z3384,Z3384⟩⟩,⟨⟨Z646,Z4716,Z646,Z646⟩,⟨Z1479,(R Z5565 u127 127),Z1479,Z1479⟩,⟨(R (R Z2582 u54 54) u58 58),Z6558,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,Z7734,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5036 u112 112),Z917,Z917⟩,⟨(R Z1813 u100 100),Z5828,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2837,(R Z6906 u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z328 71),Z4282,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u88 88),Z5298,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2023 71),Z6064,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3089 64),Z7129,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z525,Z4559,Z525,Z525⟩,⟨Z1370,(R Z5424 u112 112),Z1370,Z1370⟩,⟨Z2342,Z6368,Z2342,Z2342⟩,⟨Z3441,Z7503,Z3441,Z3441⟩⟩,⟨⟨Z683,Z4793,Z683,Z683⟩,⟨(R u126 Z1544 126),(R (R Z5665 u100 100) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2642,Z6622,Z2642,Z2642⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1000 84),Z5203,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1897,Z5858,Z1897,Z1897⟩,⟨(R u120 (R u104 Z2916 104) 120),Z6959,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4343 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5331,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6124,Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z7185,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4619 u127 127),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1397,(R Z5480 u127 127),Z1397,Z1397⟩,⟨Z2409,Z6424,Z2409,Z2409⟩,⟨Z3506,Z7589,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R Z4852 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),(R (R Z5707 u100 100) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2662,Z6708,Z2662,Z2662⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4900 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5767 u127 127),Z1723,Z1723⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6808,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨Z1041,(R Z5252 u100 100),Z1041,Z1041⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5984,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6999,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,Z4408,Z473,Z473⟩,⟨(R u121 Z1274 121),Z5377,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2221 108),Z6196,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3341,Z7259,Z3341,Z3341⟩⟩,⟨⟨Z618,(R (R Z4670 u112 112) u127 127),Z618,Z618⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z5531 u100 100) u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u121 Z2541 121),(R Z6506 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,Z7651,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R u84 Z894 84),Z4964,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),(R Z5800 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6890 u88 88),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4246,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6026,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),Z7085,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z492,(R (R Z4512 u100 100) u127 127),Z492,Z492⟩,⟨Z1337,(R Z5401 u112 112),Z1337,Z1337⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6262,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3390,Z7334,Z3390,Z3390⟩⟩,⟨⟨Z651,(R Z4730 u127 127),Z651,Z651⟩,⟨Z1490,(R Z5570 u112 112),Z1490,Z1490⟩,⟨Z2602,Z6568,Z2602,Z2602⟩,⟨Z3633,Z7741,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5046 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1817,(R Z5837 u127 127),Z1817,Z1817⟩,⟨(R Z2849 u56 56),Z6911,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4291,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5306 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u128 128),Z7135,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z535,Z4584,Z535,Z535⟩,⟨Z1379,(R Z5430 u127 127),Z1379,Z1379⟩,⟨Z2347,Z6390,Z2347,Z2347⟩,⟨Z3447,Z7511,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z691 80),(R Z4798 u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1564,(R (R Z5679 u100 100) u127 127),Z1564,Z1564⟩,⟨Z2647,Z6632,Z2647,Z2647⟩,Z3670⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4030,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5210 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R Z5865 u127 127),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6971 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4367 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1177 u88 88),(R Z5339 u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6132,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z7217,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4627,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5487 u127 127),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2427,Z6448,Z2427,Z2427⟩,⟨Z3524,Z7595,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4863,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5724 u127 127),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2666,(R Z6720 u88 88),Z2666,Z2666⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4875 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z5734 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6739,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4048 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5217,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z6979,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z452,Z4383,Z452,Z452⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5361 u100 100),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2175 108),Z6148,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3318,Z7231,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z582 108),(R Z4647 u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5493 u112 112) u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6464,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3545,Z7615,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R (R Z5773 u112 112) u127 127),Z1735,Z1735⟩,⟨(R (R Z2744 u54 54) u61 61),Z6840,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z271,Z4199,Z271,Z271⟩,⟨Z1051,Z5263,Z1051,Z1051⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7026,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z481,(R Z4480 u100 100),Z481,Z481⟩,⟨Z1282,(R Z5383 u112 112),Z1282,Z1282⟩,⟨Z2233,Z6208,Z2233,Z2233⟩,⟨Z3357,Z7272,Z3357,Z3357⟩⟩,⟨⟨Z628,Z4688,Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),Z5549,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z6528 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R Z7689 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z5014 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,(R Z5816 u127 127),Z1787,Z1787⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6895,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4255,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5288,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6040,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3047 121),(R Z7107 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z514,(R Z4527 u112 112),Z514,Z514⟩,⟨Z1346,Z5408,Z1346,Z1346⟩,⟨(R (R Z2318 u46 46) u61 61),Z6288,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7359,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4749,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5579,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2613,Z6596,Z2613,Z2613⟩,⟨Z3647,Z7752,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3975,Z88,Z88⟩,⟨(R u84 Z948 84),Z5193,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5845 u112 112),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u120 Z2855 120),Z6929,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z387,(R Z4311 u127 127),Z387,Z387⟩,⟨(R u7 Z1143 7),Z5318,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z7149,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z544,Z4592,Z544,Z544⟩,⟨Z1388,(R Z5457 u112 112),Z1388,Z1388⟩,⟨(R u126 Z2393 126),(R Z6408 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z7539,Z3489,Z3489⟩⟩,⟨⟨Z703,Z4818,Z703,Z703⟩,⟨(R Z1578 u32 32),(R (R Z5691 u100 100) u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2655,Z6652,Z2655,Z2655⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u80 Z790 80) 96),(R Z4883 u112 112),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u65 Z1698 65),(R Z5742 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2696 84),Z6754,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4079,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5223 u100 100),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1923,Z5966,Z1923,Z1923⟩,⟨(R u121 Z2953 121),(R Z6983 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z458,Z4390,Z458,Z458⟩,⟨(R u57 Z1248 57),(R Z5366 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨Z3322,Z7248,Z3322,Z3322⟩⟩,⟨⟨(R u108 Z588 108),(R Z4654 u112 112),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5504,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46),Z6488,(R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2476 u16 16) u40 40) u44 44) u46 46)⟩,⟨Z3563,(R Z7637 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z4943,Z859,Z859⟩,⟨Z1755,(R Z5788 u127 127),Z1755,Z1755⟩,⟨Z2761,Z6846,Z2761,Z2761⟩⟩,⟨⟨Z293,Z4217,Z293,Z293⟩,⟨Z1064,(R Z5270 u112 112),Z1064,Z1064⟩,⟨(R u104 Z1965 104),Z6002,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3018,Z7044,Z3018,Z3018⟩⟩,⟨⟨Z485,(R Z4491 u100 100),Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5390 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2272 108),Z6232,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3375,Z7308,Z3375,Z3375⟩⟩,⟨⟨Z635,Z4704,Z635,Z635⟩,⟨Z1475,(R Z5558 u127 127),Z1475,Z1475⟩,⟨Z2563,Z6542,Z2563,Z2563⟩,⟨Z3596,(R Z7696 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R Z5020 u127 127),Z909,Z909⟩,⟨Z1791,(R Z5821 u112 112),Z1791,Z1791⟩,⟨(R u126 Z2818 126),Z6903,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4275,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u88 88),(R Z5294 u112 112),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2019 71),(R Z6058 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),(R Z7120 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,Z4555,Z519,Z519⟩,⟨Z1358,(R Z5417 u127 127),Z1358,Z1358⟩,⟨Z2323,(R Z6360 u88 88),Z2323,Z2323⟩,⟨Z3433,Z7498,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z680 80),Z4780,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5658 u100 100),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2632,Z6608,Z2632,Z2632⟩,⟨Z3656,Z7767,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5199,Z969,Z969⟩,⟨Z1893,(R (R Z5852 u112 112) u127 127),Z1893,Z1893⟩,⟨(R Z2877 u127 127),Z6952,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4339,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5323,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z6108,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z7156,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z549,Z4603,Z549,Z549⟩,⟨Z1392,(R Z5472 u127 127),Z1392,Z1392⟩,⟨Z2402,Z6416,Z2402,Z2402⟩,⟨Z3501,Z7572,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4842 u100 100) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1582 96),(R Z5698 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2659,Z6702,Z2659,Z2659⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z4888 u112 112) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5754 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2703 120),Z6794,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5231,Z1032,Z1032⟩,⟨(R (R Z1946 u40 40) u46 46),Z5978,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2957 121),Z6994,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,Z4399,Z469,Z469⟩,⟨(R u121 Z1268 121),(R Z5372 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2216 108),(R Z6190 u88 88),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3328,Z7254,Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4666 u112 112),Z599,Z599⟩,⟨(R u84 Z1435 84),(R (R Z5525 u100 100) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),(R Z6500 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7645,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z4950,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5796 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2769,Z6887,Z2769,Z2769⟩⟩,⟨⟨(R Z297 u72 72),Z4236,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1073,Z5279,Z1073,Z1073⟩,⟨(R u7 Z1990 7),Z6018,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z7065,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,(R Z4508 u100 100),Z489,Z489⟩,⟨Z1326,(R Z5397 u112 112),Z1326,Z1326⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z6252 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3385,Z7322,Z3385,Z3385⟩⟩,⟨⟨Z647,(R Z4718 u127 127),Z647,Z647⟩,⟨Z1481,(R Z5566 u112 112),Z1481,Z1481⟩,⟨(R (R Z2585 u54 54) u58 58),Z6560,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,Z7735,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R Z5038 u112 112),Z932,Z932⟩,⟨(R Z1814 u100 100),(R Z5831 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2838,Z6907,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z329 71),Z4283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6068,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7130,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z529,(R Z4562 u112 112),Z529,Z529⟩,⟨Z1372,Z5426,Z1372,Z1372⟩,⟨Z2344,Z6370,Z2344,Z2344⟩,⟨Z3443,Z7505,Z3443,Z3443⟩⟩,⟨⟨Z684,Z4794,Z684,Z684⟩,⟨(R u126 Z1545 126),(R (R Z5671 u100 100) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2643,Z6624,Z2643,Z2643⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4023 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z5204,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1898,(R Z5859 u127 127),Z1898,Z1898⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),Z6961,(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5333 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6126 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7203,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z571 u16 16) u44 44),(R Z4620 u127 127),(R (R Z571 u16 16) u44 44),(R (R Z571 u16 16) u44 44)⟩,⟨Z1398,(R Z5481 u112 112),Z1398,Z1398⟩,⟨Z2413,Z6428,Z2413,Z2413⟩,⟨Z3517,Z7590,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4858 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5710 u112 112),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2663,Z6713,Z2663,Z2663⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4903 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5768 u112 112),Z1724,Z1724⟩,⟨Z2719,(R Z6818 u88 88),Z2719,Z2719⟩⟩,⟨⟨Z267,(R Z4119 u127 127),Z267,Z267⟩,⟨Z1044,(R Z5256 u100 100),Z1044,Z1044⟩,⟨(R u104 Z1951 104),(R Z5986 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),Z7000,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4416,Z476,Z476⟩,⟨(R u121 Z1276 121),Z5378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2222 108),Z6198,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,Z7262,Z3351,Z3351⟩⟩,⟨⟨Z620,(R (R Z4671 u112 112) u127 127),Z620,Z620⟩,⟨(R u96 Z1439 96),Z5532,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 Z2542 121),(R Z6508 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3578,Z7654,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z4972 u112 112),Z897,Z897⟩,⟨(R Z1764 u100 100),(R (R Z5801 u112 112) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2803 126),Z6891,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4248,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5284 u127 127),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z7088,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4515,Z493,Z493⟩,⟨Z1338,(R (R Z5402 u112 112) u127 127),Z1338,Z1338⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨Z3413,Z7335,Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z4731 u127 127),Z652,Z652⟩,⟨Z1495,(R (R Z5571 u112 112) u127 127),Z1495,Z1495⟩,⟨Z2607,Z6572,Z2607,Z2607⟩,⟨Z3641,Z7746,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z5050 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,(R Z5838 u112 112),Z1821,Z1821⟩,⟨(R Z2850 u56 56),Z6914,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4292,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u7 Z1135 7),(R Z5309 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7136,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z538,(R Z4587 u127 127),Z538,Z538⟩,⟨Z1381,(R Z5443 u100 100),Z1381,Z1381⟩,⟨(R u126 Z2380 126),Z6392,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,(R Z7513 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z692 80),(R Z4806 u112 112),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1565,(R (R Z5680 u100 100) u112 112),Z1565,Z1565⟩,⟨Z2648,Z6644,Z2648,Z2648⟩,Z3671⟩⟩,⟨⟨⟨Z163,Z4042,Z163,Z163⟩,⟨(R u84 Z1011 84),Z5213,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1903,(R Z5868 u127 127),Z1903,Z1903⟩,⟨(R u57 Z2945 57),Z6972,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4368 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5352 u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 Z2164 108),Z6136,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3231,Z7219,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z577 80),Z4632,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5488 u112 112),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2438,(R Z6450 u88 88),Z2438,Z2438⟩,⟨Z3527,Z7596,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z742 71),Z4866,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5725 u112 112),Z1659,Z1659⟩,⟨Z2668,Z6721,Z2668,Z2668⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4876 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5736 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6740,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4059,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5218,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1920,Z5960,Z1920,Z1920⟩,⟨(R u121 Z2950 121),Z6980,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z453,Z4384,Z453,Z453⟩,⟨Z1235,(R (R Z5362 u100 100) u127 127),Z1235,Z1235⟩,⟨(R u108 Z2177 108),Z6160,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3319,Z7232,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z583 80),(R Z4648 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u96 Z1426 96),(R Z5498 u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6468,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3546,(R Z7633 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4936 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5778 u127 127),Z1743,Z1743⟩,⟨(R Z2745 u61 61),Z6841,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z272,Z4200,Z272,Z272⟩,⟨Z1054,Z5264,Z1054,Z1054⟩,⟨(R u104 Z1961 104),Z5996,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7041,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z482,(R Z4483 u100 100),Z482,Z482⟩,⟨Z1288,Z5385,Z1288,Z1288⟩,⟨Z2235,Z6212,Z2235,Z2235⟩,⟨Z3359,Z7275,Z3359,Z3359⟩⟩,⟨⟨Z629,(R Z4691 u127 127),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),Z5551,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z6532 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R Z7690 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5015,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R Z5817 u112 112),Z1788,Z1788⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6898,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4260,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5290,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6048,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3048 121),Z7108,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z515,(R Z4528 u112 112),Z515,Z515⟩,⟨Z1347,(R Z5411 u127 127),Z1347,Z1347⟩,⟨(R (R Z2319 u46 46) u61 61),Z6292,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,Z7360,Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4750 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5582,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2619,Z6600,Z2619,Z2619⟩,⟨Z3649,Z7753,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3995,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R Z5196 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,(R (R Z5846 u112 112) u127 127),Z1871,Z1871⟩,⟨(R u120 Z2857 120),Z6930,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R Z5320 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6096,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z7150,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z545,(R Z4594 u112 112),Z545,Z545⟩,⟨Z1389,(R Z5463 u127 127),Z1389,Z1389⟩,⟨(R u126 Z2394 126),Z6410,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,Z7549,Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z4819 u112 112),Z705,Z705⟩,⟨Z1579,(R (R (R Z5692 u100 100) u112 112) u127 127),Z1579,Z1579⟩,⟨Z2656,Z6664,Z2656,Z2656⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 (R u80 Z796 80) 96),(R Z4884 u112 112),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2697 120),Z6755,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4083,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5226,Z1023,Z1023⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z6985 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z459,Z4391,Z459,Z459⟩,⟨(R u57 Z1253 57),Z5367,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2210 u44 44),Z6182,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3324,Z7249,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z589 80),(R Z4655 u112 112),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u96 Z1432 96),(R Z5505 u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3564,(R Z7641 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4945 u112 112),Z864,Z864⟩,⟨Z1756,(R Z5789 u112 112),Z1756,Z1756⟩,⟨Z2764,Z6847,Z2764,Z2764⟩⟩,⟨⟨(R Z294 u72 72),Z4220,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1067,Z5275,Z1067,Z1067⟩,⟨(R u104 Z1966 104),Z6004,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3019 57),Z7045,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,(R Z4494 u100 100),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),Z5393,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2278 108),Z6240,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3378,(R Z7309 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z641,(R Z4706 u127 127),Z641,Z641⟩,⟨Z1476,(R Z5559 u112 112),Z1476,Z1476⟩,⟨Z2576,Z6544,Z2576,Z2576⟩,⟨Z3606,(R Z7710 u88 88),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5029 u112 112),Z910,Z910⟩,⟨Z1805,(R (R Z5822 u112 112) u127 127),Z1805,Z1805⟩,⟨Z2825,Z6904,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4279,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u88 88),(R Z5296 u112 112),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2021 71),(R Z6060 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z7121 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z522,Z4556,Z522,Z522⟩,⟨Z1364,Z5422,Z1364,Z1364⟩,⟨Z2330,Z6362,Z2330,Z2330⟩,⟨Z3434,(R Z7501 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z681 80),Z4782,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5661 u100 100),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2634,Z6618,Z2634,Z2634⟩,⟨Z3658,Z7784,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),(R Z5201 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1894,Z5855,Z1894,Z1894⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6953,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5325,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6116,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),Z7176,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z554,Z4616,Z554,Z554⟩,⟨Z1393,(R Z5474 u112 112),Z1393,Z1393⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,⟨Z3503,(R Z7578 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z4847 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1584 96),(R (R Z5701 u100 100) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2660,Z6704,Z2660,Z2660⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4893 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5760 u127 127),Z1706,Z1706⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6795 u88 88),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4095 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1034,(R Z5234 u127 127),Z1034,Z1034⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5980,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6995,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z470,Z4404,Z470,Z470⟩,⟨(R u121 Z1270 121),(R Z5375 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2219 108),(R Z6192 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3331,Z7255,Z3331,Z3331⟩⟩,⟨⟨Z609,(R Z4667 u112 112),Z609,Z609⟩,⟨Z1436,(R Z5527 u100 100),Z1436,Z1436⟩,⟨(R u121 Z2535 121),(R Z6502 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7649,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z4951 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1760 u100 100),(R Z5797 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2770,Z6888,Z2770,Z2770⟩⟩,⟨⟨Z298,Z4239,Z298,Z298⟩,⟨Z1074,Z5280,Z1074,Z1074⟩,⟨(R u7 Z1992 7),Z6020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z7083,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z490,(R (R Z4510 u100 100) u127 127),Z490,Z490⟩,⟨Z1328,(R Z5398 u112 112),Z1328,Z1328⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6256,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3386,Z7329,Z3386,Z3386⟩⟩,⟨⟨Z649,(R Z4719 u127 127),Z649,Z649⟩,⟨Z1484,(R Z5567 u112 112),Z1484,Z1484⟩,⟨(R (R Z2586 u54 54) u58 58),Z6562,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,Z7738,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R Z5040 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1815 u100 100),Z5833,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2839,Z6909,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z330 71),(R Z4286 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u88 88),(R Z5302 u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),Z6070,(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112)⟩,⟨(R u108 Z3105 108),Z7131,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z531,(R Z4564 u112 112),Z531,Z531⟩,⟨Z1373,Z5427,Z1373,Z1373⟩,⟨Z2345,Z6374,Z2345,Z2345⟩,⟨Z3445,Z7506,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z689 80),Z4795,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u126 Z1546 126),(R Z5672 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2645,Z6626,Z2645,Z2645⟩,Z3666⟩⟩,⟨⟨⟨Z141,(R Z4024 u112 112),Z141,Z141⟩,⟨(R u84 Z1005 84),Z5206,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1899,(R Z5862 u127 127),Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z6963,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4354,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5335,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6128 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3219 64),(R Z7204 u88 88),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R Z4623 u112 112),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨Z1404,Z5483,Z1404,Z1404⟩,⟨Z2415,Z6440,Z2415,Z2415⟩,⟨Z3519,Z7591,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4861 u112 112),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5716 u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2664,Z6717,Z2664,Z2664⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z4925 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5769 u112 112),Z1726,Z1726⟩,⟨Z2735,Z6819,Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4120 u127 127),Z268,Z268⟩,⟨Z1046,(R (R Z5257 u100 100) u127 127),Z1046,Z1046⟩,⟨(R u104 Z1952 104),(R Z5988 u88 88),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2962 121),Z7013,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z478,(R Z4419 u127 127),Z478,Z478⟩,⟨(R u121 Z1277 121),Z5380,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),Z6200,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3352,Z7269,Z3352,Z3352⟩⟩,⟨⟨Z621,(R (R Z4672 u112 112) u127 127),Z621,Z621⟩,⟨(R u84 Z1440 84),(R Z5535 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2544 121),(R Z6512 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3581,Z7659,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,Z4977,Z899,Z899⟩,⟨Z1765,(R Z5806 u127 127),Z1765,Z1765⟩,⟨(R u126 Z2806 126),Z6892,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4249 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R Z5285 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z7097,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,Z4519,Z499,Z499⟩,⟨Z1339,Z5403,Z1339,Z1339⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩,⟨⟨Z657,(R Z4732 u127 127),Z657,Z657⟩,⟨Z1496,Z5573,Z1496,Z1496⟩,⟨Z2608,Z6576,Z2608,Z2608⟩,⟨Z3642,Z7747,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5052,Z943,Z943⟩,⟨Z1822,(R Z5839 u112 112),Z1822,Z1822⟩,⟨Z2851,Z6918,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z335 7),Z4299,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5312 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7137,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z540,(R Z4588 u127 127),Z540,Z540⟩,⟨Z1384,(R (R Z5447 u100 100) u112 112),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z6400,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7515 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z693 80),Z4807,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1566,(R (R Z5686 u100 100) u127 127),Z1566,Z1566⟩,⟨Z2649,Z6646,Z2649,Z2649⟩,Z3674⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4044,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1012 84),Z5214,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1905,(R Z5871 u127 127),Z1905,Z1905⟩,⟨(R u57 Z2946 57),Z6973,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4375 u100 100),Z436,Z436⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R Z5353 u100 100),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨(R u108 Z2166 108),Z6138,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7221,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u80 Z578 80),Z4635,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5489 u112 112),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2440,(R Z6452 u88 88),Z2440,Z2440⟩,⟨Z3530,Z7599,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R Z4867 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5731 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6728,Z2669,Z2669⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34515 ok34515)
