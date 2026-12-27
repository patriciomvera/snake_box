import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s31731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885229579) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 136353804009558) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 7674566187574735667212) (lf 14161600707) (lf 14161600707)) (lf 13208400238713586335814)) (node (node (lf 614411) (lf 819740897712603164) (lf 614411) (lf 614411)) (node (lf 26940786663461) (lf 1103486372377247766) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 7305658333195195957270) (lf 58829979623499) (lf 58829979623499)) (lf 1121530463204868280)) (node (node (lf 14161191059) (lf 136353132675112) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1103486374122078256) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 8560289137286418513952) (lf 48933972369429) (lf 48933972369429)) (lf 3162407)) (node (node (lf 972878685320429704) (lf 105565330915382) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1531963) (lf 6125057697579801018376) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7453277332776530870314) (lf 122610245066955) (lf 122610245066955)) (lf 3178833))) (node (node (node (lf 1335431) (lf 125351036878859) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 1103483072902791176) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289283) (lf 7969759128750899150860) (lf 117111747289283) (lf 117111747289283)) (lf 15906676941)) (node (node (lf 918820095555379332) (lf 864791194482688028) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339370061833) (lf 1103490770692259866) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495239061920055308) (lf 7969930271034297679894) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3252619)) (node (node (lf 10537312403) (lf 1116994973712465964) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 1103489673596534846) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 7674611236765148987428) (lf 52232775720983) (lf 52232775720983)) (lf 3506477)) (node (node (lf 981871590655615122) (lf 1117004870256787514) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855787295844155546) (lf 8560036922513145774088) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6376087639) (lf 7674728341350577111096) (lf 6376087639) (lf 6376087639)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 119859653066763) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1103478675124649996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 7674539170375017906196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 811059)) (node (node (lf 1302663) (lf 1117010365801742364) (lf 1302663) (lf 1302663)) (node (lf 12483649698) (lf 1103509462792863776) (lf 12483649698) (lf 12483649698)) (node (lf 8117504253868195217548) (lf 7453232287984164061210) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3293453)) (node (node (lf 14429642899) (lf 100062672109620) (lf 14429642899) (lf 14429642899)) (node (lf 31339772698647) (lf 1103496271471706186) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 7969885242734605287460) (lf 122609976533143) (lf 122609976533143)) (lf 3277113)) (node (node (lf 103914386186389) (lf 1026938375670366294) (lf 103914386186389) (lf 103914386186389)) (node (lf 1432179319744348190) (lf 5903624713299868942348) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 729121) (lf 8560262142076933308496) (lf 729121) (lf 729121)) (lf 3457383))) (node (node (node (lf 1122439) (lf 136353803845643) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 1103483073708097556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077637) (lf 8560081965106489327636) (lf 15638077637) (lf 15638077637)) (lf 2007253)) (node (node (lf 14026940557) (lf 125351036878888) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 1103486373450989606) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712273) (lf 7969732118148251156512) (lf 1712273) (lf 1712273)) (lf 3293463)) (node (node (lf 14563860617) (lf 116555346772020) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322663) (lf 5903624711100845686792) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 7305739406784581795878) (lf 16711885015) (lf 16711885015)) (lf 3342661)) (node (node (lf 8117414157133615890572) (lf 1117012568046256204) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557105825) (lf 7453160222693544607756) (lf 106115557105825) (lf 106115557105825)) (lf 13134550210374361710628) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 16644104232) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 136354743500900) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 6789140486433576091660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273498665)) (node (node (lf 81000833945388945089052676) (lf 981870486713860124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339370061863) (lf 1103496267982045206) (lf 31339370061863) (lf 31339370061863)) (node (lf 13691871426) (lf 7453250300183650320406) (lf 13691871426) (lf 13691871426)) (lf 1941725)) (node (node (lf 12013756563) (lf 119853613269032) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842846736) (lf 1103496269726875696) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1531270608053633044) (lf 7010510435711887654948) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 954863183674900534) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 7453223270889304653832) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867162) (lf 7969885246033140170794) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391829))) (node (node (node (lf 1597603) (lf 16644104244) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 1103492968507588616) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 7231952416195958210572) (lf 15369609413) (lf 15369609413)) (lf 1941713)) (node (node (lf 139275) (lf 7896044218846057807900) (lf 139275) (lf 139275)) (node (lf 89462576903014139050622984) (lf 1103472079396962336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912724082829) (lf 7231844337501482516506) (lf 114912724082829) (lf 114912724082829)) (lf 3326211)) (node (node (lf 14295408773) (lf 1026926279700283436) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 1103503967247908926) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907479) (lf 7010555471708161441828) (lf 65427317907479) (lf 65427317907479)) (lf 3260721)) (node (node (lf 1286173) (lf 1026922976736215098) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 7453277314084833198088) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099679) (lf 7674755362948341383224) (lf 122610245099679) (lf 122610245099679)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 16644571147) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 1103492968776024076) (lf 55528357437477) (lf 55528357437477)) (node (lf 117661100425350) (lf 7231844334202947633172) (lf 117661100425350) (lf 117661100425350)) (lf 2007267)) (node (node (lf 2214731789) (lf 85769021341724) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 1103483074781839396) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7674611231267590848538) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3244303)) (node (node (lf 100615985488019) (lf 112163071557684) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091763) (lf 1103509466014089296) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 8560289139485441769508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506491)) (node (node (lf 88521223348365) (lf 1026940574693621850) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 6493920523659648335884) (lf 12953575607) (lf 12953575607)) (lf 7181475939) (lf 3441003))) (node (node (node (lf 1122313) (lf 136354072313867) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 1103492969312894996) (lf 56628540153895) (lf 56628540153895)) (node (lf 15637979273) (lf 7969903248337021779988) (lf 15637979273) (lf 15637979273)) (lf 7986667575)) (node (node (lf 11879587985) (lf 963870381587218472) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 1103496269055787046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 7305658338692754096160) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 14563942549) (lf 136353803845684) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 8559955857719852957704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040025) (lf 8191183122324250886182) (lf 2040025) (lf 2040025)) (lf 3260743)) (node (node (lf 4228128799) (lf 1117010369559838804) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 6272586616372495335436) (lf 869299194305052832) (lf 869299194305052832)) (lf 128108474425509) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 918828887084204043) (lf 548883) (lf 548883)) (node (lf 2214846493) (lf 1103463281693196296) (lf 2214846493) (lf 2214846493)) (node (lf 55531042021381) (lf 8560027917512914272268) (lf 55531042021381) (lf 55531042021381)) (lf 2040041)) (node (node (lf 112709673787525) (lf 864785696924467228) (lf 112709673787525) (lf 112709673787525)) (node (lf 57728185999399) (lf 1103469879971020826) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 7453367393773962166294) (lf 1679437) (lf 1679437)) (lf 2023647)) (node (node (lf 29139004465171) (lf 16643833896) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 1103486374658949176) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 7969741127546529169444) (lf 121510330671253) (lf 121510330671253)) (lf 3162411)) (node (node (lf 120407194837147) (lf 1117018064128081974) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399648923) (lf 8560027915313891016712) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 8560199070791429079082) (lf 14832853205) (lf 14832853205)) (lf 3539285))) (node (node (node (lf 1409359877) (lf 136351656099851) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 1103509461182251016) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 7969885229540465754124) (lf 15369543813) (lf 15369543813)) (lf 1712305)) (node (node (lf 253963) (lf 1026926278626541596) (lf 253963) (lf 253963)) (node (lf 58827831877675) (lf 1103483074513403936) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849485) (lf 6125057707475405668378) (lf 121509793849485) (lf 121509793849485)) (lf 3227913)) (node (node (lf 47832447049751) (lf 1117009267363840044) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387139475112869908) (lf 1103496271069052996) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881991) (lf 7969786163542802956324) (lf 122610110881991) (lf 122610110881991)) (lf 3391797)) (node (node (lf 18143888187405) (lf 112163071803468) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 7969885227341442498568) (lf 12684992669) (lf 12684992669)) (node (lf 6376071249) (lf 7969903271426765963326) (lf 6376071249) (lf 6376071249)) (lf 3391845))) (node (node (node (lf 11074183301) (lf 136353133158476) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 1103509461450686476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277897) (lf 6125057704176870785044) (lf 13356277897) (lf 13356277897)) (lf 2023635)) (node (node (lf 3288473609) (lf 954857684640038952) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510409228) (lf 1103492970386636836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 7453277323980437848090) (lf 5302214727) (lf 5302214727)) (lf 3178773)) (node (node (lf 10805764245) (lf 125357211287604) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091735) (lf 5460866824533992112136) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 6789194543922755797030) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 121506840682637) (lf 125357211304036) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 7305577262904345001996) (lf 12819325087) (lf 12819325087)) (lf 15369789635) (lf 3285391))) (node (node (node (lf 1188972292462395396) (lf 136354743484427) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 88859811120682653817520134) (lf 1103509461987557396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143113) (lf 6272631657866327261206) (lf 15638143113) (lf 15638143113)) (lf 2023639)) (node (node (lf 1204243) (lf 136351924568104) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 1103478677137915946) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 8560036935707285307424) (lf 14295916691) (lf 14295916691)) (lf 3490077)) (node (node (lf 12416458889) (lf 7114375220) (lf 12416458889) (lf 12416458889)) (node (lf 1515577) (lf 8559964864919107715080) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275482) (lf 7969885243834116915238) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 6375596059) (lf 116555346919508) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 7453178237092054122508) (lf 4765294659) (lf 4765294659)) (lf 9003074085041039229092) (lf 105563585478667)))) (node (node (node (node (lf 1204357) (lf 136350984929291) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 1103472077786349576) (lf 12953329823) (lf 12953329823)) (node (lf 11953940565911115702276) (lf 7453232280287582666764) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1630361895557480490)) (node (node (lf 95118293049477) (lf 1026906483658752028) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128485) (lf 1103478676064174106) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 8191246163922941165590) (lf 44535388872717) (lf 44535388872717)) (lf 16510599358)) (node (node (lf 46732801122309) (lf 963864884029063212) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 1103496270263746616) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 6789167521225479897124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309867)) (node (node (lf 120407194820755) (lf 963875885856505914) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 7453232278088559411208) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 8560181059691454447664) (lf 14832803997) (lf 14832803997)) (lf 3178841))) (node (node (node (lf 2483134469) (lf 136351924568075) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 1103469879031496716) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 6125012668180596998164) (lf 1630279) (lf 1630279)) (lf 15638077617)) (node (node (lf 647215) (lf 7896125283639350624284) (lf 647215) (lf 647215)) (node (lf 102266125508770) (lf 1103492970118201376) (lf 102266125508770) (lf 102266125508770)) (node (lf 130306155323533) (lf 7969732114849716273178) (lf 130306155323533) (lf 130306155323533)) (lf 3178765)) (node (node (lf 10256777044239291965446) (lf 1117018063456993324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 1103496271203270726) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 7453313358275015016484) (lf 122609976631495) (lf 122609976631495)) (lf 3522869)) (node (node (lf 88521223397525) (lf 1026937276158738516) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 8560262102494514708488) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6376005665) (lf 7969930297422576746566) (lf 6376005665) (lf 6376005665)) (lf 3539301))) (node (node (node (lf 73735) (lf 136353670029396) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 1103472078591655956) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638143175) (lf 6789149498030877360148) (lf 15638143175) (lf 15638143175)) (lf 1728691)) (node (node (lf 5436219409) (lf 12885327912) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059301) (lf 1103509463061299236) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252525584) (lf 6125057710773940551712) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3162391)) (node (node (lf 10805764233) (lf 112157300195380) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669463) (lf 6124949611188743929864) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 7969786164642314584102) (lf 136903762043093) (lf 136903762043093)) (lf 3178821)) (node (node (lf 8117288054694580748428) (lf 16644571238) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389089) (lf 8191020978444014092300) (lf 106115691389089) (lf 106115691389089)) (lf 57731139264549) (lf 3424627))) (node (node (node (lf 1187977) (lf 16644104298) (lf 1187977) (lf 1187977)) (node (lf 11208507526) (lf 1103473178237517846) (lf 11208507526) (lf 11208507526)) (node (lf 1044953874094915720) (lf 7969732112650693017622) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1121531563521933528)) (node (node (lf 5570224147) (lf 12885737512) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 1103496269324222506) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 7969903254934091546656) (lf 14698569923) (lf 14698569923)) (lf 3244321)) (node (node (lf 828750302433935496) (lf 1116994974383554614) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 6051252706886319079432) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 8560199068592405823526) (lf 122610379350219) (lf 122610379350219)) (lf 3440973)) (node (node (lf 10805829787) (lf 1026938369630568534) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 6789122472035066576908) (lf 13624713411) (lf 13624713411)) (lf 57731273482311) (lf 94560953106443))))) (node (node (node (node (node (lf 155653) (lf 125353386082344) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 1117018066544001114) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 7969714092754625363980) (lf 15235342531) (lf 15235342531)) (lf 13208400238713586335782)) (node (node (lf 1155085) (lf 837755296490520604) (lf 1155085) (lf 1155085)) (node (lf 31338833174565) (lf 1103489670912180246) (lf 31338833174565) (lf 31338833174565)) (node (lf 99739700883462732043010058) (lf 8191102048734865047574) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007277)) (node (node (lf 10403111059) (lf 116555346772008) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 1103489672657010736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 6272640672762163413028) (lf 48933972254741) (lf 48933972254741)) (lf 3211559)) (node (node (lf 972878685320413320) (lf 105565330948150) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 34638576115755) (lf 6493992579054663139336) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 7969786166841337839658) (lf 122610245066907) (lf 122610245066907)) (lf 3244369))) (node (node (node (lf 1597575) (lf 6845530123) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 1103486371437723656) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 7453277316283856453644) (lf 125907840311491) (lf 125907840311491)) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 7896026204447548293148) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57728186064937) (lf 1103496268250480666) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724082885) (lf 6125039693076896153626) (lf 114912724082885) (lf 114912724082885)) (lf 3260675)) (node (node (lf 14295408787) (lf 918839888643194924) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 1103490773108179006) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 7969759141945038684196) (lf 48934106488855) (lf 48934106488855)) (lf 3522861)) (node (node (lf 981886983952629915) (lf 1117009268303364154) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846779546229620890) (lf 7453250292487068925960) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6376054815) (lf 7453376419664914595896) (lf 6376054815) (lf 6376054815)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 125357211287563) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1103483073171226636) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 7969687075554907602964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 679987)) (node (node (lf 10604380294) (lf 1117012564825030684) (lf 10604380294) (lf 10604380294)) (node (lf 1417261) (lf 1103473179177041956) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 6494019610548032061466) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326221)) (node (node (lf 12282224791) (lf 136351656099892) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1103500669518282826) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 7969903257133114802212) (lf 135804116066455) (lf 135804116066455)) (lf 3359035)) (node (node (lf 121506572230805) (lf 117660629909590) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405495) (lf 6051198665889813790732) (lf 106115691405495) (lf 106115691405495)) (node (lf 663585) (lf 8560289163674697580624) (lf 663585) (lf 663585)) (lf 3539303))) (node (node (node (lf 1237127) (lf 119853613269003) (lf 1237127) (lf 1237127)) (node (lf 125355869642884) (lf 1103486372243030036) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027366537) (lf 7453367392674450538516) (lf 14027366537) (lf 14027366537)) (lf 2023543)) (node (node (lf 10805715081) (lf 7113965608) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 1103489671985922086) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 8560027928508030550048) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 14564139159) (lf 136353669611572) (lf 14564139159) (lf 14564139159)) (node (lf 135801968320663) (lf 6051198663690790535176) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 7453313359374526644262) (lf 16711885013) (lf 16711885013)) (lf 3162439)) (node (node (lf 1302559) (lf 1117018065604477004) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 7674521151578461880332) (lf 106115288670369) (lf 106115288670369)) (lf 1603336999258325028) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 16643325963) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 136354743533668) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7453223273088327909388) (lf 1613893) (lf 1613893)) (lf 16712016101)) (node (node (lf 81000834017446539126980612) (lf 85769020833820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 1103500666028621846) (lf 26940786663433) (lf 26940786663433)) (node (lf 14631403723) (lf 7969759134248457289750) (lf 14631403723) (lf 14631403723)) (lf 1941693)) (node (node (lf 14161240211) (lf 136354072313896) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 1103500667773452336) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522401300) (lf 7305658340891777351716) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326247)) (node (node (lf 85232590831888008332066826) (lf 1117009268034928694) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 7674584199774221926408) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253801626) (lf 7674755355251759988778) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424597))) (node (node (node (lf 873787397950718084) (lf 16643424267) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 1103496267042521096) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 7305739392490930634764) (lf 13758931077) (lf 13758931077)) (lf 1941681)) (node (node (lf 253969) (lf 1116994972638724124) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 1103473178908606496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 121509793849541) (lf 7305631313796454940698) (lf 121509793849541) (lf 121509793849541)) (lf 3547567)) (node (node (lf 954848892909928580) (lf 105564659859500) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 837769598262853778) (lf 1103509464806129726) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 7305703376888051138596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309873)) (node (node (lf 18143888236565) (lf 1117018064396517434) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 7969786148149640167432) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 7969903268128231079992) (lf 14967070879) (lf 14967070879)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 1026932871938015243) (lf 10000375941) (lf 10000375941)) (node (lf 29139809902597) (lf 1103496267310956556) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027382981) (lf 7305631310497920057364) (lf 14027382981) (lf 14027382981)) (lf 2007251)) (node (node (lf 3288473613) (lf 136349911662620) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 1103486373316771876) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 7969759136447480545306) (lf 5436465227) (lf 5436465227)) (lf 3260687)) (node (node (lf 118208171532435) (lf 116561118134324) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 1103503968992739416) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 6789167522324991524902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522875)) (node (node (lf 103914654638229) (lf 119859653165146) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575583) (lf 6789068428839538032652) (lf 12953575583) (lf 12953575583)) (lf 7181492323) (lf 3457387))) (node (node (node (lf 9740061023700435124228) (lf 125351171489803) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 1103496267847827476) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143185) (lf 7969930269934786052116) (lf 15638143185) (lf 15638143185)) (lf 2040055)) (node (node (lf 14027071633) (lf 100062403674152) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 1103500667102363686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 7453232291282698944544) (lf 14430150867) (lf 14430150867)) (lf 3277083)) (node (node (lf 12416360585) (lf 136354072313908) (lf 12416360585) (lf 12416360585)) (node (lf 9076626847213796245654) (lf 6051207670890045292552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 8560118003799113007142) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 6375612447) (lf 1117012568583127124) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 6789095450437302304780) (lf 869299194036617376) (lf 869299194036617376)) (lf 125909316706469) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 1026915279751708683) (lf 548899) (lf 548899)) (node (lf 1297054836638056464) (lf 1103464381204840456) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11953868503918561476612) (lf 6272640659568023879692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 199018786078794)) (node (node (lf 95118293082253) (lf 7895981168451274506268) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 1103472078994309146) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 7674728322658879438870) (lf 44535388921925) (lf 44535388921925)) (lf 2023615)) (node (node (lf 46732801122323) (lf 16643866664) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995944592) (lf 1103489673193881656) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406084) (lf 8191102056431446442020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195179)) (node (node (lf 102814874558611) (lf 136351656493110) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 6494001586253917896712) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 7305739412282139934768) (lf 14832853197) (lf 14832853197)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 105565598990347) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1103463281961631756) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 7969903243938975268876) (lf 125908377247941) (lf 125908377247941)) (lf 15906709713)) (node (node (lf 385035) (lf 105563586084892) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 1103486373048336416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 6272631660065350516762) (lf 130305886871693) (lf 130305886871693)) (lf 3260681)) (node (node (lf 10256632915856606773254) (lf 8412679162496524402732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11363446580124630417428) (lf 1103500669115629636) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881943) (lf 8560081973902582349860) (lf 122610110881943) (lf 122610110881943)) (lf 3424565)) (node (node (lf 1279039888305635348) (lf 136353133625420) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864795044787617948) (lf 8560181037701221892104) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 778329) (lf 7969930293024530235454) (lf 778329) (lf 778329)) (lf 3424613))) (node (node (node (lf 13221666949) (lf 136353132675083) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 1103464382010146836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335815) (lf 6493992585651732906004) (lf 14564335815) (lf 14564335815)) (lf 2023603)) (node (node (lf 5435957257) (lf 963864884028997672) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 1103496268921569316) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 7453340374375221149722) (lf 6375989323) (lf 6375989323)) (lf 3195157)) (node (node (lf 10134659209) (lf 12885737524) (lf 10134659209) (lf 10134659209)) (node (lf 135802505339063) (lf 5682227753418909384712) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401685) (lf 7010555472807673069606) (lf 5973401685) (lf 5973401685)) (lf 3309887)) (node (node (lf 103914386137229) (lf 125357211336804) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 7453151215494289850380) (lf 12819292319) (lf 12819292319)) (lf 15369789603) (lf 3482023))) (node (node (node (lf 1188972292932182022) (lf 7114375179) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 88859811120685952419553286) (lf 1103466581167652886) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044953874766020804) (lf 6789140491931134230550) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 2023607)) (node (node (lf 1543675923) (lf 116561118134312) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 1103483075184492586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 7453250305681208459296) (lf 14698602707) (lf 14698602707)) (lf 3522845)) (node (node (lf 14563942537) (lf 16643833908) (lf 14563942537) (lf 14563942537)) (node (lf 31339772813353) (lf 5903651732698609958920) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558297154224209946) (lf 8191246172719034187814) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363)) (node (node (lf 4228112407) (lf 136353669759060) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 7674539165976971395084) (lf 5033730115) (lf 5033730115)) (lf 9003056068993060733092) (lf 85768752300043)))) (node (node (node (node (lf 1335429) (lf 12885327883) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 1103473177297993736) (lf 10805813393) (lf 10805813393)) (node (lf 13758931139) (lf 8560036924712169029644) (lf 13758931139) (lf 13758931139)) (lf 1941733)) (node (node (lf 112711552835717) (lf 85768752496668) (lf 112711552835717) (lf 112711552835717)) (node (lf 31338833158153) (lf 1103483074110750746) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495239061920104516) (lf 7674755344256643710998) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3162371)) (node (node (lf 10182836931262867980292) (lf 94565113954348) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187603) (lf 1103500668310323256) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834291348) (lf 7010528450110397169700) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3375405)) (node (node (lf 120409073901723) (lf 981890284366020666) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 7674593206973476683784) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 7969903263730184568880) (lf 14832738461) (lf 14832738461)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 116561118552148) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 1103472078054785036) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 6789095454835348815892) (lf 56630687883331) (lf 56630687883331)) (lf 129757943038128)) (node (node (lf 81605370723245044590002182) (lf 1117004868243521564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11544125602) (lf 1103496268653133856) (lf 11544125602) (lf 11544125602)) (node (lf 121509793800333) (lf 6272640667264605274138) (lf 121509793800333) (lf 121509793800333)) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 136350985404460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772796951) (lf 1103500669249847366) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976631447) (lf 7674674287159932289060) (lf 122609976631447) (lf 122609976631447)) (lf 3359031)) (node (node (lf 88521223397517) (lf 116561118281812) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179320012849198) (lf 8560289124092278980616) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 778273) (lf 8560262136579375169606) (lf 778273) (lf 778273)) (lf 3359079))) (node (node (node (lf 188423) (lf 136353669611531) (lf 188423) (lf 188423)) (node (lf 125355869642914) (lf 1103473178103300116) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564253833) (lf 7305658332095684329492) (lf 14564253833) (lf 14564253833)) (lf 1108019663920054450)) (node (node (lf 9731940489) (lf 112155286732840) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 1103475378334548006) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712333) (lf 6272631663363885400096) (lf 1712333) (lf 1712333)) (lf 3211543)) (node (node (lf 12416458903) (lf 136353132675124) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841255) (lf 6493884492663606050824) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384981) (lf 8560081975002093977638) (lf 14564384981) (lf 14564384981)) (lf 3195205)) (node (node (lf 8117414157133615939732) (lf 16644571242) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 8559955859918876213260) (lf 106115691323553) (lf 106115691323553)) (lf 57731139018789) (lf 3473779))) (node (node (node (lf 106507) (lf 16643866635) (lf 106507) (lf 106507)) (node (lf 100066766635142) (lf 1103475377260806166) (lf 100066766635142) (lf 100066766635142)) (node (lf 1044953874766020744) (lf 8560027923010472411158) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1121531563521933496)) (node (node (lf 10134659219) (lf 16644571176) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 1103500667370799146) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7969930276531855818784) (lf 14698569875) (lf 14698569875)) (lf 3277089)) (node (node (lf 972865490509791368) (lf 918839889314283574) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16711622839) (lf 6125039683181291503624) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 8560226090190170095654) (lf 122610379350171) (lf 122610379350171)) (lf 3457357)) (node (node (lf 10805829783) (lf 1026938369899003990) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 7231844329804901122060) (lf 14161584323) (lf 14161584323)) (lf 57731273482279) (lf 9060122664))))) (node (node (node (node (node (lf 286725) (lf 125351036780555) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 136354072412250) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 6125057699778824273932) (lf 14161633475) (lf 14161633475)) (lf 13208400238163494748198)) (node (node (lf 42334217805837) (lf 105563585576988) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 1103490770423824406) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 8560036930209727168534) (lf 120410282221763) (lf 120410282221763)) (lf 2007261)) (node (node (lf 12013723795) (lf 136353669611560) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 1103490772168654896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522516036) (lf 6494001601647080685604) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227943)) (node (node (lf 1269787) (lf 136352328237110) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 6789140484234552836104) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7305739408983605051434) (lf 122610245001371) (lf 122610245001371)) (lf 3342673))) (node (node (node (lf 1335443) (lf 7113965579) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 1103489669972656136) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 7969786150348663422988) (lf 125908377182403) (lf 125908377182403)) (lf 15906480301)) (node (node (lf 918828892453732493) (lf 1116992773615435804) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727649128457) (lf 1103500666297057306) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301387) (lf 6272613645666841002010) (lf 121510062301387) (lf 121510062301387)) (lf 3285391)) (node (node (lf 117108525670547) (lf 954868685662224428) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 1103496270666399806) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8191120070829955956772) (lf 47834326425623) (lf 47834326425623)) (lf 3178801)) (node (node (lf 981886983818403986) (lf 1117010367815008314) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855786745484361882) (lf 6789194527430081380360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913148743045081579550) (lf 7674737348549831868472) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 12885737483) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902627) (lf 1103486371706159116) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736550504854511622) (lf 6125039689778361270292) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1666396739890462770)) (node (node (lf 1187857) (lf 1026906484061798428) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 1103475378200330276) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 6789167515727921758234) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162383)) (node (node (lf 14429708439) (lf 105565598990388) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123407855654) (lf 1103500669920936016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 8191264186018032074788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440955)) (node (node (lf 103914386186381) (lf 117660629942358) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 6124985642184786214924) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 8560289168072744091736) (lf 1859683) (lf 1859683)) (lf 3359083))) (node (node (node (lf 1368199) (lf 119853881704459) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1103489670777962516) (lf 1368103) (lf 1368103)) (node (lf 15638143173) (lf 7674728321559367811092) (lf 15638143173) (lf 15638143173)) (lf 7986798679)) (node (node (lf 11879456905) (lf 16643424296) (lf 11879456905) (lf 11879456905)) (node (lf 103915460010125) (lf 1103490771497566246) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 6494001599448057430048) (lf 5839167571) (lf 5839167571)) (lf 3162395)) (node (node (lf 10805747849) (lf 1026938369496236084) (lf 10805747849) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 6124985639985762959368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777877) (lf 7674674288259443916838) (lf 1777877) (lf 1777877)) (lf 3211591)) (node (node (lf 2214846491) (lf 136353132888140) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 7969669056758351577100) (lf 869299194305118384) (lf 869299194305118384)) (lf 1603338648727093284) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 94561490010123) (lf 548875) (lf 548875)) (node (lf 8191210140627843104918) (lf 16643866726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 7674584201973245181964) (lf 55531042021443) (lf 55531042021443)) (lf 1908965)) (node (node (lf 86321394720901) (lf 136349911154716) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727649128487) (lf 1103503964563554326) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860459299010) (lf 7305703369191469744150) (lf 119860459299010) (lf 119860459299010)) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 125351171489832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 1103503966308384816) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 7453232293481722200100) (lf 117112149942421) (lf 117112149942421)) (lf 3408169)) (node (node (lf 85232590957989897410068490) (lf 1117010367546572854) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 7969732104954111623176) (lf 105016045559979) (lf 105016045559979)) (node (lf 990912328639266970) (lf 7969903260431649685546) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473749))) (node (node (node (lf 1089541) (lf 105565330522123) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 1103500665089097736) (lf 6644097059) (lf 6644097059)) (node (lf 15369674949) (lf 7453313345080875483148) (lf 15369674949) (lf 15369674949)) (lf 1908945)) (node (node (lf 385041) (lf 918839887569453084) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 1103475377931894816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130305886871749) (lf 7674566195271317061658) (lf 130305886871749) (lf 130305886871749)) (lf 3178761)) (node (node (lf 1237015) (lf 136352328155180) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 1103490773510832196) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 7453277329477995986980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326257)) (node (node (lf 18143888236557) (lf 136351924928570) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 8560081958509419560968) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 7969930289725995352120) (lf 14967038111) (lf 14967038111)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 112157031759883) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 1103500665357533196) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564253893) (lf 7674566191972782178324) (lf 14564253893) (lf 14564253893)) (lf 2007219)) (node (node (lf 5435957261) (lf 136349911695388) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458404) (lf 1103489671851704356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 8191120065332397817882) (lf 5436465223) (lf 5436465223)) (lf 3293455)) (node (node (lf 118209782145171) (lf 117660629778484) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 1103509466550960216) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7305676356389798494246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162431)) (node (node (lf 121506840682645) (lf 119859653197914) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309471) (lf 7010429357724455305228) (lf 105015911309471) (lf 105015911309471)) (lf 6913024067) (lf 3506539))) (node (node (node (lf 1188959098322862084) (lf 125351439925259) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88858040197222780681601030) (lf 1103500665894404116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335753) (lf 6272586621870053474326) (lf 14564335753) (lf 14564335753)) (lf 16712130775)) (node (node (lf 14027202705) (lf 136351656099880) (lf 14027202705) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 1103503965637296166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 7674593220167616217120) (lf 14698586323) (lf 14698586323)) (lf 3375389)) (node (node (lf 14563844233) (lf 125351439925300) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 6124994647185017716744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 7305766428382346068006) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 2080595991) (lf 1026937270387376212) (lf 2080595991) (lf 2080595991)) (node (lf 869298094524989600) (lf 7231817308207136849932) (lf 869298094524989600) (lf 869298094524989600)) (lf 128108474179749) (lf 9060024331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565113888779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 1103466580228128776) (lf 10805829789) (lf 10805829789)) (node (lf 11953940561512599404548) (lf 6494001588452941152268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 199018786078762)) (node (node (lf 112710479126669) (lf 1116987276057215004) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339370061861) (lf 1103473178505953306) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921869) (lf 7453376400973216923670) (lf 44535388921869) (lf 44535388921869)) (lf 16577716415)) (node (node (lf 29139004465157) (lf 105564659417132) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 1103490772705525816) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 8560036937906308562980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244331)) (node (node (lf 120409073885339) (lf 136351656525878) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 6789149491433807593480) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 8560118009296671146032) (lf 14832853149) (lf 14832853149)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 102261426962443) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1103464381473275916) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 8560199054298754662412) (lf 125908377182341) (lf 125908377182341)) (lf 15906709681)) (node (node (lf 385055) (lf 105563586117660) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 1103489671583268896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 6493992588950267789338) (lf 114912724033677) (lf 114912724033677)) (lf 3293449)) (node (node (lf 10256777031044682629126) (lf 1117010366875484204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387137825643986964) (lf 1103503967650562116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415303) (lf 7010591500505180471332) (lf 135804250415303) (lf 135804250415303)) (lf 3473717)) (node (node (lf 1279039888305635340) (lf 963886881375436884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 7969903241739952013320) (lf 1564735) (lf 1564735)) (node (lf 6376071201) (lf 8560262132181328658494) (lf 6376071201) (lf 6376071201)) (lf 3457381))) (node (node (node (lf 13221798021) (lf 116555078336523) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1103466581033435156) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077639) (lf 7969732111551181389844) (lf 15638077639) (lf 15638077639)) (lf 1859795)) (node (node (lf 3288604689) (lf 1026915279751708712) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511147) (lf 1103500666968145956) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 7969903251635556663322) (lf 6375989319) (lf 6375989319)) (lf 3227925)) (node (node (lf 12416376981) (lf 12885770292) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 5903588682303826657288) (lf 101717107859607) (lf 101717107859607)) (node (lf 189121973370964) (lf 7305703377987562766374) (lf 189121973370964) (lf 189121973370964)) (lf 3350935)) (node (node (lf 121506572181645) (lf 136354744238180) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299327646) (lf 7674512144379207122956) (lf 864796144299327646) (lf 864796144299327646)) (lf 125359560868002) (lf 3359091))) (node (node (node (lf 9731907717) (lf 16644104294) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 1103469879702585366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882010476680) (lf 7010501420816051503126) (lf 972891882010476680) (lf 972891882010476680)) (lf 16577650871)) (node (node (lf 1812111379) (lf 119859653066792) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 1103489672254357546) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 8560081971703559094304) (lf 14430134467) (lf 14430134467)) (lf 3178785)) (node (node (lf 14564139169) (lf 16643866676) (lf 14564139169) (lf 14564139169)) (node (lf 1405154423445291048) (lf 6051225685288554807304) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1558295504352788506) (lf 8560181054193896308774) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342667)) (node (node (lf 6375596055) (lf 136353669791828) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 7969687071156861091852) (lf 5033746499) (lf 5033746499)) (lf 9003074083391570215076) (lf 136349911932956)))) (node (node (node (node (lf 1597573) (lf 112155286732811) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 1103475376321282056) (lf 12953329821) (lf 12953329821)) (node (lf 14295802051) (lf 6789167508031340363788) (lf 14295802051) (lf 14295802051)) (lf 1941709)) (node (node (lf 112711552966797) (lf 85769020932124) (lf 112711552966797) (lf 112711552966797)) (node (lf 57728185999397) (lf 1103486372645683226) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495239061920104460) (lf 7969903249436533407766) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 136350984994860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 1103503966845255736) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 7305676355290286866468) (lf 1761367) (lf 1761367)) (lf 3391789)) (node (node (lf 120409073868947) (lf 105565599383610) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 7969741112153366380552) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 995415378645057692) (lf 8560262124484747264048) (lf 995415378645057692) (lf 995415378645057692)) (lf 3342681))) (node (node (node (lf 2483200005) (lf 116561118134283) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 1103473177566429196) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 7231817312605183361044) (lf 56630687948871) (lf 56630687948871)) (lf 974899)) (node (node (lf 1187975) (lf 1117009266290098204) (lf 1187975) (lf 1187975)) (node (lf 12483657899) (lf 1103500666699710496) (lf 12483657899) (lf 12483657899)) (node (lf 130305886822541) (lf 6789149501329412243482) (lf 130305886822541) (lf 130305886822541)) (lf 3244301)) (node (node (lf 10671546515) (lf 136350985437228) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930791) (lf 1103503967784779846) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 8191183121224739258404) (lf 118211661586583) (lf 118211661586583)) (lf 3408183)) (node (node (lf 121506840682651) (lf 116561118314580) (lf 121506840682651) (lf 121506840682651)) (node (lf 1432179320012849182) (lf 5534689831825006821388) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 729169) (lf 7969930299621600002122) (lf 729169) (lf 729169)) (lf 3408231))) (node (node (node (lf 319495) (lf 117654858416139) (lf 319495) (lf 319495)) (node (lf 1026915284114751620) (lf 1103475377126588436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995657) (lf 7453232284685629177876) (lf 15637995657) (lf 15637995657)) (lf 2040053)) (node (node (lf 10805715085) (lf 116553870114856) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059277) (lf 1103478676869480486) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432081) (lf 6493992592248802672672) (lf 14027432081) (lf 14027432081)) (lf 3227927)) (node (node (lf 14563942551) (lf 1026937269984591924) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 8559919828922833928200) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 7010591501604692099110) (lf 16711885015) (lf 16711885015)) (lf 3227973)) (node (node (lf 8117414157133615939724) (lf 1117009269511323724) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 7231799293808627335180) (lf 106115557171377) (lf 106115557171377)) (lf 1603338648727339076) (lf 3506547))) (node (node (node (lf 221195) (lf 774704900767809564) (lf 221195) (lf 221195)) (node (lf 12215181446) (lf 1103478675795738646) (lf 12215181446) (lf 12215181446)) (node (lf 1044953874766004360) (lf 6494001593950499291158) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1121531563521802424)) (node (node (lf 10403094675) (lf 954875276826345512) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 1103509463463952426) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 8560226086891635212320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178789)) (node (node (lf 972878685320429716) (lf 954868686333313078) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711688377) (lf 6493974564656153624584) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439179) (lf 8560262118987189125158) (lf 121510733439179) (lf 121510733439179)) (lf 3490125)) (node (node (lf 12819112095) (lf 1117018066275565654) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 7305631306099873546252) (lf 15235326147) (lf 15235326147)) (lf 57731273252903) (lf 3489988619))))) (node (node (node (node (node (lf 548869) (lf 9060532264) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 136354072445018) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 6272631652368769122316) (lf 15235375299) (lf 15235375299)) (lf 1908841)) (node (node (lf 80999653353768227677749252) (lf 918820090991149084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241189) (lf 1103492969447112726) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860459299010) (lf 7305676347593705472022) (lf 119860459299010) (lf 119860459299010)) (lf 2007229)) (node (node (lf 14161207443) (lf 136353803845672) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879504) (lf 1103492971191943216) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522515988) (lf 6789149506826970382372) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260711)) (node (node (lf 50031738724379) (lf 1117004869988352054) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 7305649318299359805448) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867210) (lf 7453340383171314171946) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375445))) (node (node (node (lf 1597587) (lf 16643424263) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 1103490769484300296) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 8560081960708442816524) (lf 14295867589) (lf 14295867589)) (lf 1941737)) (node (node (lf 918828892453707908) (lf 864793393505976348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57728185999369) (lf 1103503964831989786) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323595) (lf 6789122479731647971354) (lf 130306155323595) (lf 130306155323595)) (lf 3318163)) (node (node (lf 14295474325) (lf 963875884916981804) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 1103500668712976446) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 6789194542823244169252) (lf 52232641372183) (lf 52232641372183)) (lf 3244337)) (node (node (lf 981886983952621714) (lf 1117012566838296634) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953559227) (lf 7305703361494888349704) (lf 12953559227) (lf 12953559227)) (node (lf 14967070935) (lf 8191246182614638837816) (lf 14967070935) (lf 14967070935)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 16644571271) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 1103489670241091596) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036163) (lf 6789122476433113088020) (lf 14430036163) (lf 14430036163)) (lf 2023669)) (node (node (lf 1140957193) (lf 1117018062383251484) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 1103478676735262756) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7453250302382673575962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3211535)) (node (node (lf 14429905047) (lf 136351924568116) (lf 14429905047) (lf 14429905047)) (node (lf 93696104703966975552176150) (lf 1103503968455868496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 8560226089090658467876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473723)) (node (node (lf 121506572230797) (lf 136353804714070) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372703) (lf 6272559594774731063308) (lf 106115691372703) (lf 106115691372703)) (lf 6913040483) (lf 3391851))) (node (node (node (lf 1630343) (lf 136354072682586) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 1103490770289606676) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564237449) (lf 7674755343157132083220) (lf 14564237449) (lf 14564237449)) (lf 7986798647)) (node (node (lf 14026940553) (lf 837769590141796392) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 1103492970520854566) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 6789149504627947126816) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 12416458901) (lf 117654858416180) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 6493920521460625080328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 7969822193439333613606) (lf 16711885013) (lf 16711885013)) (lf 3227975)) (node (node (lf 2214846487) (lf 136353132920908) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118368) (lf 6125012663782550487052) (lf 869299194305118368) (lf 869299194305118368)) (lf 128108474425541) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 105564659351563) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 1103458883646619656) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 7969732107153134878732) (lf 55531042086981) (lf 55531042086981)) (lf 16712016101)) (node (node (lf 95117487743109) (lf 774704901304713244) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833174537) (lf 1103509462121775126) (lf 31338833174537) (lf 31338833174537)) (node (lf 14631395522) (lf 7969786155846221561878) (lf 14631395522) (lf 14631395522)) (lf 134156258083004)) (node (node (lf 1220629) (lf 136354743484456) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1103509463866605616) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 7674593222366639472676) (lf 119311307415701) (lf 119311307415701)) (lf 3522857)) (node (node (lf 102815008792731) (lf 1117012566569861174) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 8191093033839028895752) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 8191264189316566958122) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490133))) (node (node (node (lf 872488965) (lf 136351656763446) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1103503963624030216) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 7674674273965792755724) (lf 14295801989) (lf 14295801989)) (lf 1908913)) (node (node (lf 647185) (lf 981890282352754716) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 1103478676466827296) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7969714100451206758426) (lf 112713566560397) (lf 112713566560397)) (lf 3211529)) (node (node (lf 47832446984211) (lf 1117004869317263404) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387139475112869924) (lf 1103492972534120516) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441748167) (lf 7674638258362913259556) (lf 119311441748167) (lf 119311441748167)) (lf 3375413)) (node (node (lf 15944730714125) (lf 136351924961338) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 8560117987306438590472) (lf 12953559197) (lf 12953559197)) (node (lf 122610177982622) (lf 8560289150480558047288) (lf 122610177982622) (lf 122610177982622)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 112157300195339) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 1103503963892465676) (lf 55528894341157) (lf 55528894341157)) (node (lf 15637995717) (lf 7969714097152671875092) (lf 15637995717) (lf 15637995717)) (lf 2023651)) (node (node (lf 2214731785) (lf 105564659351592) (lf 2214731785) (lf 2214731785)) (node (lf 1351104630041640972) (lf 1103490771363348516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 8560054946807259938842) (lf 6376005711) (lf 6376005711)) (lf 3326223)) (node (node (lf 7896026205551422750854) (lf 119859653066804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 1103509466953613406) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 7453250308979743342630) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244351)) (node (node (lf 103914654638221) (lf 136354073149530) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325111) (lf 7231790286609372577804) (lf 12819325111) (lf 12819325111)) (lf 6913024035) (lf 3539307))) (node (node (node (lf 9740061023700435124228) (lf 136354743771236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 1103503964429336596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077577) (lf 6125057705276382412822) (lf 15638077577) (lf 15638077577)) (lf 16712130743)) (node (node (lf 7674638256168252833928) (lf 105565598990376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 1103509463195516966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 8191102054232423186464) (lf 14295916739) (lf 14295916739)) (lf 3440925)) (node (node (lf 14564139157) (lf 136354743484468) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 6493929528659879837704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 7453340380972290916390) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443)) (node (node (lf 4228112411) (lf 1117018066141347924) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 7305604284502109274124) (lf 1597507) (lf 1597507)) (lf 9003074085041039229124) (lf 16644104203)))) (node (node (node (node (lf 1106053) (lf 136350985674796) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 1103469878763061256) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940565910645915652) (lf 6789149493632830849036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 199018785882154)) (node (node (lf 112711552868493) (lf 105563585675292) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786647049) (lf 1103475377529241626) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 7674737329858134196246) (lf 42336231399437) (lf 42336231399437)) (lf 1827007)) (node (node (lf 46732801187861) (lf 954857684640104492) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1103492971728814136) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 6494019616045590200356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260715)) (node (node (lf 102815008776339) (lf 954868686601748538) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 7305658325498614562824) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 7969885249331675054128) (lf 14832804045) (lf 14832804045)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 136351925198906) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 1103466580496564236) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 8560262104693537964044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906513073)) (node (node (lf 647199) (lf 136352328024092) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 1103490771094913056) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301325) (lf 7453223280784909303834) (lf 121510062301325) (lf 121510062301325)) (lf 3326217)) (node (node (lf 10256777044238822162438) (lf 1117012565898772524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387139475112755220) (lf 1103509465208782916) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441649815) (lf 7305739405685070168100) (lf 119311441649815) (lf 119311441649815)) (lf 3506485)) (node (node (lf 1279038238836817932) (lf 981901279884951636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 8560226073697495678984) (lf 34638576148527) (lf 34638576148527)) (node (lf 778321) (lf 7969903275824812474438) (lf 778321) (lf 778321)) (lf 3506533))) (node (node (node (lf 1105927) (lf 116555346771979) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 1103469879568367636) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382921) (lf 6494001592850987663380) (lf 14027382921) (lf 14027382921)) (lf 1859763)) (node (node (lf 5436088337) (lf 136350984929320) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 1103503965503078436) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 7969930273233320935450) (lf 1712209) (lf 1712209)) (lf 3277077)) (node (node (lf 14563860629) (lf 16644571188) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669479) (lf 6051162634893771505672) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 7453277330577507614758) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 12885770342) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 7969660049559096819724) (lf 106115691389105) (lf 106115691389105)) (lf 1876069) (lf 3391859))) (node (node (node (lf 1122437) (lf 16643833867) (lf 1122437) (lf 1122437)) (node (lf 100066766635142) (lf 1103472078725873686) (lf 100066766635142) (lf 100066766635142)) (node (lf 1044949476048404616) (lf 7305649325995941199894) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 136904835801273)) (node (node (lf 1812127763) (lf 125357211287592) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 1103490771766001706) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 7453367399271520305184) (lf 14430134419) (lf 14430134419)) (lf 3211553)) (node (node (lf 14564139145) (lf 864793395250806838) (lf 14564139145) (lf 14564139145)) (node (lf 171527639580712) (lf 6272586614173472079880) (lf 171527639580712) (lf 171527639580712)) (node (lf 122610379350227) (lf 7969903258232626429990) (lf 122610379350227) (lf 122610379350227)) (lf 3375437)) (node (node (lf 6375858207) (lf 1117012568717344854) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 6125039685380314759180) (lf 13356277955) (lf 13356277955)) (lf 9003074085041038983332) (lf 136349911056395)))) (node (node (node (node (lf 1204359) (lf 125353386082356) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 1103478674856214536) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369543875) (lf 7453250294686092181516) (lf 15369543875) (lf 15369543875)) (lf 1941677)) (node (node (lf 774704907479523460) (lf 136349911253020) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727112224777) (lf 1103489671180615706) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495237412451287052) (lf 8191264178321450680342) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3195139)) (node (node (lf 10182981059645083369476) (lf 1116992774689177644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691405347) (lf 1103509464403476536) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 7453250307880231714852) (lf 52232775721031) (lf 52232775721031)) (lf 3457325)) (node (node (lf 837756402579759250) (lf 136352328269882) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855787295844221082) (lf 8191102041038283653128) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 7453367412465659838520) (lf 1826911) (lf 1826911)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 117660629778443) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 1103475376589717516) (lf 15235113123) (lf 15235113123)) (node (lf 12027664488512300269574) (lf 7305604288900155785236) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 811091)) (node (node (lf 1302673) (lf 963856089278496796) (lf 1302673) (lf 1302673)) (node (lf 102266125508770) (lf 1103503965234642976) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854109071898132676) (lf 7305658335394219212826) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3260685)) (node (node (lf 12282159251) (lf 105565330522164) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930775) (lf 1103509465343000646) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 8560118002699601379364) (lf 135804653068487) (lf 135804653068487)) (lf 3522871)) (node (node (lf 86322065875085) (lf 136353670496340) (lf 86322065875085) (lf 86322065875085)) (node (lf 1432179320012783646) (lf 5682263784414951669772) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 5973352481) (lf 8560262138778398425162) (lf 5973352481) (lf 5973352481)) (lf 3424615))) (node (node (node (lf 581639) (lf 136353804247126) (lf 581639) (lf 581639)) (node (lf 125355399856260) (lf 1103478675661520916) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335813) (lf 8560036929110215540756) (lf 14564335813) (lf 14564335813)) (lf 2007269)) (node (node (lf 11879456909) (lf 117653515960360) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125901) (lf 1103483074916057126) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432081) (lf 6789140497428692369440) (lf 14027432081) (lf 14027432081)) (lf 3277079)) (node (node (lf 12416376969) (lf 116555078336564) (lf 12416376969) (lf 12416376969)) (node (lf 105015642742935) (lf 5682263782215928414216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777879) (lf 7231952430489609371686) (lf 1777879) (lf 1777879)) (lf 3260741)) (node (node (lf 8117414155484147122316) (lf 1117010369022967884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 7305586270103599759372) (lf 106115557171361) (lf 106115557171361)) (lf 1603338648727339044) (lf 3539315))) (node (node (node (lf 352267) (lf 85765396955164) (lf 352267) (lf 352267)) (node (lf 100066766635142) (lf 1103483073842315286) (lf 100066766635142) (lf 100066766635142)) (node (lf 1663051) (lf 6789149499130388987926) (lf 1663051) (lf 1663051)) (lf 9187586568371679461560)) (node (node (lf 12013707411) (lf 112157031759912) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1103483075587145776) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 8560262115688654241824) (lf 1744981) (lf 1744981)) (lf 3195173)) (node (node (lf 972878684649324680) (lf 1026926280371372086) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 136352328261814) (lf 8560009900915381501960) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 8560289140584953397286) (lf 121510733373595) (lf 121510733373595)) (lf 3539277)) (node (node (lf 14966595743) (lf 136353803976790) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 7453205258689818394636) (lf 13624729795) (lf 13624729795)) (lf 56631493189671) (lf 100059182333963))))))
set_option maxRecDepth 524288 in
private def p31731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc63d686f08f8b1f4c3e547c18fa61f023bdc7d30ef51ed63e987b48d531fac35447bb8fd61f123d5c7eb0f751d563aa87aa8f3b1d543ce47858eaa1e123b0c7550ec11e6e3e8879a8e831f443a046fb8fa21bea34fc7e70d3d1d6e3f3875a8dff1f9c37f46458fbe19123edc7dd0c891f563ed86448d531f5432240158d520052351c6a300291a7e34f80148d371a6c00a4e75819e016473a4ed5870a07bc17e83b89da70f141604e3b80ba38ea72cc0f700b63962767c1e51d9d38ae3368e2a8be3197c2f8427b80ca09ea13cc06504f109f6032827c8cf3197433c45158cc214520a7c063029d17be32f85ee8bef197c2fb45f38cbe17ca2fac65f0be9146e330851a8a2f198428b45138cc2144a28cc6610a3119ee32e867a8cff197433f467d8cba19f213fc06504fd3b4625c868e85cb0b943474e759cea01aa767c07d01ea06ac0c44ecd859e3b2e39a871f8fa61c7a72bc0d11cad07661d682ea83af076434681d69d9318941754ec78aba19b433c4e8185f2035418147a983de01741a18e808893019c224471785163b1a375c7170dd51d4e3d487529d8f03443844ec586821c223bac7550ee93b0e26d84be8dcb1f943724ec180f6032c1658039010d04ce07981329d7f009c21b4ebd83f6030a365c029086d02ee36580ba8daf1f4436b4ebb8186037c07481e09d731d8c3564eb780b23ada039c05900e53ade35680729d6b0164147806b000a09b2353c6a7017538ee17d8e3a9d6703b406147718eca1f9c3b84e65861e030a3b3c0591d651b2605d8e6502691b1605d86c50d921f943f086ad0ece3ace0368007087d3ac603280c29d5b07bc03e8eac9d5f0d0c3844ead81ee0d0c7394eab805e022a754c36f02b60d9a350c0d109a21a82753c4cb00b20fd42204ea580b21102751c0d109aa17f435047818f021362750c4df01851b3e36780ba9d3f016409a4e9d82860da274dc6b10f051a8615280590d413a6636280ba84c7098c13747d78fd21f5c3224e9780b20a14019806a8e4f1ac43934e959c6a01ca749c0cf05160bdc3844e4b80b200d4036470980b239a43d4870904da003c0028e4a9cd3016435a86e11cd11a9e35382728ea31f443a84e918dba1ba2363c01501761b1c34f475d8fc21d72747c23105dd1db63aa876c9d1b013416d823104b139461c280bb1ca20622745c03100b2033c0d5806d0da6046a744c0df062539d673a82129d0f0d3c1f44277845e09da742c059018e021c0368e838d621af2740c0f702650ace1c282b29cff13a42d085709cfb01fc15947178fa21c5a38cc7850eaa1b0a360c7190f521b0273dc0df05c20c4a731c0df05c2398a366c6cd01751e263f487889cf30c64198438986320e2273bc319065d1b4e36987e70d5d1a7606d869c9ce30c64738471381761b1c38947118fca1c42382c7e10e0939d637c86b18fc21ac272bc05d0516395a739c05b0176399409d4e71865e38741c447438fd61d0a35dc7e70d7538de71b83049cdf177c720c6451c821eba735c0e11cc7013404f470380fe01741158e6b056a1c0c380c7e70e251a9e73187048d3b010c04f406f8e021c2434e86a70d5a1dac0374e618d9202ea350c0bb0d8a1b2434e86a10d5a1d9c037ce6100dd39b63f087669cd708ac13746a580b61a92734c06b000604ca733c05b02651a9635280ba8dbb1f8436e4e658dba398e3f086c88d4b1a94365472b8d4e1caa730c00708811b663f286d89cbf016c01980cf1cbb01ac71ac0bb1c6a1ab213bc065069e09da72dc7d10dd51b7e10e83ec8d4b1a9436f81329c8f391c3804e5983da04ca72bc03100d539563f287008dcf1f9c3734e5384620b023b1c7e50ec5394637386c78fce1b1a727c0bf0625393636f87d10e0d392e099806b1c931b64723c7e50d593916109811b0dee390e3f386d29c831fac3ea46fd8dfa08a471fc32d007a094271ec6a70e111f1e3f487c684c71c2405d86a70d99096e12d801b04c538ee115826c9c73040c0d34e3781761c9471ac7e50d8938ce032822f04ed38c6032822f04f138be00e802904b138b633a8379028e0c8c1b4473f8cc2109c2cb85128d571aac39f4e1d9c3a1d0a715c6610ab219f2714c2390476196a713c14706d5389604a84c89c47061c0d947318fd21cc2710c23500551cee3f5873a9c3f1984275855b0b32049c28a4e1d8fd61cba70dc4e70a0d1f663ec86449c331bbc3c5c7e30f151e7e3cf87eb0dd9385e3c38e158fd61e7a709c0e90625384632e86110cf1383e2b88e0d8c8a1e843f187d88f271fac3c94e0b873e0e8419382ba9c13380432d47338fc61cca703c3e91c0b0c440614e0389d215c2313c6270d1d380601280270ba937fe11f82ba9bfb0ebc3474dfb89ca14126fcc23304620e8a6fbc3a31beb08c415d4df3878a0e7a6f8c3ff090d37be1ff848e9bdb0ea41d14deb8ce2152a6f4c2090a8216ba183c2f9060e0efc392874d8fca1d326f3c3ad0d1d37866ee8de10a9537963b48de38fa21b7a6f0c6711bb908d611982350cb5377e32786550a9137760ff85ae9bb724b41d4899e8d031974340454d8cba19ac33e45478a9a19442a34dd987f2128c2434dd78c4a192c6eac59b07621a3a6e9c59b0d1d374624086168f631fa43d84dcf890215d26e6c10b0341372e27784f1005509fe11b827e9b9316846e3c4e90add) (ReplayFast.packedGroup 6 0x3d141784ff985620e2c30a8ff78f8a1d1a7fac7b50bb93fce1248f969fe313cc2c64e83805e01b474187d09fdf0ebc7f6c21d07cd3fae336867c97e706c40d58bf2980706bc6014fe98cda158433e4fe789e6169c2c74fe58ce21a627f1c23704f13f867258fdf9c92399a7eec04f01453f6e11e823f0cb53f6632d823f07453f5e7c283b101413f5607483e306253f4e07b86c89fa3122424785931f213f3e04084d30edd3f361528fc11ad53f2e17f81f71cc13f2606880d31a5d3f1e1018399033d3f160748faa9f8703a47ba4fc19f822eb41478d5a9f830a8c14482a117413efe2798f649f7b17242f14fbb892a124c5e74cf799ee10fa00ac77500293ee607580dd17a93a6e74d84d89d573aac35e4fb781a6132c3644edb807e3b6a7dac0d100d91b4e28186d300d93ece07980f7177d1b4e369811c897312e430f80a29f6307441114faf8212069a7d6c69f0d5d3eae0fe80c29f5300c403646c980b61b22748c1ed03123a4409a4fa780aa00aa7d2c30b075a18947d1c09705dd3e861008103029d3e7e101839907a93e761cc82b885c70b8c7cdc0df01453e661e1832107393e5e2e385de9f2b13942a985069cdf171c7374f938cde182c33d4f9189e616227c7c0fd033d3e3627685129f1717747c4c7ad0f913e1e30d863a9f0b03840514f838e720cba7c0c60b0bdd3dfe2c884ed0a293df627685189ef718342f74f79885a3dde27585169eeb07fc0614f7389d614527b8c7bb0e353dbe21985f49edb387473c4f6b8cea051c1b44f65832a16227b0c5d30ba200aa43bc4ed0b0d21ce328858690d70ea434748638e3e1d1a42ac117036d21161c7868e906b0c341f4482382de076a3f9c8770cba2114435807d00fe3d843e7874b0fe61a3c1d388351046213618c838a8fe73d843e687a500fa02047b288551eba218c2ca85930fe621cc4264f658b2e166442687f31ec221ce03e808100f61f3c3e686f30efa06d42e1849c90d73d94040807b10e6187430d87cd109a21ac3be849f081e215443b8f698ac638427b3c08100fe3d8a7b2c66b10ed3d86040807f1ec121ce040807f0c3621ac4398f638b9218627b0c61710e53d7e30f8de69ebb139c2ba4f5b80ba1dac7368e3d1cc2002c1374f5981ba030a7abc01904b13d562c9858c9ddf084c77780869ea7013c0504f5180a2097a7a7c4411d7201aa7a6c1ff1e9703ac0614f49806e016c0648f4702661b6435c4f478362021a7a2c65f04bd3d0e01a80d1054a01aa7a0c2f90d9a1d4c1dc4f3f8196125c01d808a9e7b00d42208cf79d7201b25ffcbff093233da79dc04301413ce627985869e6f0804081819e9e6b18942634f338b063732798c65b046a00ac2e882609e5f07a473a4f2d83e60d0c7334f2b81fa07e40dc819e856b0bec11582b49e53033401d84990115042e0cf81a30216161a793c1e701e61e7629181350aaa1e743714f258d5a01aa09dc52102753c8e2ea865a9e430a1471d4e518b321a3a201c4030802196a726c07f05fa39423d4c3430f5239341364edd9dba0e1a778cef11c750f861f0868e85db0b8c1764f1f8f7e1e842b74e9781d20f6c18946e99d561ba23f0c02f0fc1391e1138e971c8e09b278ececb05993c6e0d682129e3300bc24c8f1780da3c5674180889e27000c0364f1189321362787c47102f93c3610c80c29d7b018c75e46378c6e1a3a785c0c71e1300bc036471585fa0acc75587149e0f00cc0364f05870a07bc0c44f0384163aca780c61d1ba53bfe10580c28d471bec3514efd8aae13ac39f4efb87e210fa77cc61d0d1d3bde07d814e9deb081c779c06301853bc672380709ddf1aec37b4eed807a0cb408d4eeb86320e1a774c49901113b9e09a8e4d04e93b9609a8de30d45074e0e9868e896f03840ea84b701413b863b786cf0d5a1db47704ee3846a0972770c06b000e10fa76fc65d0d1d3b763a586449db7140c08e4ed1813e028c0e981d51da11b5e36b86a29db30fdc2244ed78b2e1a3a763c6a90e5d0bb625c80a285d30bb434582e89d6b136c31d47818ede1e02756c2130df23aae358806c9d4b1ac40394ea383ca06ac0188e748d831aac32242b5810e1b0415a4e9f9bc60ff6359806c87f7073c0e8868e85cf0ff41fd865a85cb0b9c1724e9983e21dba749c06b1d17392472c4e858e761cba383c6b100d50db671d87071bc639621b2c3650ca60db2131c05d04c51a9e02e86a69cbf033c75a46a181021a823f5c2f71d4501be02f806e8fd3079c72f42b380fe0aca3f3c2f906111f9617f8eac8fc703d474547e180f63a12099c1e702651f7e0338eb28fbb079c74f47d983ce3a4a3e9c4cd1d491f4603d8eaa8e070bec381406b80b201aa038c05900e101b602c806c831301f40c4426d80ba09b2045c07b01150ad603f82b4831701f40c5418d80fa0632221c05f0885110602f8440810f01ec043443f80be10fa222c05f088909c602e827084eb017413a426f80ba09ba139c05d04e504ee02d813a826b016c09a413780b604da09cc05b0271120e0408482811301ec04447cb8cba3b1a3dfc7e30fb11ece3f187be8f2f1f8c3cb47ad8fc61eca38ec7e90e391b563f086d48edf1f9474c469b8fca1a6a3abc7e50edd1d2e3ab874a8e731d5c39c47238eae1c8a387c7570e1d1bce3ab86f28f4b1eb43d2478f8f5a1e3a3bec7ad0ef9)) (q (ReplayFast.packedGroup 6 0x122242ec68b0d12215e0ca88158b1219641d1481380fa01fc30d87211966349469081bb0b72336a390cba9049a091c409456390221a24040807b00fe205430d886d049e0b3c38d87211c2a1df424f840b081e215c2b1851309d613b442e45638ac621ea432c07d00fe2132402c2bb00521222171c7fd10221a2403e808100f601fc2cf82e3102a186c436824f059e1c6c3908e150efa15cc24f88650816103c42b84ed109d0b8e3fe861f0c3643a4402825b010201fc03d8c1f0c36204430f84911a3e2e6431a82e31b22010c5d1829f17512e6603f80811a3e01ec60f861b1022187c2488d811732036c5d1829717512e6603d807f0102307c03e8cc7000202c405280a3035206ec0218cf317460a5c73a4805a1d21ff430d861f010201ec83b8b9905760af400d82310ff218d406f8c351832302c1438ba88ff3186c040807b0ff230646118c0a8ff3186c408849100fa020406d80a7100a06fc1cc87f897331ff430f907721d2186c5cc862b04b601ec0408c0b1832186c611cc2305022ea25ccc81110431244051801b057520166608cb717122ea23fcc1a9010201ec03f81bb17322e2440287f910422ea6402824f0ff12e265d48b89051634b25d4c281050a2ea25cccd0d1ade31746ab8ceb17320a5c86950e98ffa186c408861f092202a400080b300fa01ec03f8489091600a400e858504c20aec5f48cb301460b8c06d8cc316ee0a5c873c06b21cb1ad43958308904b15a441248158c3e205242ec08110ba372443250e38ca60e72870c24f059d213e2b285129097065486248258c1e422a408c61b1022187442548118c3a187c03d807f1022093c4278821859e3dc47b3481d86420d9a406c5570a251ff6412861b10423d9c3e6877d010201ec30e881d093e187c406807f0f9e1c8c3fe85db059d1ff630f880d0c3620844128f670f921eb42e485df04921ff27f9c6091fe5437e3d8870ca1bb140c08f50db804a006412f46c58d8a00040068cf6a1b30e7c1d283a91bfd435e1f18222a1ab034403750d380623cba828c3f108853d3e07080a49d030b14740406f9e9e01ba115c22b20a1434633884f30b4e1512867c5a71f2132be028812a9807103c7de4bf597ea300c65750cd93e6103c4f250cb80c2036c0614f3b81b63cea864c2d30bda431e118825ca18b13b42c450c387e6124c2415077846e0aea695d077051634aa860c0cf00d5105602085db082942fe068806aa17b154c4df50bb8c9e192432a90b99c5209e285bc04f013d42d614582f71cb942ce32586470a9d42c60dd80a0a15f139c28250ad8ad616ba855c585034142a60f380d50d91429e12c85f4a14b06c4777c0c91ddd306603d808118312fd60d881ab17e9428e328865906dd42860fa909f8a4e04d284ec593098934ae1428d2aa137019c00b80211e8a2b3a84cc1b10192022284bc67506dd425624b8088a127195428c509186861f62045c2cb0115423e03380630caa193c2a7508d87560682723c2851c8d422e3358678a1131da47368de31cc2002409a50738caa193c2a54bad975a2e827e9c2ff1d5d32ae0178e5c97fb36141638d9297df2fbc65581af17f92fbe0d881ab17dd2dce312809d09912d861fa848296bf07b47e94b558ce241ca5a9cb5316c22d440d68b5e96a72d4c5aa81af16e52d4e0d881ab16a53eb67d6806c9e9f004c0028f4ea10f124421b50858c3617ba841c03500da420620a907f8eb61aba83ec5c70bb941ee1d6830d07d941e6311868e98f731ec1498b6a9e7b0fc479e50779a160a5c6aa4ec79d8e0cba5d5c281050a2eaa83ac7270609390618b824d0b8e3e5c3338e40a0e7019c03184eb0a9541c63ad8412a0df0df480d506d8cde19ea5d6c281175941ae5bd828d16f941a614982a519c9343e1e283a707d131862ca868e96cf31845b3829318ad2e2e68782931715419e14582851a4d2ede1428bb6a0cb008412f50638c16097a830c06500c60f241b24ffb8d0e3fea3b3c6b30ed21d9a037c06f04dd417e32a8659048141761d4839e8e0f1c1c3c147738996124c24184130eba1dca67accf5051633c282dc3f9090d4166714827a9ba70eac6e950578ada063282ac4070cb5414e2c28df0a0a30bec13a504f80a610dc287847aa09b041c29e814e9f1f06fc7c7504b83823e3a824d0450cb5411e07e81a6a08b101c24450438f8a184a6e8cdd11f331f143d1481f8f761cba401c3a71f311fee3fd8803048e207a3fdc24f04921fea707c31d030e383a820c79f036940fe1d3868ea07b13ac81dc6750cb540e62e485dca06f051c33a8c46a06b19cc1e48698a0671df43db50318b923e2e7c58612a05f1724816c7af20571eec30950298762189404e82eea04f107c218802a9d7f006475f5025809e029a811c5c91f07177c7c187b8a0431ebc33382690f56180a80fc5690d0134262b3867c992710b423c4be3867e34223c9c7930a592f766498be309262f72649c495092e324a80ec30105a1406e33585690cf9406620790178fb640563c78504a027186c3474c478abe152261dcc47187606b45e550118bbe403e3da8734a01b0c5c198500b8b92177a804c4810c2531c668d8c710686340a803c5c905621852802c4810add361e126826918dd322615884811b0e32241a18d4ea00717241589001890218627ffc7390f213ff62cf86989ff7) (ReplayFast.packedGroup 6 0x25c420780850b8e127c3bc87ad0f161774303897521161f2c2a88dfb12cd252623f89510b9225242078915010a40ae24f902b0eed446602680a6a22f15a4708511581ca0c4a42bc5950756215a82ac40520a91dfe08b849f0ef21dfc3c586f30a12215427181850b113e06014801d1f01444e042849ea22303b4189510f8b124436325868ea20b093c04282cea14f093c18b8334a0c70e9c19083c3073d3e0620383f9214d205630685f08aff0134050457d87520b5440a857d220a3b7c2bf83a30cae0c9c7c084890046007473280c305d60bbc07090630c753e0605f8489003a0fe405082f11f02097a882c3a9220a15f41d4881521c643dc6b783b512ae22dc08b898513b20c5c33388fb04d20dcc742c3451d0a4032885d00f066944268218734a20f093447d51038f6e1ee439c878f066a190c284457d85aa0ea4881857d075244166b789bea2070b541d4857d0752440c6b789daa20720541d4847f1ade0abc4ab90f7116e045c4ec89850b9618643e48733201a44061b988faa1ff16f424d50fd8c1a409c2f785f7080e095c01550fb89f606742c450f9849a3e5a6b7c3c51ade1a642bf90498ca61c827fdc1171ff515f632e866b1e323b7c1ca857d209143de1e790f58ce61a62832c55313f9415e2078dfa9f470ffc24448158b2a065482b42d585aa205486e906507520f447d150658752438a40ac2d50b2621ac32f83a920ca20540cd8edf108e3e8a871d0e30d3141962c983a91bce0c347d2864b05d60bbc2c4809b033641940614fa39cca3e8c0614835875a20d230bc6171eb943b605f90ec9c3338647ca50f38b2e128c28984ef09da123a878c6710cb543be6e489c6a1db0684769c027091d1cfe1fc873e9baf1f243d690388e7f159c28942d98aca1cfa16ac2d505b2419c1d8859b0d1e191c87742d9a0ce3b4c16c8dd7137d3b4e16c8ed321d9385e08b8e169da711fc6eb90ef0cc619c433989db139e27644e3898509ce3b4a877d0dd0d32123c1ca83d1080a101c1fc865b01861a1404b84df099143b66eb8956a1d7009416050e9803a097a86ec023091d4366321832ea1af085406150c9880e123a861c78f0f6d4266247840707f217ba834c23f046217c2833c2c10052123a7b2c20102060682769cdc9062e172c7064e179b92385c7ca4dd78cba123c20284071bad3876015832909ee196a4e0c4e71eba385c282479f91ee22c44e4897f1382045c1b9900d0f3e37226ebc66b0cb60e5434c479f8e661e8230bc79f10a90b6615b83a9061a123c01382d91da64174329869885b30e640d081f907d10b5616c82d485bb0c2c17942d985ba164c16c42dd85ba02741d881910c2e0b02426c84d1c3a39da30bc0210462399417942dd8b26065416ccdd70b110b5616a82d90b261624325865120ce164c23f8de7055e1a641da89bd1296185c3e7874b1dd6265a16cc2d505ba0b624ccc7bf0f92186216ed06705ba11fc2c98f910b12192c3288de7055e1a641da86170f921f3c3c5874b1dd62664453899d822e3e5216ec47f0b263e442c484e30c9619448338de70d1e1a6416e82c100420abc4ce86169dbb18445d4499d8f9e1d2c3e4878b076a0abc4a2894d070e154c18e8505127e102c1e98ea109910b6616a90670b2616247c890690caa194432584e30b26379c157868f0d320b641da8f65133a27144e989d7063219942e38edca0d3192c2c98de712a9419e2c990578b12192c435503d862e1efa7fdc73920193f5e12b85f49f9b136c306842908ed3f2e3df87c89f7f07e40614f65885217d27a3ce5305e53b160be846702f10b567628f471eca136c16a4fb1846e0b027b2c01b05813d1e05f82c1004a067a78cc66b0d313a4607e812a9c9b0dfc0be42d59d22164c2648ec51c9a0eb416a8f371dd20b040128ba902561194234817a9dd307e41114ec58b260ea41cc8d6e9d6b2b045a785b916913a462c982dd012e39367268d6e9b0336042d885bf157d39367e38203003e030a6f9c65f0d1d363e6c08b449b17154c4b44d81957a16e45a54d6f8d1e355e32386989a5b01a47e64d2583de393268fc03f21b933d63418ffa8ecf034c3b34ceb851e3b123b9c3f30ee5336e8348cf4998301747e547a985fe1ea238bc2f70e2d32de32b90d8811703a486b40398072022a659c28f20cd31760f89056986b198481e413b83ea04ea25cc0e10971308e0668ee8983307fc7d84c0b81ee3a42603c0371e8d2ea630e8eb49747033478c42b385fa0aca3f3c0d50fcd212e2c8884a973301548644b738996430a410c2052155204e01b90989023166c5b947fd81c23f5a3fcc5951f7d0bb607082ec8267016c09947d1818e1f42390c3a71be512de1028f3285c7012c25b408d811a0b8c03d80810c3e186c3fe872104b6302a390c61b0c3e1c822b1c48b091213b41fc8518857f122c2448029080a3d9415f42e385c6023403d807f0ffa187c30d825b0e42301a171c7fd0c3e20442488804811b1ff417188131042038406e80df0c3e2044248808100fe2e8c0468b990ac641dc15d82bd04621fe25d1c08100fe029c00d82bb1733363c6c585b919e5208630f88110922029403e808100fe20846c78cc7037616ec67948138ffa0b8c4088491173203842448029003a187c40287fd10221244053861b04c2204a5ccc8110922187c051886d803a))) (q (q (ReplayFast.packedGroup 6 0xbfc72349b5a09225824d8c3c507cd260e1da869892ff0eac2cc895e92e30f14705496d86420f3c339891b06dd259e1ce8dff0cb525861e2869892bf197c809495d87f212224acc65f064e174c32d494f86fa1a024a6c599024e159428d494b843e0fa249fc3c306f22072495c247065d24962f78f930bed215e27585590a25211632f86211ba5201611a82588f2f252c061473f86420f3c1cf449f86420f3c1ce438f8f2e1e8215fc38f09160e3c24f82bf115a1cfc4ed438f857e19842c8880510ae201415f859109da162430e8edf071e3c62402c2bf0b221984402849f13b51dfe30f886a893f127c15f877f09161cfe2cb848f080a1cfa3bfc49f057e198427685910b1219ac42b861d1089127e24f877f091522662e58a088eff0afc4568957093e0afc456861d0cc2165c347886b0efe11fc4ea8381124a22646ed4925893e0afc456861d0cc2165c435877f08fe27542e490f30c26156c3e687a521de273a48dd0770739237615d83a2915b198430e8597207d127e15f86610b22127c402c805207d213e39987ad066a246c2f14805878a201224fc2bf0b22127c427861b0cc221ac448c61b1159213e4ab82bf093e11fc2c8861b086613b428c810f0b1219844ec85cb108a43dc32789850c263dbc18b87c904864472422c8450d31127e15f889112ae275424f859109da16240cd8847125a187423f88dc893f0afc42588b7057e13b42c889d50b9222444ab847f136624b41278085093e102c4274923a05a3ef216cc4ed05b1246e205810f0a31224630f82bf0b221984435479f8aca145216ac05500a2146215fc79f057e0b544de42bf85aa246c3cf82bf091e37bc23f866b112226ec2e586130f9a1e944db8dc91369246e16a879f137d217619083a48f3f1e7c16a82bf1bde11fc42e865d0cd6123c24588910c3a374c4aa89cd138a385c45a485d8f3e276c16ac2bf10ba0b5424547b7a07240543db489d881e20ea447c4e513ed1e7e15f879f0efe0b54447477f8c361dfa447c79f0c360afc86e848d115a00a401390fc8f3f43dc15f8def08fe227430e82d510ba223c32e866b1ba6123c20284070cb60c54448891b0f3e172430987c90e661eb4467832f0bbe0dc4303901e919f093c12688ce91231014448491b88fe25344a88953127e253c2728dc90b92199c706488f857e37bc4478671091e10142af8544911f246c15f889d05aa217487b847f130a223c4ec491789be245a48dc89d057e0b544ab885d874e0f14871885d091d245e2cd8e2485ab187416a489d857e122a448c5610a8921fe1b9832e90bb00a415d477f9f02123a2bec02505750afe2be86830d12187415f8857100a0f144df42bf8afa187430d861f0d121a0c23f8857100a0f1415f885d10fe22d44f38a0b0efe24f243fc959113921762be861f0c3a0afc3448805078a1a0c42b887f116d0afe34482bf10b921fe2be8689100a0f14341861d10ae43dc30d861f08fe21fc08b892d13aa1dfc491487f8c3a186c30f891d12b625bc042840f0b9240aa402c61d0c3e1a2c40290e290af19ac78c8489208a10142c483970cb520ee08b91031f7915f62be88570b2643ec4d888570b26226c448896710fe15f423f89b9137a249441d88dc91c719ac88b48dd9d42226244dc19b07a2162432886989133172412786131f1225ea448c87f10ae164c87d857d08fe245c4b0895f0b96184c3e487ad112226c44ae489192be3fcc46e487f90ae164c87d857d136221fa447c3170b96199c30987c90f7e13944e3487f90ae164c4be89670afa238c45a859312fa259c23f887f111e172430987c90f5a224412784db12f5223e4be88b090ff11fc44c888f1136172430987c90f5a3fcc43f48e390ae259c87b857d08fe238c08b891b13a624ac4eb8983049e171c3338317066a1cd439787b50d523e5c2728607138a1f2c4ed491b822e164c87b891b0cd63c6476f838f0b12138c4b689d112fe172c33383171f96184a4b6c5c90c261f243c585070aa238424a0c3170cce1aa248dc11713aa172430987c90e6624b4853898491c743dc82189750c2225c44a0891b12da096c471827d049218241348d14a087259c23f8951122a254c2e486130f921eb47f988d8a0670c5c197502da01e0cda4d8c593085218344d885ef0bee0eac0ca8f938cae37da798c37b1f2526c621484db0c1a13242f7869d0cae3f34033865f0852183426485ef0bee1954327804d1e6125f61d58195221d25ee2e48fbd0bbe102c30384c90c76020c18086131ee20b424a5c095043607724a4c675028e1522493c37b0cf5215e2be8967115a215c49389bd12ce43dc23f89b9124a25f4127831720861cd4197837311e5249e2be8967115a215c4a548ad9f02122242bc57d10ae259c4938949116a215c4b3847f1162224445685c9049e40b4601494990ae259c44b48578b2a0afc42b492792ce15f423f8949124e26c449589d313ae103c12780850b8e127e24f90330bc51dfe20780850efd249e2be8949022e259c87b8fa308fe446c491840f20861cd43c6850b0a12154432184e521a20cd41278926924717244bd8923062e093c8848334a0871724821511d8e660cd288dc47f0afa43dc4b3894913a2172c30987c90e66045c4ea897f201a35be3088371203d25264b3847f129225624b3c3a71add25664ac891b12da) (ReplayFast.packedGroup 6 0xa341528b94a23f37144ab510b81260bba86ec017004601840339097886e11d2824c01700460184033843708f1129e253868ea07b06542c650019276093c4b94fd9849e093446b4f998812274a7c1c5c90c253c7624089de9d871a3c1e2862b07d1234612688d09b9f0eac1e8818f073d14ee27384e913d10e3e7cc8dce825f04bc471853b10de0e3c4ea4e17862e449a1c7c3ab071d212e7c1832e825f04bc471887907560e3c4ed46d7849e442c7de45199c0a0fb20efc6131f3215ca097c12f1c3e1b5c0ef85190ca60eac4b890dd12c114661d5819512e1077e09785c90dae0c84326831511c6271c4c28dd31366077c89889ce83bf1b5c32c8599075606542c681270b3214640ef84af0ac51e8e30e84271d851b5e0978e1f1e3a44fc78e884b0ad604bc4718721030a3f6436b893d123e24d470b85c909d244f236bc1850756093c3d1898d078a0c5c36b839c8f470eac73f87a10f461ccc3e29001212e2652800c4e90b9244a41e288ad073a261c15790009fb30eac4ba89690b9239fc1e287a3073a1f141578619090222b44ad4f1d909615ac89b88e31096276c703812f0cc2238c2e48dd3138e26144d98ec7862e44c2703c8e312ad212e70388e3025e212c49b83ab1d8e093c39083c5227e0e744c783170daf087436b491b879e19cc48d4ec7825e238c425896a9c0f04bc47189cf109706541d5839f0cc213b442586951fb1375e2ab8f7292f718244ec46d7855e0e641f383e906e20c0478e832e8a5b136c206c61d099104be09788e30a760eac4f78a0b12de10344b883c5030a065450184e70a5a1e847f78379141226442e58667207914b673f9015209227f2206c53b11c62752097c8e312f604bc49688171bad04be4bd812f081a1b5c206812f12f6381c27388e30ce20eac4b889610a5a06140c7859f0ae21e843998ec7049e3fbc1b8832f062e20bc8994ec7905244ca36bce0709ce238c3fc86710a760eac4ed86990b3e382c0c285710dae1e8c32687c5073a0abc8914e0791c61fe44e787f910ce375e1d58e0712e125ee47183c5125a238c1e783c512ae276c4c2824f062e25ec805913b0f7125ee1e2896d93b2209e30488fa8daf17244e78dd3223e26ca296c3ab12d910466eb9124881b238c1d58859137e0e3e4b883c51c0d04be296913f075625c40ca8185078a238c0d4838f025e10344fb8a01126a263427385c9049e0c5c4ff8fef0cce0dc4763440d875625c40ca8185081a24f45038995049e39fc3d08733212d103627285530b9210342d08e7f1ef61e84205840f0f5a44a44c3891f0b36187426d824f097e11fc4bd440d89ca24dc4c78669062e1aa450287af1fe6242a1c7c9e913ea27ac4c585c909d239fc3d0912912c504be4b4896b1056209c4ba89431b1613942d08e7f0b9219a47bd838f0f421034208812f0f161efc36b8f94a27f0f141d5867306f2246a89ed1290f4114b6471913913b6255c2e489c7125a42f4272824f0a5a44dc4c283170cd2191489dc7391b8a0cba296c4e507560654296873f1366261420783170cd2405a89cc8e3137d44de1d5873f21ba43da296cdd30c9a06542964dd38c3a374a89acfff0a113e267c4872e8fb719a418b87daa26738144a580c2a2631204893512fa186300a896c56721153e0e8078fbc871f0e3c2b8467d8cd6422c33e860706e23e0a893c66909d2449a88fc481223d246e190891b103944ae2d78f18a2530c5c33487bea24f38346e4455d8cda1574708467f8aba19fa892c5c90c293f667ec88dca1bf437c15651238c2a17242e589d08f2f199c13486028a5b166c1d588dd073e00841e88796871f0e3c2965121a0aa123a88fcf5d223b3e64309511b80ce030a887c02909f93dee7bd9014a213061473f51018902126a87fce150f5d43f620184488bcb430c2f247b7881e1eda29dc8250a7543ee2f7805504b143ce33284e5202d43760c785ae8c1f183c3e550a789ea43c2816c47f081612fa7c9ce430ec93e2670a85709ef71e843c590ae929f15a44a7487f862e091c43f4dc1a04e17ba492c34f0739208e0ba88228a77249429d497f86e20ed47f649258b2a0eac4af453b8a7625ac29d897512fe255a36bc31f0dae046a422c61b1ef514ee1d5853b10ce43cc4e7453b908a14ec4928f9312ff0f14422897f0756186c4af860d21f6102c6e08f89205a0e748718185031e018c033885110b2196432985af0a9612042a889c09f270f141d5887921b924964bf83ab137e26cc4ed8847130a139c306892509020c5c0c28dcf0f461dec7c9840b21fe27027c9c61b214e199c4ec49258c1a186c7c98925064e0ca481350fb878a0eac30d895f0c1a24942f785f70ba640b400b8258a1e70f1486ec95f12e240b61d5902ca14f24942f781850b8a38346e7496d828e25b284bc31707560cbc4ed8371078a3fb2834c61b0bed41262cf90438ce22582816c18f2059381e10e818f1c0d40b60de8e068a770eac32f873f12da127c0c7853aa02b139c2b84dff828e425a29dc673064243dc6ff85af0a76196a7c9cf931bee17c23fcc5a70ff1404e2e982589f6f262c1b989049f27195c2e988dc9f130eac7054dc5a20226126e0d069057533fe6e08cff0b7237127c0c9d3073938964e9839e9c2f24dc73f893493a70c9c194802a939b02047db49c58436078406d817a937b)) (q (ReplayFast.packedGroup 6 0x76a654c1b117d52f9e0d881ab17cd313e17f82729897194489e4c498bfa098a622c03507e6125c8408c43818e01aa151c2a3188a310c6ca82811ad531166228299050e3542622cd27051a341a151cc4505460a741488d04988b310c14182951ab5310e6998d15051234fa5fdd1750d31146e2cb851a97db2fb40d781ab17f52fb65f681b1195130e661c8bd097f32fe45e24c3f97ae310c0d68c4e987b30f40d68c489873312c0d68c3e97f330e40d68c4497d72fe40d58beaa38f243c472824f11ad4716123824912dd470e1458c1aa36f00cc8db51c1854a01ca1abc27d04f20d5c71451bf805e021a8dec0f7026946ee0f386a2a3733f6c15c51b7852e01aa8dac2930bfa01ba8d9c107029d46c6102819ea35f1cac3f351ad80fe01f45f44c6f98e60cf463751ab8ec21b0a7adc6230bdd11061ff844884c73d6c220800d0026098a85dd0bb1c6217d20ecc61f03b146a6345863aa34f045c80651a5828e06028d1c0d120ea01aa8d0c0550d9609828cfc4cb09b115662ac86788cff19b433f519d8b2e13228ccc219078e0faa8c5c5c90f6a1f148c585dea2b701548ad51978ada32f286ac2f721a946560fc8f4aa32307e40cf50c5837e0682396c0591cb90c1606c830509b21e143965061806203d40d580cf0dd31ba40c544158926105278bc1f50a424562780c4d51df53ab626685231df539fe07380611dfd35ce26883f5087d342e07a81e5031533be24b8f1699d3040c41046d380621b4a641c1ed02691cf61f8850308251816302873d068d32062c890c498b735bc62d884706e241848cb4c7b8ace153262dc371203620a23f7c79f1cf11f5e806879f9ffe3e523cac3b51ff91e26067813300623a7a39ec5250d51015e02b86958cd6211a2d1c19507560e7a295c1871cfd10ee3bf812e82631664093879e823315947bf405780ae19ac414405780ae1a4429540578ce231ec3358673105e21d442f916d10b2019c0328063087635c4640805702621a546b68119067e358202bc52b18f619ac338885f00ae168c339882f22da2164033806500c635c46408119232a464208cc06700c201945cb816f02ea316c674811702321a8e0678eac8a5731ec335867110be015c339882f10ea216433185270a561a4c35185cb10f11a8e18b84e50fae1aa439e8787068e3e541b881171fde1fd2295c8750ce620bc21dc2691011015e3388c7b0cd6217c331885909ca45b443a8673105e015c3ca852b062e193c323843b0d52405c3c3840b1f2a211408b886f0fea103c1d78f0110a110ee03285f90b8e17fc6bf860d10dd015e18b84e50fde019c032806300c2015c3c48f95022e046408987f5043a20241348d73173e320c677843b02621f5c06782130b9e1a8a63dc66b233219c4033806500c6217c63d8d0b18fe35842918d878aca359a685cc7b1012361c830882e98f72024338885f002e008463d919f0c1a21d4437825f049a342c134919c9a17019c0328d0b0a461594688519f8ce2202463d885f233e1594033806500c2005c0108479085a21bc12f824d1a16148c6884dfd8b3237f28cfc8091b0e46761bc882e9b0f09a443a4c7b8ce620bc2b28d8700ce01940318061002e008423c842d10de097c1268c7b18dd361e0328063002e0084306887510de097c6c3519b885a21128ccc66b0ce6465e417919586e620228c9c67100ce018c27985a70a9d464603380651ac2149c6b4518f86321aa2836c61120d946363d887c71f2e462e8928243055e0baa8c4c5692115461e1bc9060a30b102c23a516d8aa621623b3c4cd0ecd1c5e1a087169e6b027479a503d8b2a40f23d1c5970f453dbe3108f6ea197082c8654039819600e260cc0dd1831301e0648c06a113188c8b64f8d8b223e327a0c1e91e81130e02d90888983130c34484c0a307079c8ac4cf78ece378c3ee8011000633da8c0c0471c4145fe18580c2a2fb0f141f4830b12e145ee08b8e78a2f31a648bbc3e71f860f928bac3cb018526c61d389b085bb024c16e5173827e0daa8b3c9d3005604840c984f722cd45c606d80a28dcf1b9c357516f828a06028b6c5d304aa17c26f9c61b0b3637ca8b5c1fd03ad45a62e98814881313d42045167828204328b2c2c105e1450612c822f2281458e15882cca2c30ac48a6881f903e18526c1c20503ad092e1258e76984b082c1cf48158c362052610cc211b0630941648d309843458416282cb1841458660782c71a4540ee8a484f32075457e1588386a2bb01542f74c238076308a87dc657046643ea7abc203034d2136158884c9e3b00947ab4d7793ee3c745004bb59aee2ed41458d9aa2b70fe4015515981e604d28abc30d05e545560678212a297452c48e5153880a121a7ccc6590cae3e621b3c36702c60dba8a8c2792281453e1b7837e96bf149c5af4cb385620b3a447c4890b1914ee29d888f13d506460c88588974b2e945c28cb31a0d45361238e76a297251c1588974a2930c8c8a54ba5a2922e928a5c3250055452614b82811729451e5d78d95051635aa8a2c67509ee0c9432d5143828605ea8a0c6751c4d44fe0a38364a27b19641b34ba59aa232cc5d246c580be1b1289dc69704120d927e0cfc1054e0a8c1488b92820303fc080865aa1af086c86b5123a24635441498ba49e6b166c79a51378b2a161a898c37b06cd449e082854aa247) (ReplayFast.packedGroup 6 0x309c8e18b5c9f833f04891914699b7336c8358b7e98bf2d9c5b4ccd905262de25b3c29f050e2dea5b2cb6716ca2da41458c5e98af04240cf4b6598ae0a345b24bad975a48448fe920f175a48448fe8b82a427236446788f6a4232eb414c829f050e2e4a907c28d170112ae255857920b540262e5900892e30e9c4b84c3f89b642725facbf5187d482e216880ca23b120488e856ea40b0bf43524c5785260a9462b4dd58c4a37528fec293054a0a7c6824ecba29a30e6765916297ef06bc5fb4bfd97fa30aa5f7cbef1871478e5e185db179d477e8458177203d476e279858ea363136c346868b0852183426485f71cc62ea2849c029004e0caa310c6210bdd3b7e30f8ede9faf0ebc4af4f0d8b2e10cc8498f6e99db009c27c8f552362161a21ac623086a3f5a360c2f10663037c050431b8636044419845018a020dc408786870cba1b041f689c706e21974676911e8d8314041b8865d0cc21b044f491e31f6d1b067868117065a14041a3810f0d0a1a1c32e91db0d8247f41b991df114947f634286870cba22348efc1e123be157c56a51db9e1a0cb42808371021e1a1432f868723c6476c0f091fd1552170c56951e3821e33b60a38ceca3bf197c8fe4f0d8cba25a41a385010abe2d142e18abc9c4f039403080c299db157c0be48fd8bb62382280c65d11fa20a467691df021e140247ec6610cba23f442c8ced240923f608b865d11fa1fd445b8ced84423c3247ec21b043a085442380c291b7157c5a247c3881e236a360c98d06e6241a280c55f0c8e19743268371223e389c03288fd19d90d1e3e18501068e1b048f151ff8c8e15045fd4fb78cba198475dcfb712c51b06087855111fa33b411086c1018533b636083710cba447c111814701c605fa47ec65d0c96087410d911f19da25221a3c501068e15440878ebb11fa05fc58f914f88de16f458c45018aa21974280885e91fb3aec3e1855111fa47fc360914ea3ff1f0c47e83e323fd478e3e191dfa3fe08748ed48fd91fa1f0c86b91da9caf16146ee48fda3c61f0c0b88ebb0aa2191c325854b08aa23f42de8a2a91fb154475d864b0c8e152c8f18455089e15243e186c10062483403686ad0e221b649078e570672482c1a78f5923be1a0c34284c90cc22a2453c8a83146a0a2c281849911f9482e3e186470c9a1a1c1b78fe304f238c47ac8eb1073a0094112821b033e482c8f08a7b14ee28d453982c90565482e5408a9d01e6320a72bc7c30cba0dfc13e83d92416395a907ca7d23c21a5c580520d81a60344584520b8d5a1ad436c872b23c22a2453c8a7d01a60a2c904c2f70611395e5808ae101a20a2c72b82f721c9478e3e181711d760d1c32e8a31151e2c3c01880f301a2478a8a7c0e9229d478e03686ad0db2478409b8b2b06720f641bf514f8c8e193432e8fc507c63ac48a751df81e604da138c227050a09c275dc7c323be088410e85511d76476a8efc7c302b60d1c58f91df08c22c4c2819204a3bf198432e87c302b605645108031068e2c64069806d0d5a1adc3b1878523be140c4df51df96322c4c8ef8b1523c613346b984d9162e481e2488488a40b197433089bea40727bc1268904a403093444651ff8cba271a8fec2e104b51f0e1a385bd0b822b043168aba8d571aac3e151fb819e01b28fcc5bf15a547de2df8b188f331d8c3cc4eb99d7235ca8fac09705e547ce75c8070a3db15446c091ed157547c63b18758a3df1a1432585411bd23e84220858ca3db16d42df8b46a3d712bc21b51e9896a3d4a8f3c44b08aa2cda8f2c65f0cba231a8f1cd7307de0fe421f84cd168147860f99158a3bf2c7c2278b12a3bb034c72551db8cba25a432e866113d2045c4604ebb8d8214040614ceda1ae4772360c6470c9607fc0fd85488a03191c325806300ce152a1a3c3470a06476a1a3c65d068e241c32f865d13fa18244ff4347868e15448ed8607021e19744728809022e2234280865d10121a0c36080c30bf3138431d43478aa20d1c30391db0c12043c32e86830bf218ec4b98875022e232c28086c18d0a1a1c75d45f98c0e476c304810f0cbe197433084e109b641244b981171196030c280c6470c96051410a91df0a910d1e2a891db0a02043c32f86470cba192c4b78117118e33b42a5812d028e197432f896f13220c5c1b98a0904fa09a43338ae5068e17e43604ced8cba197c4b785510c8e192c50491e10a92252413e899104d20dcc5718adf15da112c0ad85b50b6233b28f0c65d0cbe21bc2a091df043a27528efc6850d0e27148eecd27040a030a8edc65f0cba19848ed89ef0cba198430489f2a3b7197433089048e7b00fc39e51d98a46148459e41df8902077a8ebc31923ab0ac41c551d383fe07e44da51d1873612dc4b351cf81260bca728c661076239428e6c24d06e60c5c8114405880a160424751cb878a0f927c5c5c909023e2a8e4c2b71bd9466631185f09ab719c42d68698984b08146124d3389e6454a1a2c269063a0d1225ec65f07f612f43118fdc975b34cc5d68b909a67356c14582851a65356e68a82971ab53d461178f50a0eb46dc14b9074a2e346641e483eb0442030a89ec4eb0cea051c2a550818cc2164434750058d121a341774f73808645c2654c1551ee5329e274900497d732a45f581af194d365631085f6901b13ac4064c4f867a313a693c6870d0a)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c02a8a4b19ea3c268438e829a4b27e4318813d0cc20b0c6928f09247a2ad452387e1035206c46578a64a47b0b4c67a86850cbe198430f82c300aa10dc24884c5247a3a0c51c523d8cbe015412f80210cc20b4c67a8437092204f4161923f195e3a0c519803100da1adc3c284d9247a02dc51b848f0ad6418291fc6850d0e0b0c0d481dd0fc248f62dc8a4f23d708147324f098cc22aa45668a3b0fc206a40d88a591d4f014c0954d2593f2197c33082e1159a013c6928e8b87f247aa692c9f905c22b3402782d7158a2aa402c813d0cc22b442658e8b00da000c0188a59025606fc0d48a931a4a2b2c2dc869715ad3a2e26586ad0d6e1d8c3c285bf09b22b54248844d0d962b3c2328ea715b217f413c8ac293f318c418682c3081600d474589f905c22b4c03686b10f063c2491cceab15a13c26170806d0d5a1b9456982d7158a04f433085b915ae3c242458811013604ac4108a5915263b3c34b838515953c262b585851e122a4a919c5fd15853c260f2866100da41843568a590dca012c09581a90b7e062c56a80f702ae29da4fcc2c3061a18c47458035081604f434286870cc2187c26489f9149628ec1698cf500da1adc3c285b9149e3aac52484870ad6161451b81dd03ca41846578a329d57124c8cf49f9827a0b0c01a8eab13f22b4a755c0350cc201b43f086af035206c435d8caf1e5229aa745c03515522aec73d8a3913f33aac79446cb8cbe198400d86ca827b197c32e830f061a006407890db13f204f407d80fd24660dfc0b3816f02420ce47458ad514ee2a4c55481ed1cb2033c6f186b30b7e2b4c7848fe114762b3425a80a09d1704f4919816713f2197c3308e8b1d7e136c91c80d3019e2aea91cc6610cbe3a2c75f84db027a1974186923302ce0dfc19c80fb13f203c491c8f0724421ab436c813714ea16fc5444e8b93f20c3432e923306fe0ce409e812102ce03f407d8019061e48fc91e8a9f1d162a0a91fc0d3019e031c55d8a3909b6028291ec30d0cba48cc1bf8339027a03ec4fc80f10cbe48e478386ad0db2488409b862f151e48ee14f85db121d48e6186865d24660dfc19c813d02de03f407d89f9154a2a2c745ce8b1e0d48ce01286470c9a04f407d830d0cba48cc88f827906d548de6f192358d6601c2919c01f1cca04f407d80fd1536197c86d8ac913f20094917820b163a27e400f8025027a03ec32f90db159203f454d922f1f8a2ac40678a7f03da03c40138f070d5a1b648508135162a1474224523183da378c72d81350b42062a917ca7f0c8e19341b48b1104f62b7c14282270f5148b60678e9e827b0094916864d0c9604f408682030c8e0c3432e89f900d207e40bc837f04f20dba916c01f1cc91bf632e82c30156034c06780c714d62aec525817502ba0b5c58c8a8915f2447c19c8e670db22b4c14d86fca4570ce405a80ab03e6391c593834f15d548a632e837f223e2c6a913cac914c24896910834693f318bc4fc521da43a488453b8523159d488632e86612442154c4b152218cbe19743308553240548761a38a6b0b7e295a90bc5230a3e2a324fcc30d061e485c00f80250c8e193413c89f9224604fc1b7836b151e3bfc0b58177169e29c45a692158a420d1a4fcc02504f20c3c32f90db004e007c323864b13f2485456185fd159e112406181450b5a311a90ac9f9004a09e4186830f242e191c32692152432487409f817706d54876186802504f227e418792170c62485490c801f0c8e1934912836f06d63bfc0b5921f0bfa29e45758a5b243a0d1a90fca851676299c8ec8346a43319741bf911f162a17f456f5215804a09e4013801f0c8e193432e864b0892030c0a28c47041648541028dff02d6447c53f8adf16222a6c11382870f5127e60128279061a0c3c90b865f21b6009c00f86470c9a197432589f908a211240618145188e082c90a8dff02d6447c5648b130bb648624fcc02504f2485c186865f21b6191c326865d13f2487c0bb816115920dac88f521f8cbe436c4fc8acf061a485c31886470cba192c56a92250a9629dc29189fe93f3009413c830d061e485c90f865f0c8e193432e846702ee05842af816d06d6485488f8b13163a29fc58a85db0a4e27e290fc02504f20c3418792170c6219749129221243e2b92912c65d027e057c0ac911f1562488e58c85bf16354886323865d0c96152c4ff921d14f2487e1438910a43b007c293852316962bac0618eff040a089c1438b270f522a9290cc65f0cba282290bd2170c6228aa90bd217061a486c09f801f004a191c32682791f8a0dba90bca1701ae0c3490d8339061e03c490c80fb01fa04845098a1503da399c3718785242e4874517521b8cba0dfc90d521d81f6007c323864d0cba16fc0618a2d041605bc1b4921ba23e288290cc30f242a285c2dc8a2ea42f133c01380190cbe19842dc84d90922028421b8a3909322ad290ac01f0c9a192c0618209040a043238cc71909b1484624a81b11571483e0a1836ea3fb3f8c71882f0a38705841b5514789523e8a891c65d06fe447c58f4cf58052007467a506b81a63c1c7258acc984f1b242618baf802210fa5c2cb851a7e35ac1428bae970b309c14982871709309e683829f17290a9e6138d15054e2e02613c29b053a2e8260acded04060e725adcc27182a2d6c1468b58982b0a4c1528c14984f) (ReplayFast.packedGroup 6 0x450c0318e648dfb01fc902409984520ce472c86db0dc21c0471e82b30df9022e10a865d061a056c0ba816706fe0ce408f82d703120c3c161809914da297452992210452022c0d481bb14aa396460586e1070a38f437eca63069e3c8452d408b81163ba40f181fd14aa04e453186eb8db61c041594099842a1974186815b02ea0dfc19c811f05ae06240198059061e0b0c9128afb151601fc11480f32456399c36d87010d3e02640458ee903fa2a941598b2681330fbc32f86610132027421b8b3307e20fcc59d8fa3168508563e1830f061a085475e865d223e191c326836906d607f475842158cc204f408f87c311c20b5c0c4864d061e0c341618af30452298437e81a9037608546f68a9b244a03d458d815d0e262c4415986eb1e091c4e323864d07aa3ac41b546fd8f860c3c75e8661027a047c3e188e105ae2bcc0c4830f061a1bf41118ee903fa2a6c26d922f0036028237eca6114fe03cc034817f045201fc121805905862c6437e82231dd2078c0ff81fd15362c7458884cf05fa1c4c15948e1839249023e1c7c3031227e414f88e093f31f0c55880cf0312047c16b8af3045200cc18782c300d61abc35b86ff0f0a094c4fc8a39035229240df8a4515352926034817900c6349c10080c293f312444fc8b131d1612d458b919f163128e67a98b1313f3176c470c62f163d1f0e08f8069027a1974330830d223e238492087c302f12386186865d223e0ce40c4829b023e0b5c0198069058606a447089f902f206fc51c8a9114ea48dc72c4a39853600cc51c8a73148b079473a4a3983ce39d251bca9714f62ab40678e9293f30a6c019815700e21ab43578e551c861bfc4fc8a5d1c7e003c77649f986720a6c01982291c7638fc52d8a5706be3cbc53148e1861a197488f806903021f0e03186e9828639921bac65d2442271a08fc18900660c3c18689f901a601b435686d906ea047c3748a430f86293447085bf1471238632e911f0672135c91085b10a02293c51981ff02a2088c51a81b911c11f0e14d80d3006601b43578e4318b61f0c51c816902ba28cc51a80f31dd91f0e2dc8f2f149e3bfc52246e98cba0dfc3e1833914661ba40ba8163147204cc51a46e98f8628cc9128a4c823f0c341ba89f901a60624019806d0d5a1b6430f868704860bc409e865d061e06a408f837f06721f0c51986e9147204cc51a81630b7e2932374c65d06fe0ce40ad86e9146a238672c8a368f8719741bf833902de05540b38a4d146a33d451c411f83520dd44fc80d3031200cc03686b70f0a1abc37f8e4309ae187c09e86850cc20b0c521829b14a2102c75584c91492047c519886d0255047e32f8e3f065a003c47087c3023d29460d4865d0cc2291c7538a33065a23921bac9f901a60624019806d0d661d0435786bb0cba0c341618e830fc23ca4248849503522d04528911f05360ce46928a69065a0dd2692c13d0cc204ac00e805309122cba5a0c30d061e0b0c3f081a913f2034c0c4803300da1abc35d8f291d061ab436c861f0d0e090c178813d0cba19841bf8339168229a4095816f02aa059c0298ab516662a0c67ad22103ce04e2534c2c313f2034c741849509220624019806d0d5e1aec7948a6512ba29a25a0c1a9092206c40d78b412422257455a4b4182ea1ba49128aa48dd33f1c0fc86e894a32c4c4ae8b1693f3062409e8661058627e467a812b003a014c52880c71d0612445a04a518cbe19745258a470c7248ec5284cf583521f8471a49f993f218c453549f9861e0c34161863113f12aee291834695473f141b449f994961f840d481b1035e2aec7748aa28dd3191c326865d06fe056c758836e8313349406981890dd20b4c67a89f91e1248f49218a471c961adc3c284d9099e1334527909b1f85490e78481890dd2197c02a825f045e28f4692802101a627e4187862f14a23af47328fc5052628d40f18fd3148948f632f8661092248f491fc055086d48f62488a47092612245244f099a4a062437482d319ea27e409e8661061e0c341618f09247a12643f081a9195e29940d78ee9153d48f60698e829e13034c32f866100aa3c22692c1890dd20b4c67a865f0cc20b0c6928055086e124426d8a4b210f031c7414d25831238d416180c71d0606246928e358c62292a692c49103121ba41698cf5168312245a084970c622cc25a0c63116811ba669281891476031c18682c30fc206a4741849113f2197c330830f092a12645688acd07f210dc0298a59035e3ba454941898dd248f484382e105ae2b1403f89f9061e38d40d481bb03922a4c52c803101ea019c02c8fc300da3d6475e8fc515ae1ab40f18a771596133c36c86e50ede06241db8e669c6b1ba4033923d210e0b8416b8ac500fe27e402c813d0cc2490452c8031247e006c7e182791eb22b5c561806d03c6133c17d8e34a47f0c3c05086e900ce48f484382e113f204f491f84cf1f862b5a374d23d09ae421c17089f900d204f41878acf0c5e1ba423b5241809604aa374c4cd05c2197c330804f1d162b4491f84371ea6008c0d481bb03923f0c5498a5915ae03d4018856d03e21ba291fc6610922027426c812b0f0629643588fa89d17013c32f86611d1548f61708d24a10f0b840698d258c622b4a4fcc30d13f2033c0638aa91cf628e24fcc9f90c62197c330830d058634945698b311cf6)) (q (ReplayFast.packedGroup 6 0xcb490d821502de0da43188a2b01f2019418782b4865b08540b680f905a60c3410a817704a21974196911f04fe09ec53f8ac914c22bcc112805b01e604cc01e807f0db6116c233869f162a0fc4589432d81f20b4c10a817704a218c403286470c9a0c3c1b4811f82ee083c22d846708e2047c77f8eb50a520e0c1964529963216e458e441b9dfe0cb21c1c5b914d62a2459c85270a010cb614e865f14de2cd419688fc823f2b4c2dc811e85a7011c1694251842a03e4045830d0586058490d816302ae0d7c5108a11144607a41288a191cf60b4c507802d2149094619688d9053a18bc51842158c62085412880f900ca0c341c181530836197403b82d3244e447c0a3852888370c3437492288707083c10a825101f204f4323864d0cba1984187830d02fa01140958383013a106c1b4911f23ee48a220dc64b04f209f4365841a8a530dd48fc441b80ca18bc77f8473129209021c1c6870c3e47f2128c20f04a2060210ac0f9041e022c09e865f0d0e1974186861f06fe0d541a78215142605ec5118f51143247f433082c305ae490450e81bf04521bac50a42158c6205ac10a8a6d0b7e29aa10ac16b0cba0c3407c837f069e0d54032820f05860db45458215164e04cc16b82e10db62bec56a870104520acc5528631168a16e48f58b4a86db05ac186865d06fe0d541a3851d0c6201dc169824124390b4e32f822f04bd090613c81898052112207cc08b0c8e193432e830d058603e450d818915d609041bf816b02be0dbc52d8a79068e3d242908a3d21962bb2120c30d0116286c0c48aeb0c8e193432e8adf223e0dac0a9822714b50626323864d0cba05dc56f91c3223d03e6045830d01f2018c0c48240856b16e477f8a2e84a3018c186808b04831ba490d418981f2018c32e830d02a6057c0c48a610dd2447a0c4c0f9061a0c3c0a9816102be018c045865d0312447c0a180c2844f197433090bd068d062658d820f0d0a1a1c18082c3244a2b2473d82d303c2290c57980c90362301c01b82b523ca1af43828e3b0456182486f900a81f30c3416180f9044e0624120817706da3d240b6825086db191c326865d06d6447c53f42518c8e193432e817706d6447c53042418c8e193432e817706d6447c5214189844e03e418682c3048218c4128818884e3079c129c52302710946323864d0cba05ac1b5911f23ed0906323864d245208540b5836a844f03e404586470c9a0c34161921b1426283c1b58f49142205bc51686310b7e28aa0c4c5bf031108565268a8b1e9229b20c4ca4b14d63d2454440f9841e022c323864d0cba0c3431780f903120dac88f921b08b6115c91141898c9a192417082d70482191c32e830d06fe0dbc30f830f01160b840c4806705ae04f43188e65040608545098a1d14622854143836c842b019c342804302d611440158d2707fe12fc79d418980ce286453b845b02d62b5452c83470a42047e77f8ad681f318bc326864905c20b5c120820f011604f4323865d061a0b0c31880f906fe0dbc08f8189050e28640bb90cb23da2b520c4c631041e06245098a1d1456289c0f382fb01ae133462441898c621a143258061008605ac0bb90cb005611cc90f841b07f248742fe88ff1686161c57d87030902242208fca3115fa2a3c5a48b3f02d601fc17d81e701ae133404c8a7081f3191c326865d06d6447c891921915920a1c475409981e61a92045c62f0116033c10a830d0cba0dfc04c8351069e0ce408f82d7031200cc09e82c31e0e1ab435786d91caa1bfc07c8e4704e202d414282271c76094c53d8afd0bfa04e42ed8af70a3a3b6457a40f98cc229e40998e5914b62a540df924081170854186865d06fe02641a7808b0672047c16b818900662ab455582851de10266045830d0cba08541bf8339031200cc389816302de02645598a5714ea07cc0798e671bc61acc3178ac1053e01c204cc62f0e2a085432e830d0e26058c04c8a8105fa07a40678189045201fc326864706fe0dbc032811f00660b0c5478f07053e1ab4357872d0e221bfc15982531cca29cc2ed820515062a3474584d3150d026606781890e2a08a43268647061a197410a837f0e26058c1b7806502de0ce41b880330586079c3e18a6301320bf452a862f14e23c1c14f86ad0d5e1c4436c86ff1cfa399c09c825104a639941c180f91cf21764102872f14de14a435447c3819e0624186865d042a0dfc19c80331d3e04ca38ac30d0cba08541bf871302c605bc0458339023e0b5c0c4803314f62974556922d02651c4e045830d0cba08541bf8339023e0b5c0c4803300d204f433087130f8605ec92081bf0e2a2bec5568a37053e16fc57e863915f11c5608f80690cba0c3410a808b03120b5c1bf87130f8605ec330813d248206fc19c82c3045227e4067871493f32acc53a86eb15211c5608f80690cba0c3410a808b03120b5c1bf87130f8605ec330813d248206fc19c80330e2a2a0454e8b271d260a7c2df8b2b0c722c9238ac1890452047c034865d061a0854045817b0cc204f492081bf06fe0ce4161871515162a94375c6eb1cb11c560c48229023e01a4045817b0cc204f492081bf00660b0c4fc871514e527e60f48189061a197410a837f067200cc9108e9f02711f0e19c815506aa295c52e8a6314b6033c17e8e468e27022c186865d042a0dfc034810f02f6) (ReplayFast.packedGroup 6 0x2f5c3818bd10dfe2f542318bcf148a2f3403083390bb207cc29182530dc61db47808f4d17b1293609d843917b605c45e5829d149738c45e14703827617ce2f98278827704ec5e2433d867a0a44476443988ba2f44381862f179210e42ec4a498c5e2f22522c06101c63eaa09dc0e300c23eac5e680c31d7a0bfc0f181ff03f22ef45ec83431f6604ec3708753078128f65e486fd8c5e2f6a09dc13b0df928e60f9805b068628e47308e730e0a003c13a4a398012002c7734a3783ce07a450ecbbd06be2f32280c5270e0108ee0728b5101d22f040768bd5018a14045e2823b142b0b4c13c423b818a03945a880ed17aa03a45e08501178a28545e8823b04f128560748bc101ca2d440f3805901da2f540628cf70a4e3c1c5ec86b10ed6106a11dc0c501ca2d440768bd501d22f042808bc5047208ec0148a3308920cb43f4c5bf17ad0b4e51984cb099a133c5e98bd117b20b4c220450180fe079c17d82850fd23f4c267850093f31b6413f833906be04e45de494980f203ba47ec0c517aa039c22a8b5123822f6a1dec33907020f3c1de8bcc87732f6447e851f17ae05745e081eb02c62f2c72a86e90672016406283b9179a0d7c5e2828f12921dbc005826c929302fc05e88eb12910ee60f5874d0dd204fc19c8059018a02fc1dc88d3179203b44a4c5b917a90ee603e80b300022efc1dc86a312130e0447fc1a9033d23f65ec87630dd2031421f88fd001a001c5e5806d06aa0d443588bc519822f3247ec6e90ec623f45e0837100d2060c21f83f1179e16e422f8bd491fb3ee40ae85b117ad23560768bd501d22f0406280bf179e392c356875716e615ac2dc85af17b1234e0f482f90edd1dae03f82fd1cc11ba60a180630dd2235406146e9828e1ba44698bd48dd31dac5a881470286018c519845317a213542688bd917a61ba42d78bc50ce616041ae865b0186137c822476b82c21daa374c069016e02e426b8143067223845e688fd17821ba40b18bcb07821d3c35887051cbd23f60318fb9018523ae17b8eb31791238626a87008ed70564470876b17a923860a388d291ab051c46a80790dd123567dc88d3899a132c5e887c388822f4a374c1471466060c1ac834d0ed62f5426686e88ed71dac07680e717922d440c1835506f20dec5e2828b11f51dae0a18ef28e2b115c5e8471385ce3e9a388c065146646dc0358bc3005a08bc01a802b05ce2f3a380c69717b117ce1178bc30be603e607c8eb08be708ec11b8bc7048603945e482e9058a11742288bdb0be6478c14c88d48c9313543248bd8887310e45e2817308d22f5c5e7870105ee0a241a0846f17aa3ab43b4876b1bc638f409b800f04d91c1e3b68efa88730c04071806108723f8c13c827d1c6205cc5e3832317860ba45eb817102b20b145e58bbd052a148c46985471dfe3daa381c5d90a461bf2380c17117951bfe07180610b623dd45ec46fd82e62f5a375ce3317851ba687e8bd08db739645df46cb86721a9e5e38f9f177d09ce13986a71caa000479246c789462572324c4cd1cfe2f522ecc159177914fe2c28dee8a7301cc5a845359d5e2ef2297c27f178d14a67f18bc687070e0c0f581e90a032f6420dc69717990e0e0ad8bc086eb3db41c4436d8762024c0f040f981f20f4c13e436997d630ea196c5350a5e196a169c5390a7e38a215ac3a918290ace4df88b7022e255a0c8c595032108a6274911c844f3eec6324215842a319c24b8bd4842b12642498bd2827b04f468b82f91a3504f617a82fd1a51047e06987071d5503e66ad8240811700a411d8815086d00f6045803d01f2285c08f816702ea056c5088a2d14260d1c2918521144e28bc0338214823f191c326830d011603e490d811f06d6018c01e8a1703f6399208fc11f007a022c07c8a17027a0c3c30f86870cc247f44708ebd02fd047e07c808b061a00f450b921b0c8e19340ae836b06d2019411440f9807a197418680f906fe447c558811f02e648a208fc30d0cba03e488f837f007a2ac40ac8a7f023e298403083470a422c7410ac1ff1cc903e608f8061007a191c326821502e205dc0af8a57157a29d41b683470a420dbc07c8abe842b085401e8ab100c2056401e8ab10c8e19341148368842b047c01e830d042a0acc0ac8a57044e2af2159c215023e191c326817d06d20184114425195aa29dc5678abb14b108a60fe8e64842b085408f8061007a191c326830f02e6058452b8ab714ea0dac1b482d3155211b423384710a022b04293841a842b047c03086470c9a116c7328143154605f208fc061007a191c326865d0c960c340b5816502a605b45588abd223e0dac1b482d315520dd42a480f98416399201ec08b0cba0c3407c833906fe447c90d803d02da48a431891f6807b18c4186865d01f20ce488f837f14c20b0c01e8a430116486c58c8c070d861e14064865d223e0dfc2df922908b6119c58a8b13099a3c4201ec30d0cba03e419c911f06fe2984045921b00c20c3c16b82e115e62b2403f8229244a00f4914816108da116c2338a7f023e2c6458a8b1300b6079c0798b1101ae13341f882fd0d8d03e6107808b061a0b0c07c80650c620944196921b1456284c06b81e7042a05e4508834f1e9203cc0998a23141e1b6c16b82e10e02287450c82290dfa0acc2678a151cca081451742158c8e1934128830d0116))) (q (q (ReplayFast.packedGroup 6 0x2f4407688fd17911bfe00f80b30be7031406145d98582417415d44c3827e009413d43c1878210e60128278882b417483b83a48783007c01280b3178a0bdc17d8bc9178e399415d43bd816623aa14ecbc103ce0ce40628bc9016601a4077829d17960d3c5e686ff07821d3c3588e3114a10a760f3833901660a847348753077a0a7419f8e66853b079c07880031f6623fc73a413983e6016c36d841504ea1ab435886d9027214741208bd1099a10e213ac6db00d9098e14590be8277130c21f40b384c62f5436d813b17a20a745e280b3099e2f64104820b040a2ef45e68bbf068609d45a88a871cb20a4c6f18bdb0d661c52294ce4b179d09d609d8bd10f52098c5ea80b3099e2f640ff826b8b7e2f02059c26317aa1c2c5e085f304c62f5436d826b0bb22d443858bc101662ef4104852881670a745e2805d04c62f5436d80b303c60bfc7308705068609d400786a48167098c5ea86db02762f4414e8bc500fa02cc5df8201040608145de8bcd17b228e429087a988b62f5a2ecc26317aa1b6c14e8bc50bb201f40008009177e08041018bbd179a3a7c79645d98e162f041318bd50db60a745e285d917b60a4c54385288bb30a745e285d902762f442278bcf04c62f5436d829d178a01740f18e610d62392a38ace4b089e2f3a385c26317aa1b6c14e8bc503c607ec0fc81fd0e162ef236dc0d301ae28f2135c13b17a2098c5ea826b16a2094c5e0845b0fd109ae38a829d178a0bfc1358267179a0cfc36d471582762f4414e8bc50e2a2f5c3d48bcf089e2f6c1498a97000229a23d4c29d178a01740f180351c9629a435682690db21dbc03e8009177e399c1008bbc8e2b04ec5e8829d178a078c22c844d17b62f3c14980350e5a020403e8bd3177e11041018d5a8277098c5ea813b177a08240fd8bd904e316e45e0413b84c62f54266829d178a078c09d8bc101ae09c42938bd904160814385cbcd177e3ecc17f834314b909c61318bd502762f0413885f3979a082c294c5b917b109c61318bd502762f0426680d719ee2d441388bd7053a2f1417f8a390bfa14a209dc26317aa133414e8bc5027607e40ff81fd16a22efc5ec8bcd01a6149c3f2427184c62f54266829d178a148c1388bc1027607e40fe8b51177e2f3406987e484e3098c2df8bd484c70a745e2826316a2094c5e087a917b61c2c1488bcb02ee057c5eb84570be62ef45e887691bc609c2385c26316a2094c5e08a9d17ae2a54371870b177a1c54138c29d178a09c44778a628e17098c5a8815f0e161ea45ed826316a20a745e28bcb15462ef41038bcd0fba313a551ca9d04c62d44129812d02f92a76131846d16a11c2e3858a958eda17ce3d48bdb04c62d4414e8bc508da115c2318bd717a22f3c2fe90510a3e148c2f98bd88fbb17f438a47a984c611bc5a845f384122ef2131c26317b617cc5e681fd040e080c1058bc1177a3ecc5ec80cf08c211545e78bd1006a3a7c85045f38be62ef40fd8bc104122f641318bdb0b6a11ac5eb45f3853a2f141318bdb0f520a2c2f947a9853a2f141318bdb03c63f4c06885f38c722f22131c29d178a0a4c13180cf178207ec0fc81fd177a2efc5e683430be61ea46f180052469098e3ee829d178a0a4c0f18a9517a217f413182ff179a0cfc4774a97853a2f141498a8717b201cc35686b10db233045e6820704062ef45df85211f66320a54ac29d178a0a4c3ee844b179e00d453482f7149929a614e8bc500ba078c72e807d177e08041018a6895233f6c16047dd853a2f1414980af150e2f6426a8bd10fba3ada543c29d178a078c104820b177a3f4c5e64a698a6a2f32531c34317991f7636c80af053a2f140f187dd179a298c5ec82091fa62ef23eec1fd040e080c1058bc1177a3ecc5ec87dd09a614743e14a63815e02e414e8bc503c6167c2698bd307fe110429a82011fa1292606a80d1147b2f041298b5091df078c103820304162ef47d9909f17b117ce0fd81f90be51b6e10382030be71b6c5de429d94c60a7220ac03314950cfe6f186b300e50a7614e833f0be50a7614e841517790a7613c8bc103fa2f340fc8bbf053a08e411b8bc7074a0e1410c88ee882b2d4414e80cf04f208bc11b8bc3178e00cc03586ad0d6a1b643958a49179a10547408a3c9493078c1018a491f6604d22f9c5f304a605f45eb8bbd04fa0ce45e08bd104e21b843a98a690b6a2f62534c27d069e0ce47f18205177e2f3476a8bc6853b0a745318bbc853b0a745344a73840a1a6214ec253178238c413e8bc3067229cc5ed829d05322f2c5e4817717ae16fc3188bd494e7094c5e0847108d211742378bd7179e2f445ea82711bca3ab2534cb511c622f0c14f82971479298e0a1827c94bb01f4352441596a2105414f8a4a882b105419c827c882b2d4406781e31c622f0c0198e9300d62efc35686af040a1b643ad8bd90272399c28e85270a4200445e88bd7089a11042298bcf17a610545ea4a5b8db21b6a52ace33178641d4162852e94a346dc5e14a4f84fe01fc5e34a4d8c622f22524c51d005211242808bd091d30bd411d8bc88e07081c0a746ff85f22f240768eb08cff058c23d45d985ee292219fc46d067e2f52294c47117b510e63b58528867f094c2e18bc084a705c421c870317a229340b98bd7148a2f345e5825302b22ef4291833f11da19fc474425382e6) (ReplayFast.packedGroup 6 0x41e037801317a215045ec853717ae0b4c07585b51781004e5e48107178a0bdc20d8b51051601bc28e82650d5a1d8c72a82710bb209bc009844284e301bc28e82650d5a1d8c6b98bd305a61adc3c28bd5099a10fc1f7827284cb106c5a88bc907fa041e037814704f901be16980c508362d4400280b3029e041c5e4806f178a0d7c1aa836306ba2f345e582f905421c4435686b50e9a1cac1818a4b05860be419c82c5178e08dc15c8381077501be0838bc9069a2f4400280b3029e1ba419c82d3018a106c5a8805904ca0a2c17b806f0bb203bc10d815b00e609c43568e55077209b400586970ce639845e6881d03de0f02037c10717920bdc20d8b5105160d345e880050166053c37482d3018a01ba083c34d17a20014059814f05a6031420d8b51020e2f341af8351178a2f2c14780730d5a1a5c1dc4107869a2f4400280b3029e1ba419c8359178a041c115c5fd0df9041e16980c508362d4417f8e47178603a45e081e900b23cf40838bcf17b62e641158bc686b30b4c20d823b16a10d36169841b16a20d340ae844d06b203bc46a87c286b3114c1a6c0050166053c169841b14660d647dc834c86b30014059814f05a6106c5198377179203a41a6c18306b20d3487e437788362d4426b80050166053c19c82d3018a0c04077815b17960a8403986b30e820dda1fecbc50516292403942d385a614d45e842d385a602dc1fe42d38a522f142b68bd50bb20b4c17b841b16a20a2c524806e87fb169403183fc8bb317f412945a5977a15b45ea82d30a522f1417b841b16a20a2c18080b304a6181c2fe87f321aa1a843f58bd317b201747a58023175212222b6c2d30a522f1417b841b16a20a2c52480b3099a030c0318bbd0ada1fb429c456d83e62f340fa87008a7f15ec0d0453980b23a52169c2d3179114d603383fc823f00d408f452981663ac2115c76b0e0a08aa261c27f1c660bc2169c6fd08362d4426182d31789130e26180b30bfa446c5e844c388362d441fe8065178a0a4c40344398a72106e03c806107fb02cc06143c1833e2efa169c0b304763ac214ec29b149508ee13e8e31178600cc0748bc101da2f5402c80c5146e0a745e5829b00d61ac413c8fe305a62f1c3b5823b14390a7619c8355069e2ef409c8bcc84e7031490384d884e30a2c5248ea484d7106c5de81f30a69094e3168bda817701745ec84d517a2114c096817a80bb2f045a880bb00ba293205dc0b31d6602ea02ec06500ba2f1205dcbc116a22f2405980c300ba2f1414e8b51015e02e452a405da122106a002c027000a2f4405d8bbf00ba13542688bd917a604de2c2848e80bb1bfc02e8bbd04d62f641298137179a09ac380413780ba2ef421c8bc5078203c41a181370d4909ae02e8bbd03ea00145e88527078203c437f86c9026f02ec5df8027004a01fc0408bc717a60b040ce848e817704dc21c8bc500ba2ef40f6807d000a2f441e080f1003e02cc37f80c301da2f542668b5f0d4a02ec5ec4137800a2f4402e8bbd179204dc21c8bc506862f3434b8bd90a4e29240f683c100fa016c13586cf0eaa009c2d2856b0ada123c5e9426b80ba2ef421c8bc5026e0d0c5e6800511c22f4209bcbc908722f140028bd100ba2ef400f80b3026e2f3413584cd0c92030c7dc8b510fb22f02135cbc9026e2f34524805d177a07b403e800517a20f0407885011ce504de5248439178a04dc0028bd100ba2ef400f80b3099a030c5ea80e71f722d448488bc0826f01745de807d03da03c41e086a4820709ec5e240bb8686106a002c05d177a03c401384490a3a040c5ea845716a2001405b80af026a392409b400582062f5422b8b5100ba2ef400f80b3000a2f640fa85f3017500160818bd5000a01745de801f016609ac5e48f0301da2f347588343178909ae0818bd508ae2d4402e8bbd003e292405d81e703e62f045e68fb91dfd040e02e8bbd04e22f64081825383e6106a081c027089201741298b510db614745de83c101e204d405d89cd1bc62f4c35981031c9601cc5e28bcf052609ca129c027089209c45ec853117ae094c13542718db601745de81f5099e02ec5a8825304e102ee01384490a3a01745de83c101e204d405d86c8800b001421c8bc484e7113c5ed4137889614a2081c05d004a133c5ec827b064a14fc202810c800b0ff45a881371bc61acc3708e3d078209cc0028bc9015e040a1fec25308ae116c5e087e917a900161e0800505261c545ed4005800a01aa139c28b04c60016002826c826f009c224805d177a03c428e8136820f0a4c139410380ba2ef41e080f1003e02cc0618e27018a03a45a88bc103ce399c35280bb9bc600041fe405d8ea2007c05980c3018a17645e684c3178a01740818bbf00fa041c1e080f1004e009434b8bd903e21ea45e984d31f9e02ec36687251cb638f462e838105822f1c71d833907aa38141848bc88ea3130c5e2870b17b617645e6869717b218b42db8bd48e1702cc14682931792389c5a845d982062efc1e081ef020a1c2c3a883b5004a17645e38385077d1ea624784890b261622394c54108911c2e37f8103177e07bc2618bc500ba01f41e0801f01661acc05d80c30e162f6439484cd09962f445e987538a821102394c3c109862f1437f801f0166030c3948bd51d66039c5e48b5105160c223a7c6910cb51c2e26784d517aa)) (q (ReplayFast.packedGroup 6 0x24c07746f588fa3b6423d46eb830a1632374c4ed02610f5e1d783d68dc304a421785168db746cc77b85148dab171c3cb46cb881e1b2c82b46cd9952152a365cff50f1902ee1d680ba8a17045c28541b3822e06ca364c5df201e1922362c07b00b2031c65545a98b520642195c10506551aae17982e907520b02353c42910891a967e1863a8d43165c28946779e3a32ba324c319066917ce85c836a8bc3186c2f8438f89020e3c30945dd9ee605e22ecc3c522ee2582137c1471c5e09bc8a491408b4b0e9c8e544d9899a13622b6c03b082646ac044453986f63fa229ac55320ad14be12d825f0c3e3a3a1a6c7cb06fd0a46148834c8a53341c69a834318e51406315868e888b195c1928323204e4212221d1751ab6030a21cc4291b29106e0cf81a5040a161a20bcbdd19210ff62648593091e13021ebc3791fd90f061ea8698877b1d94357843f015e01b21ddc29f0bb601c483f8416877303d4369438380b242d21bbc1fd07a90d161a286ab0f2d0db630a8ff7070d0d8e1d6861f21010d8607e81a086bf03f40fc81a086bb03741adc04b01410d661348c12854f0abc1774291970a0a44153434d970a0a9c1478283172109c61268271066d0c0e181834d16fa0a14672434d852e0a045bd430399ba2de41458cd885a70b4c1818b69069a16e45c5434d9a260a4c5c7430396ce0a7c1438b9f0b722e6a169c2d319c635242dc8d4685a70b4c181828519e216e46bf430396fe16e45dd42d3976e35ea14ec61f061a18ea13ac40f0bb909ce1d881da84e3403c2f0426f80a2011c0bf426b849a408a132c62505d20bcc34683a920ce1312129c4c9098a0fe4247423ba11a0e72115c4a9091504e61d383e6820f08142d741038cbe41e205dc30d07c902d6032826481670c6412791d7056243840d7833480df10b428b86551089017636a811c802703f48624009875e0fa2003c20322d50016254886d1f090006002833900122f140098bbd00020b4c7198bc311d214ba002c009178a004c5de841b16a2001c00082d3018a0014059806f179203bc17a82f9178e2f3412982372382017452d86ac80df00241ac8bc480bb0e647e38f9d034e16541b6400b86fe19dc0bd4009800e2f04169800105fe2f3405e83bd17aa16e4380400780020b4c20d8b5101d22f2417b8bc504e2000416980e917920be45e682f5178e0bdc5e280b500262ef40038bd1020e1ab428089f8800f000417c8bcd05ea2f1c17b8bc5016a0b4c062841b16a20014519827f06b60d8487e851d0e2227e4356400180260b4c062841b16a20004003800b1f72133c50a8bd904d62f12003c0071792106c5a8828b00122f12005c0010836001c16980ef002602ec5de4009800e2f2420d827116a1001e000800717a202dc0098bbd05a6031420d8b5101da03a45ea84cf142a2f645e28697179a3f4c3858bdb08b205ea003c013177a0b4c20d84cd09aa2f547dc805d17b1000620d8b510002001c5e2800904fa0d3c14e8bca8013002c0008007178a00240098bbd05a6031420d8b5100b2397400180330d4a2f0c19c8e32801301fc03e8bc7177e0e647d84007800e0b4c06280091792439400381068017004c5de81f517b21a5c0004009800e00040098bbd05a6031420d8b5101d22f040f38ceb0e122f2c19c83d7001201fc03e86a68013004c5de82d301d22f040f380c5083614e45a840078002004c5de82d3018a106c5a8805905161c2c142828f17922f6c5e18bcb01da03a41eb8bd51782079c005876f1cc21ab47368e4b00122f3c00380030d4a09a43e9844f17a1002e0098bbd05a603a45e081e700fe01f4365806e80130b4c062841b00da2d42000c013177a0b4c062841b16a201645e681f300022f240048bc506863f4c1498e4717b608ac5e1400980022f240048bcd08362d447198bc300660b4c0098bbd01da2f540f980c500b209fc5e3876b0d6209d2000c00908362d4400082970516040c5e1822f1789000616980c508362d440098bbd179a07cc0008fd317890006004841b16a2000401986ea8003004c5de8bcd03e6106c5a8805905a6031472e8009179a004c5de807f0002002c5e38139178608c4081823b0d5a39541368e33178909b61a1826c8207106c5a8828b020508ee16980c5083601ac5a841398012004c5de8bcd08362d4414b8139178a0d0c3ff4139949e00265e6823b178a04e400480010672004c5de81f305a6031420d8b511fbe01b209cc33900262ef40f982d3018a106c5a880590ede398437a86dd027209ba138c297149509be0098bbd03e60b4c062841b16a2016400280b317aa3ee40768bc1179239647a08bbf12124552132c22f0e2504e620d8b5100262ef419c813884770ce40098bbd179a07cc16980c508362d4402c8fd31c8e0a4c1458bc317b62f24115c06f0ede1a943568f1280df0b4c0098bbd018a106c5a8807f00122f1c7338b991bc62f3c3598e4a8027004c169841b16a208ec169801301d22f04037822b17a203b45ea85370fd108ae132876305a6004c0768bd500de1474266822b08890996169841b16a2004c132823b84762f12132c6ad05a6004c0768bd500de1474062841b16a2041c1498285051e2f6c5e18bcb1c962f3c5cc8bc7089e0bec5e884cd07061b12083c2d3018a10e2009c06f00262f442a08bd90a6e2f5c08385b117a9) (q (ReplayFast.packedGroup 6 0x1a540338061002e02f43068fcd08f211ec428840b09ae0f643e680570f1a1dec24d83df230e20ba1efc8590d2a199c43c85cb0902185443382af2326217c8b684e5202e0c5418e8997106d015e03380610c1a11e42058fcd0cbe015c42c869500c6097442f86712326152c2718509021e05ec0bf83df043a167434743d990b21df43c7849b04ba217c8c98867090221e212ed16d1bf502f600b806700c221bc05e847b09b6412205ec8750b8e019c0308607101218b423a840b20fa1ebc3d580bd0f2e20ba05ed1870d29015e30e861b16a218cc824401780ae02f43148016817b019c030860d1925005e5aa887510be199443785c704ba19844048609002e02f212ec85f0d2a030400f85990b221fd40d085af10ce26d481a85a109d220dc707882e817b21bc34a806300c2379c81f881710521fec41b817b021e1b2202bcb550cc221d434a806700c211ec23a86070c1a102c213886f101241f43dc8739017a015c12e8de7207e205c414914d106d097603180610a2205ea02bc6610d2a03040318061002e14442c8817f0b5e0f6402b8698802f1a540328061002e00846f3868f07c209741ef8ba4817b202443780bd002e008430f8635102e028c12e82bb049230842de89b696f316447be4b7798be338c5bf828519e12dce66d81b116b52d562ab8b5496d30ec404e862505e52d9e2b4855f10bd2d86055806c96bf39243e14b5180ce018423d860d21b9211e02b911685130a245c14695908e1a5488b4723852e2e72059c7af0f721d0c391873901652d2632d839b237117661d385d88bbb3e842ee4b419fc62072037c56500dd2cae1e98d5a964b12543e8438d9f6241dc1c682f295fb2bf40d781ad18992bf600081ab18012bee34383ec95f334042df8dc28a17075c09781a68277142c08b8a38801b309c006813a95ef01ec0408bf08b0316048a94af58476069a579c3a907392aee55d8c9509a6326255dc4d509a2327a556ca1d0a2d2a8e1c2899e953b196c54bc4fb09f200aa20bcbdd082e2f8424c8c9a94c70eb41f64a5b8b964472526ccaf1d4e17d2524c37b0cde342225dc4bb1ea51b9e47786e70f490cfe19f8134847708ec1d249cb80fa3a624e4c5210f8526ee101839718ad26de6908c0d058e34ba4cdc6611dad265e1e28977874e0e724a2c2bf10ed23d6446860911950d061a08be2916722cc67e85b119fd22ce2da8cfe915f012421b48a79f861a62442c5231ae5215e6f287c28f4b00c4860477189aa19f2366c07f05ea398233ecefb006a47ca2ddc9750ee235ca2b0c6230c1a296c84490268abb131485b84be8ab313a40c3838e880f0eb41d888b682fb15440be41b3880e0eb41d8855d07521a340d989cf115e272c4cd8559136e045c2b089c911ea171c12686090d9115860d98407075a183c4e741b38ac20eb40d989bf0d1a482c2b083ad13aa15841d681b3137e1a344ec8dd7021e209c1d689d90b8e0b0c6ed855d220e1b222b0c1b3075a1a341d485590aba265c4dd88f306321f2c2b0860b0cfa26e20d9c55d07620ea41d682c3036616ec45988b7114e0c643e585610c162214458867d8b8e093433e45bb8d1a045c70d87870f22385437985bb0d9a376a2ddc1871c4616ec80a41b38aa206cc3368e10836713fc2ae83b1075a0b0c6ed88b70566061c3d28389076a215c33a8ffd202a1e843d387330de629240d98371041e298a42bc3ad0586376c2ae83b1116e061c27f82b30f4a0e241da86711ffa40543d08733223e2922366c5390ac22934453894512ee3ffc70d45598ab215842758857089e1b322aec55d152d094e346868b04a51e963a287490f161bc43d28e1b036616d480a4a638abe051c0be8a63004a03fc8a84a97875a255a54ac1fd1ab5251608788a7128a045c6eb8996950f23543554a5b94b617ba534c027003a04aa531c14702fa4694022812a94bb0fdc47f4a5b9ec2095c2fb4a55a11237024bbc977234e2512203c3ad07520ec42034a49856639e44ab44078d1a169c86786710d32101c5244a5198ae38240cf426b863209aa527c319204528de32b83251b811f666618ca5197631b43ec8b76880f19d4279868d0d0e169c8678699146e0f4c2c38407208a067c01291b10ba929361b88fea949713cc2d390cf0ce23cdc2a44a4984060f02366c66d0d9a38aa51ec2ff05fa352a51ccfff066928de27985a7219e19c434c90f10406315a519c6530c9a1964548441b8836163250ec123025200aa50ac0eb1f5527e60f2906084db0bfc13649cd890a33b24a5c3af129525f606891c085bb0ebc16e48078516201a4bac4d116c11b862b286e092ab133477d41d9861a0762484c02f188523fe2ad913c91fb147c78048ef8356342a475c5571ef11ffe30f87fe90ef164443b435d83920d721afc1b906bd23a603d91ac91c3080471c48d581c247a244dc0612301201e1808d2c8fff0eb48ab47f38b56226a3f6c59512f91fae12d825f046240123f4c0dd1ea51f9606e90b08fbb161408347d380a238823e1c1ed23791dbe10c83ea8ed70b1c8df47558406030a29fc20501fa070c29f47518b4e16448688fa310ed10ee2ca843a8ab319b42ac47418c3e3942380c70112a91c5632c865112c2160c3904711874e45f2385c2791c62174c2f8470986221c1630d860d0bf11c0683789748dff166440646fd80f2) (ReplayFast.packedGroup 6 0xd82447c4ed111d10e630684389a7b01448634cfd849a40ca48ac28b19f9233e467921304922452677c5ad018510f62e5843d0c012da61bc8b6897a7031c67743cd879a2f4a3b5c0c70ed5022e117808a98bf183462f49cd8b262732211c5d108452bde03e8af6872b0e545194d3b80be3b8269ac39923a10d16333834490bf0ebc42f43bb80660eea1c1c0d1070534be07b923099df00ec67748d381aa234a045c01b011512f606e84bc888b18342224d2d83f2202260ac489182934a61e880c29a4f0c748ea4d2585c23e6a684c1811a121c0a690d1270cb5345e31883e89a1703846284d09830603ec0c04ced89d633b2680c5571eed33f617b91a299ef21446124cf58336065c2c586591849065e0cd858c82970ca427b814b032e0432678cd830b5d33b62ab8cdf19d719c40618ef50b5a1522672c5cb1ff1328e1e582170c56002228cc3af088602fc10f851897f3138411083111291066627d85ab0332163a5fbcbef0bfa2f9e5fc8be717ee328a66fcd5b01850ff630d84db087210a43538ba91cc60ff22d4c5a90b4e0f0266ec55f152a45ba661c3d11ab533062c987f2906f20dc42245479f461b1c23c42078416081c2a34cbb8aca3e32617cf4f185d266618e89989967274c31d4caf8e3e32ca5cfc30d173d314662882ea995703741774c9f982a3dfa64cc625133517762cc83af1c3e049c10e81e10bba076a64aca1d1bad324e2408c918562021460f4c838632141a63ac3e507ce31ce10c877c8c43301c7c3442388461882637c3d31d3931b606f835a84b33c74717825909fa08d2633c3ad171531963398709079240d4061820906dd317e216906898bb157c23e43fd8ba20ff262dc5a71e7129563118a54950f422454385f6878f226c41b847682870de41e3814306c9314e7e6804d08821302628c57f05dd313632b8c4c989f186c3854c4da1f617c2624d07b0c0e310e14e8a15017530ee42c863a985f40947b9847c985b2a5c2c74c299d7e3a9a613c6070c3e205c31d4c219fc638c417545a989e616a260ac4ed0b22106c07e858c98271a3420d4c0d87a6301e27080c28dfb21e406188170df930060ba815d06d52fee341863a97e3164c84e858701222a5a5eac2eb17aa0bba5f5c03d1c9d2f0e5e18e7882730f0c09c4be3864a45ca5c5c3c917152f861da836c94730f1c061450789ca045c51c850697bb139c89a8e7897b70ec404e859b03b92f661e2896117223774102883512e12f5e177823517ab013412f4bd386420824102841506dd2f462d783c090070f141d38673100640d230cc5c90e8a1d1c3d6871f0f8a178c87084970c31200e8e888028dd711fc3754bcf8ff61a924ccc2b113312f363308dfc979740d41bc85ab0efa2da25e4c741025d2f1e8208574978b19c42d386989787061c7c44b8b8ce60de45c54bc18f5e1eec8924b99843e2e621edc3db114d2ef65de8bc1092a124c6144bc19b3e12646164bbf846a097a5decc2f1b52125c6d04bbb9bba1a625dbc2070a9d2e7e1e28b9b8012252c5ccc21701852e462d78960971f037c0524017802e3efa54ec01715392a5e00b8a968bb3005c2ec4aad802e2ab23e9c0170fa5229e00b88a6943b005c50e4561802e158252ac01714a928de00b8a3684df005c1374a15802e28523aac0170ea92e2e00b91788d4b005c3524445802e11125c2c0171ee9110e00b84428e27005c3894b83802e456a5bfc01723fd2df600b8f6096f7005c70e4b69802e45c25b3c01717f52d8e00b8f8096ab005c8bf4b51802e45d24e9c0171e9526de00b9194936b005c8b34879802e435a43ac0171f3121be00b903a90cf005c8a4485f802e44ca42cc0171d41146600b851890a3005c4e94847802e389241bc017204d20be00b8faa9053005c7e14823802e3f1240bc0171cc9202600b8f588ff7005c7a647f5802e3bfa3e6c0171d651df600b8e048187005c061402b802e00aa34ac0171b9518d63de879680af103c82b90c300ad0f5e1e483d68217042c2c546339baa00f45b48e53205114a672982ee8937120420790308843009488743e1875631821efc5a70a910f6601a80cf1f590d061a7827e85a3108435042758a520d046378c7481830fc420940bd830a208a033c61d133501961d38ec280c3337c69e85b91a75008e1408a1a804331445b1828b18a5005e62d8016803f02141684017908e005c2b2869500ce018401188590042102c032886f0cbe3f3430d884510a219542e286570c9e21e424480bd10be139413a801f018220dc81f857b0e41030634a887510b20194437860d0042102c422806700c23f344288879017a461c417885f09ca199430d85f70486171418e86a90e5e39dc414401f8d2a030400f858f226e25840cf427590be219c12ec5a1223902f62e29193211e219c2cf84e72239019600b8b670d2a2164404887509ca461c417882900c718247204021802e21d42a8806700c202f43c687b5004221447e6880910de015e304907c8043154405e878d0f6a216402b886f0c36008202bc5c704ea182440440218aa202f43c687c50ef61a5403280630cbe183401084d708be126c84283df0cae193c41783c906dd008634a8021053a205c43c82bb0b96015a05ec85904ba42bc42f919310cd015e34a86130c2a12041588867106e40fc1e283a7074215ec871401790ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x314e40482f296833c3c0bc46959d6a00aa2fac6230ba609542fa44358caa10d434a497b9956314208cc11906e23d8483689d4923723fc2238a1c913719746ea408b8c3642ec04582788f1b006c053471b92b626844f2892f13ce0c64672426f9ade04641b8871b0f1a27542af826f088a327a3c6c3711e921c6e6b78f61125a04644ea842313661e3445b806f137e11141b88957138e31bc47d89d909ca276c09780c3048e19942e5899f0e0a0ac48c783010e360b323c6c0850232275403789bf088a0dc44ab89c7022e31bc47d8f950186091c3c687050e3e4072211c60d0cbe136c21484390d4e108c78e86550c9e2df444d8c528be7216426245e591ba1a342c64289926224d444a8c831241046608c8f610bca0a244bd45e5851223ea08cc2891ec204644ab452ba21225aa08cc91b05123d841b88b4102321d0431989b30a56271c59586fc8a5726fc70e88fb0a6a09342f2411985123d844ed85c902320a2447d899f049a1b242f982b282330a247b089db0b9222dc4e3852b139e23ec4cf824d0d92043c08c82b28a5723ec4cf824d0a5643fc805491b85123d844ab8f61123604bc144892d1fb2267c4ed82b11781246e1448f6106e222dc3398f6306420f3c40e90f71236105413c8e298d0e12dc7144f63925a267c05989da9ec30dc40a14f59919a045c4fa4d7f93e6045c4654c158d3a35fa5c9c5530a0d0a8608b8904853724c408b8894852b0b6460a428986e241b2141c28305420a245c04283852a0a0c14d8b929ea7061c4b54f51830e0e227a7c68b07d902ce12780b29e9b20241774d8b9b16258a40ec67310393d2e7ed86c09e2316bc81a414387922f2c78881429e930f247884143a06a3d242d7832304f2050a7a4d03518de16ba7a3c05104c1233e2eb88ce9e8347c406043e784320f9a769c47f081640c240ec3cf1039064e0c983a2834f3b4c0d34f398fa63cbe01490e88dd71bac7b14f2988161042792c027034102ce059900a9e4740847cb4d2b9a5645922f9c3710be5142620785089e4341ec789c2191c8d3c4689f8e2d04f13c3679d8f5308e91b5630486d48ff316443fc4cfd86e633f221ec665087913be1458f0c82930c940a442d189de0b421ecc05907b134d61c98d34950f188c54348039006418a30cc24f0c313c3626690d49167167c4594a37864628da784c22107d524fe0b584768bb30e9c19085d9124a24fa783cff30f5e1eac36a48e7862e0c644734f05874e2e2a781c3c5074e110c661877d04420fa2780ca2d16160a5c56a43c386f20f0c05d413986f204e22f9c66109d619d40a388ff0dc217cc22388669dff424c82a4eb584f22f8a695c04b1d692ab6275855b15592d0633983a91681327e8b49150970f13948c742819a560a045c34c15993e3dfc7c683f918293bde0808a4c9de707fc4044ef18b4e40d2776c3af18c121e61d888789dd31c242214ee784d23012770c3c510693b5e5a886991dab16ac0614d218b4e410a27bc4f71a413b0e34682f29a4319c46904eb7840a030a615c2cb18553ad616086c0924b3f8c4924eb38c1a41a26acc2931ab1052633981489d6327f45018a0b194e278a5a0c3cf1682127a757c2791d4b10847144a9d96fa2a72750c9a10902269a73fc62f1cfd3a7e1e980c282930f4c0a4836e9d3b136c23a4e99817e16ba74ac3fd0b393a4e4468901010a235a140cd2b172e0a045d34e839e761f940bd4e818b263be273fc62d01de030a73ec9e3140612045054e7ba30a10425e0cbc1201539d615a81a09ce726cc4ed8481139d39a611a8f22802b0fd400a89749ccf268c2a989a49a4b01346924d838c3e360a732cfa5012e3d1a72fc22119dd39764988553126924362e485cb1219396e27285530f6d18d630485c9231a18d2725d06513dd3926724898d0cca264a724c6670cd227fa723c221018539060a785ab0b1d38fe49a808513bd38f6500855313e938ee2a9898a9c73241c2a989049c6b12240148027003a20de5be88369c57154c4ef43fd8c1a0ff245ec8bd0aa62302712c4f321e1388e8618f9498df19cc6374e219f2a27da61ec01b013d226644c8a0a97db27fc2a989f280032fb461e80009c3b26cc20789be9c37178c7de85c714193846272901894e7068c1018a72832316ac0c84e0588ae152a6fec4db0ab9376e2e386029aff35fc25f4dcb91ba37041b04dc38c3a136c213919c9b830aec1ce8203074522664d582b112711b0636082ea8f531ea42c746139f062264309454f8a9211642a74d3195220ba2631c4030a952d4e1888442851f0da45a9828f17cd2dce3e38912844f2dcc5b24215842a089c6314d1787da28541f24c4396a2345a5d5cc4320f51c8e3918bab171a0a2c69847239ab21c8c6884d0985ee034414590e69a0b34241f342a185420a6c1478d049b4340bc805488f806200bc00047c79202120448547b18f621f1c81c902d1f051fe6276888f07f216322d4c7f90b5135ee7868d7b1edd0f7e279867107bd18fe31f85089b3f06cc30e8cc3102e36568fa80c29497164c52549b58ab613ac35045a98ce216a237ecc070df921e6311865f18c10e6e0d986231986360c12b82550cbe205c43c80c3136a024c2e890a703ae0e6c1774d83902e473c0614d49875235226bfc44108e901be037919b1af704a40918b7c9a930c9c15b83a3056a) (ReplayFast.packedGroup 6 0x1d3a465c0871043170c6b247d18a8e03f406d80df172a35443e88d5f119625f441048cb81fa151c06d80dd19ce1f446af80df1aa21ad439584651f821f9c09a482188ca35aa3e8c0db172a3584062803500da1ab435b8785010e35943b189550a3a037467380df1aa2133402f80c51d56358c3ee8cbd00fa234c09a454795be03f4298869121f903f60438d65017e35a426785b90b62339c6b380e3101203a45ca8c171aa2151c6b087d108b2021c6b280c51d3603f23e8c5471ac202fc0438d651ad216e46738809182e16c46b38499089a357a2a3c0bf010e35946b485b919ce202460b88211ac6151c05f80871aca16e46738809182e03a46a88807017e021c6b285b919ce202460b80e3172a133c06287190fa120860438d650b72339c0748d51017e202460b80e3172a133c1fa8495100e2c9435e86b91cda1d5c6b985a10905201e161876b859625fa2a3c0871aca124424c848907f2357a0b0c451172903f6403890881e3058463f40e7902605b462c4087818a03840738c17172a00bc03680eb19ce218c35986fb01d6339c0708c17018a021c4658c58810f03c46b386af0d761ab43b180e7172a038460b802f01d6339c0768d51018a02fc410893b1ac2264c248854708c2357c47e8d6901fa021c760876b058625ca07ec1a9035a32f407e90aa9327421c01c82c312ff0b1c4b9cd071bea352a49dc0f101ce115426e854690431abc35d80e7172a038460b80ed1aa2358c4108d6108aa112c7e08d5f092e3cfc622803905860b1c2eb8d071a7a352a410c0f11ace1ab43b180e7172a01640708c1700f603ac67380ed1aa213446b988d30a3e2082488c5b51ad103c60758ce701c2305c06288631222316422980f092231acc37d88cb8362084a431c1eb03d220866b481358d2e3572078cd610d661bec35686d901ce2e5402c80eb19ce038460b80ed1aa2031443184d10d2a358c465851d0a6631fc3e18135197a03c441081a90425232e3ee8f1b1979218e356807b11a6357434b8d691112055c63f484f94e21a3a425c65d1ba51bae42c909c8dbf093c33785de8d9330e473b466fa01e39da2ccc66f226100560408014893b3d5482f8a968717138c2c6853a871327641c489ad078a1274789883487130e241c5806f13e50e2e0a1899307160e24488897306e6232c08b87ef1dd227fa1c5c49d0712087441a83cb0c1a301c14e438992e628245068389071611fc7ba849d061a27cc2e4814313260c742cc840b219a3cd45d48d7f0c0e1b222ccc49d061a0eb441d884b11960dc436f438b941228341c589730e66050c375899287171f247c14389941216644b9849d06c6281430f830d0286264c18e8bcd1196061c427838907160ed41578dec909f050c4c987450e661bae67e89108b3312741d68c98893b25fc24e89e50b32020c6e1459992e625fc24e89e5115a26b449d8143132616645048d7b0486244443f8735195e28322ccc97312fe12744f288ad135a24ec2cc88cb0286264c3758a05030e28341588d2710c64382375c5970dd6283224ec973093a2824037897e893b24ec2cc88cb010a127442787350e6e1c7c37891050b8606d40c28a0d12e20ac44d6449da00224ec2cc88cb010a2fb4205884f0e6a1dec24e897f141a120465d8a04909f213c49d4bed92761664465808509421de43d68e1a92ff25cc4f98599119624ec0a18993062e353c4ff8bed12fd353e6a78ee91411353e2cc8d7f0286264c18b90011a9e0cd44f287350f6a2834805860716a62ea26a7c49113e635fc866833522061cdc31fc5e30f1e18fa4bfcf710a0d213e0a1899310fe24422ccc5991a9e28222ccc1431326166449d8a0d025e26b41588973062e213c4f283af2002433430c884b12fe3baa6a7c143132624ec506812f135a0ac44b9884f13ca0ebc32f861b18c2281415e848b09021834488827d1b220dcc6cc828d1a9d166649d884f13ca25cc2cc8a0d025e26b47bc83b510bf217c5e64f798286264c18b82b1070e18647eb8a08909f166c1d7893b141a04bc4d682b11be628248008ef9057a096c56246eb92760ac44b9831709da1724800884f0e8a1f243758d2690bf328c42f414386f2050a7bac24d12213dc612389109edf3ec4519903505820af41b78209046220d440487fe9edb229408b898a9ec70dcc4b44f618b0a121a086c6550cae043212ec4e904b93d260c4827a85370a6c48e4f0f84b62b64765d1c71d6a47147ec891c9d6b243c8e289389be70ebc6f94e61822e1fba715c2b1103e39e26ccc2471d95095612b82550055223e447806c9aab046488f4bb390a20e925d3ce2b13b90cae119832a972f2e9c6aa8bb3051a2e5a6aac2a5051635d25d3cd99174e0a4c6aa4baf89aa2eba704c0cf00e537b641a83ad12f5339602f808109a23982361c6c30f0a1362467c8cf242625441238928974b0a0c5d24cad80aa013c8b24cab825e0af264fca05131e09a44854c83889211da637c2b122c63dc48924c41832a31843268dec97e702fc1ea4baf81a20bdc8da488b872e3eba444c6d90ec6149c26a8baf2141221e2af8fa09107108411a44a7894a129a440d055090d21f64458883111221f44438c8911012d061928e088d2b358426a8d6884df2d0476285ee823304641b8860d04de15840138019211219cc34a4afd95fa32b457e8bf31881)) (q (ReplayFast.packedGroup 6 0x6a438c81bf182e01142378639172a354440387e0808b1c6400981bf182e04c402980c1008a339c0dc81cd039605a40b286811ace2b7c31b8cbd172a11e47e08f0b1be238e4356851d1f22150436c874e808b1c640df8c17026206a40228d6702da2e543f082c30c621dac6a8404580a61c6400981d30aa211e43408153035a03040a98c7f03ce3584291804500a6357c1f8805f037e305c01d807b0262004c71c81211b160d6c77280f7197a1f74488435b844a091441b825f1a0d074e22981c98b82359a0dfc131037e1c620d6cd331bd504c638c80c10026136c53484888027004c09881571acd04c60988c170182004c0d687190262305c0dfc04b09720b8c56f81d2835b03ec9204131826235ac009815300a6154423c8b951abe358c1f9871917a6031c24b908721060b0c2eb85db1a0e01440a890c719ce352c0d682c7197a354410087de8263004c0a98b9500a6357c6b183f30e3211546b084d10262305c78584970a8e1ab428e851f0eae35a42418209215904c601c8013026207243cc8ce682631c6422a855100a600e400981531d3a0d6a009cd6300a6357c38c803918fe06fc235845508de359c6b08b950a4600d409885471ae6305c3b4876d06b6378c35b84910f8647ec2dd8cbd19ce15ac0fc8012837f31fc6b18361037e359a1b0c0531abe1c640b68453172a358426883610a8e35cc33e8c170ed23f041488de310ae398a1b0c71908a635840b68b9500b6014c6af85271ad20d840d484a30ecb00d48dd43618e32114c6b084d100a6357c0b68b95006a02043fe86ad0d2e35740b48ce711a618c46a841bf98fe1c642a881bf0a42148c6b48d6108ae1fec0c041bf98fe358c0298d5f0e32221422b8d611ae61d943b486bb1bc61f0c65e8361035206e40df8ce7182e00ec064909486c31c6422b8d611ae61da46f187c3197a014c6af816519ce0d8424884971e76305a1b0c5bb0ad60d841028910910b154463f8d6300a6357c01c8b95006a04c43fe86ad0db21f0c65e801703011ff65ca80711e163f041488e63182d04c60298d5f006a06a45e98c17039206fc6738cbd16be47ea029c7190182014c22f84630896359c5ca8d610ffa31fc29181311ac6151c6b98c170ed223546f18857837e15b2098cb951ac2359c63f852302620fe471a84369053080406147fd80721c640a88ce708be359c3ccc5b51ad2082406147199aca1c646b385bf19ce1e646b487d383fe12d23cec5b519cd1e666b287190ec316c46b3471982d2208467346ff8fea3572287c205096b00e406144a382d2339a098c4b50946305c2a38d62818315940988f8d0dfe359c0608d650a1b16fc2d88ce71bba35a2098c50f0aca359c0608d650072109c286841d08d2113c5ca8d610e32305c098835a8e331d842918c7f02a204d237fc4eb026203042b2850f0dfe358477e851d1ace359427f803906b6305c38c8d5f083a11a45ca87618ece151c6f18d630b7e16c46738d691ec232f40a8874f8f8631fa38cc955007612647a046ff9dfa359427f803908ba113c5ca8d5f1f1a1bfc01a91dd1be20d6c3578d63177a1d6c38c450f8aca359c0608d6509fe00e4093850f1dfa0d6c60b87610f361acc785874f17291d8628e85548a1f15946b380c11aca143c3a7847a8a1f15946b380c11aca143c23e874f82ca04d2287c41d08910d7e8ee849307e641c435740c186be357c2878d6307e6030427f80390aca359c093835b182e00ec24b84130eb21d843b186b71e162e5422b81531ac2221463f450f9b0e03041af85511f1a122a1afc6c701821184231850f0a221434029835e8d431e642aa435f9ac62b7c34086310c523f0434789130ffa1f1c0918127182e106c4358e92818315941af8d61084e357c3508f8d08ae03045ca46b99dea1a62060c65109d6196435c80c119cd1c661f984128d7300e46ee882f0d310d7e2b28d6709fe0d7c67384270d423e3427585b51ad216bc0f18205041232f463f80f70f3915b63e18cbc86bf15946b3835f096a128c60b8d6302ca05445ca8c7f0a46151e75c8f0a86bf359c6af86a11f1a13ac6ee835f02a235a465e8c7f0a42215c47e40c1892213fc56f803523f61abc3ad80c121fa3582212c0cd0e3202221f7c15d18fd03f624c856c807300e407e42b98b723592073c45b1ac1021e4fc8cbc807300e44658ce680730fbc6af88291aa202fc4048c1701c62e540438d650072124424a895d1ac500e678586af0d7600bc07386530cb2031456f90870072022416182c70a8e341c0d48d4b197a08cc02a8ee3057206bc428842514d231621f7c8291aa202fc4048c1701c62e5407386530cb2021c6b280c515be126435c8cbd1746421c0d782c30596316468380ff00a21f4c77183ef0bae420a35cc0bf1012305c0438d65093220a46a880e3172a421c2a3c0e70cae194c32c8adf05860b1c5a48d4a81cf039c6b38547182e037435c8ce68a8f1d3c07e890919ce20a46a88547172a201c843474f89221d3a484c0e71ace1ae604385bf1ac9151e0738d67010e359407181358b7e339a073c0fd0a8e35843e88c17121224ec6af805f010e35942668499026a038c67380e51aa201ec46986b901cd24ee23389098fa2305c2a38d61172a24240438d65099a031474d8f0a921312443e88c170e9f021c6b280fd092a358c2c08adf208a) (ReplayFast.packedGroup 6 0x414c2b5845b197a27e45ca416182c22e547b98f3b0262027c00987dd04e616542454161819a359426680431abe0fc402f81310b3e027c67380d70026316401f847f23ba3cf435687630dca255433287dd197a01f407a81e503561f8c0c58ecf0d36371c27483190b9e3832098c09f19ce03346b280fd8b7235a2066c09f19ce035401b409f806e03342298d610086357c0098c5900722e144db8ebd1ad21a5465e8c7f0a4e03d404f90a0819b010c6af8037007235940668b9500b2034c8ee86ad0dca03f40988d6107fe057463f80c3170a005c0f181fd1ad232f47f08d5d099e272c1db818d0ad6123a098c03707de00dc07e80431abe03345ca91dd0d5a1b6401c90a102d903f60098c5901e60fba066c173006d02ae26690a10a4e027e38386e2808700dc0098c590772305c0e5844d1ac2010c6b28011019a06c40d78ce7197a05cc5ca888f0d5a057463f88891cae35a2021c45f006f02ac07e803708a2357a01bc043035203f41ff80ab038232f404f8d6903e2004c62c80f502c2305c6b38edb0da21b643728f17031631fc2b58487095235942df80368087058460b80ab0086027c6b48d670072028425483f881fb058460b80ab0086027c6b48d670026316401c8d610a3e03f40508491095212bc6b28d5f12aa47c439e40fd813e35a46b38d610156004c62c81c1197a03d40d481ad1abe118c1fc40ab813e35a40b08c171ace11fc56f8b9501fa073406880cf1aca354467391471ac202ac0e881cf0c6d02ae28f801318b223546af85030d4223f204fc01318b2058460b8d670156124425484af1aca357c04f8b9523ba1abc3ad873d1ac21d4c0bf409f8156058460b84af1abe12a46b284911ace004c62c809f1ac21cf43ac87631d5a16fc01b8c7e813f02ac0b08c17095e12cc04f845d002631646838d671abe140c28d8d6b0bee1a042ed89ee813f02ac0b08c17013e12c4098409f802631640b08c17015612bc6af84a91aca146c2598491038232f407a803915be07b404f817d07f6339a0f6c01318b2359c281803f008601345ca8d0723ba1abc3ad8e430832347c12788d0815721b44ae8d5f002631640e08cbd01ea058460b8d67007202840d48edb0da21b940be8ce7091615ac0c580ab03da1b4c11543b9895e25721b0c7d319cd08ae63f81f982b22e520e0c1c10a1e35a20e0c1c10ec235920e6cb9501a603f20e0c161182e07046b48d67096a07e43ce41c18b0a08aa0b0c1610392339a0dfcd6902fb359c0be8209096905866b3801318b205845ca80c71e16073465e81af0772070400881bf1abd07360b08b951ace3c2c359879b08fe10946b4801318b216140e68dd91bba357c28e81d38a0615520e6c47f02c210946b48585039a07fc00881a91b9a33a46f041cd88fe05842128d69172a004c0e68cbd0b0a37a40bf41cd87fe004c62c81af06c105860e684570026316401c8011035e05820e6cd6703a6118c6af81cd1ac2004c62c803902da3c5c6f288fc83a7359c0098c591aca00440d481af197a05640e98585096e378221fc5b51acd10965ca80c701fb359c6b180fd07f316c46b2435b8a3a1102043c01318b207ec100808719cd03f60098c59172a00c41ad806d0d5a1d8c36380fd1acd0d6e0098c59006200e424884a9182e03040d881af19ce058600b8cbc81fb03f46af41359dea357207ec8fd1f463582073ceb900d901768d085ed08f500de0ac8ce680233594066801318b200dc0738d67026a357c2818c2301fa1af4008805c826b35940098c59006e04d46b184950996109209ac0e71ace35940e980e71ace359409a835b07ee05841b0c01318b200dc78580c1092237c47b0856b038232f21adc0e71ace3594066801318b200dc0418d61099a109424884951ac60fe42df8ce706b612ac7b0858120b632f428a856b06c22e540e0888e86c30fe471a88ae86b735946b381d38b6235a20e6c15918fd039e0e681d301cd0b960b98ce683a735940098c59006e13340e98d5f093210920e9c467039b35940098c59006e2e545d18d5f1e1603043568491092a1b946b181cb089a35840e68d690fba416c65e856b11de070467341cd8b7222241f78ce68397147401c844d08ce117c6b08b951aca3c2c26686ad0ec610fc00881cb18fe14cc6b485b91d7a339a0e5c7671bc6004c62c803900774784850803a8383004c62c81af01ea1ab4372818b007207bc4178d5c81e312a40e08c170d7a1afc36e86fb039632f422b80f0839703240098c590362079410940f18026316407882050b0a16bc28e8533230631fa078cd610026316401c8d6903d603c48ac882918fd035606a846d172903560098c590072072c35986fb01aa06a40d88c1710da028206ac63110c603546a841cb819e004c7d48c588383004c62c84910952204c60b41bf8ad637620bec20f002605f206ac0d5042506e63e68d50835b23f47c98eda81e3147c29380f11acd05b65c28d6882632b7c172405388be359a022cdf10a8900ee37f8d6880272b7c38c80531abe004c09881a9008a12442548c17007603045ca816d08ae054c6b38d6118fe148c0d680890d7a1b743e18cbd0382129a0d6c719026206a40228491002612a460b80531abe00ec0608b9508ae35840b68d6702a631fc29180af01923bec67387690372378c2b640c19e16031c78a40458262))) (q (q (ReplayFast.packedGroup 6 0x21e343864d0745008601080870b0a0afa043c16d00420aec11f823d057e101434b8691073e1a1c32d40218c3a30fc2c9816d0c3a05f41f08dfd0c3a05f41f085930d1e0e4c7aa84ed09f649040b6869d09f23fc42b580df01ba024426f91a9005612fc308823708ca3b2c0108e391972315467086e7171900863918087060622f40d5802082fb18742c9864b032e1bac3258593032e2164325903d1eaa05b41cc85930c3a157425f80df01ba1a1c1f4861d0c7611944678aa915a616fc56a416d8c3a164c1d4816d19ea1a3c01e8d9502da18742c983a90d1e33d40be818b05b61baa0c5c03d0c9a0ea430e82ef15e6025c3fa416d82fa0ea430e859303161a3c1d4864d007a3094061809709be05b20c5c17d075218741948c250186205c04b82f30b26257c86d417d857e164c1d4861d221a161a0b6c3a90c3a0bbc179840d056e2e0a0b0c61f0b2a1dfc32687ed0d2e168a0a6c243178104fe1e78321047504d613e8fc08263182473740459a66011208ec029003a098208dc54d223d03f613e8d1481eb086406140f1861a187c1d683c9206a19cc41a81ff1ede3d32073c5cb22c1034e60388171f0d033646f82491231021e5ba8cb1051632d2029c8d7122623c4765884d11c900fe40a85d30c9e195c32a8eb3086209e401f8b7d029a0dbc021c697206d00fe01f8037102a174c13c82911dd20d3201fc7cb1dd223ea01dc91312021f1c8154037806e3acc40a84510862119c839814116f900de7748036807322cc57c8cfe806f00dc0728704806f00dc0238b7d210a118c52a83131f0d00de32f803708ce11442f584f6806f157c0a08079108a33bc6ef4013840a0434015401180a6339c01f84910072357c008844b1aca00dc6b18495182e1fa41fb804f00762e540098c590062034c03686af1c8606a43f28cbd01ea047427f84bd086d00fe01d8b950026316401880110072357c2258d6501a601b435b8785006e467c6b14039807e359c0098c5900762e54018801100a6339c01b8d6315be0fcc281835f1aca11546b583bb1a0e00e43578f0b0ffa305c02684b907f500e60098c59007e359c281803b172a00dc6b183f3002200c41af8d6508aa35ac1dd8d0700a6339c01c875b1c86104c2488497182e15fc0d481bb019a3b6a01fc03b172a004401b8d6308a611346b28d5f01a6010a01dc01108a2021c6b3803b1aca00dc6b1801318b2357c01f83f30926140c20987730ebe15ac3cd85550a3a1432043c05305c900ee22b801180a6339c01d8159172a004c62c803101ce021c0d48011006e358c6b083f500be014c673808115be151c6b983bd182e1db472181bb0d6e32f40388fa901ea034434f811b1aa209141fd8d07009a0bb2073c05319ce359401d80e701a607e2073c0371ac600446b08d730eda1adc0298ce70076004c62c8fa903f1021e008803b1ac2014c67380371ac6004c62c80871aca05645ca803101a6039a043c01100a6339c01d80371ac635840098c5902b22e540ae8d670a8e305c6b988d50ed2357c3cd81d28023014c673803b03f6358401b80130072147400880871ace147c6b482231bba3dfc2a688bd16a203c409f881d1716312c60940f180a6339c0fd80370026316401c91b3029e3e8400c8cbd1eaa06bc0508c16810f014c673815d007500460298ce7007605740298ce7043a14746b0805319ce00ec0fd8037002246cc7d080870b2a1632043cd670a3e35a428e80531bba339a008cd611ace147c6b480110d2e312a008cd611ace147c6b481a900a6339c0438c170ff60042043c05319ce35846b3851f1ad2147401b81bb183216346ee403b9ac2014c6738c7f010e00ec29181731acd00ee63f80371ac6358401d8d7281ab0e64160403b8026316407980390ed2378c01d408798fe358401b8d63002631645ca803101aa021c6b940d598fe35842938d6900a60d8204fc03f1df6021e3b4876d1bc61adc5b0915880a7027c15c809f03d600dc6b1801318b2014c6af803f010e07242368453172a3584067806d015b1ac46724087813e03f40438b9508ae11b46b0851f1acd021e056801318b2014c6af803f013e035403686ad026235844448c7f01e2021c0dc41318026316401c84531ace3c5c63f80c3010f00dc6b18201232e021a07ec0ad01fa2e540098c5900a6357c01f80371ac6027c269806d0d5a1d8c77d8d6108a610fa07ec09f08da10fa078c03905f204d206acde30d6602b40098c5900a6357c01f806c80a7014c2da809f813e06fa066c0f51979027e04f8d6881831f9c4698724813f027c22f8820813f004c62c80391abe20842368b95018608141048cbd18fe06ac3b24043a3ba1adc3c28eaa806f033460b809f19ce004c62c81b10022010c6af803f006e035424880f101822e52066c0cd0952359404f8ce701fa04c46b080370a621102098c09f19ce03342548d650922058465e807d03ca05b40be81310072030c1058d5d147a0be46a882d7187a0aea0bec013013e339c0b08cbd03ca01f409880cd095235942588491008600e440881db075605b4061820b1aba0af451e416d899a017c06b878082c300e475b8131819a12a46b2809f01fa339a066c0cd1aca027c67380431abe00dc0098c590262058428e85310a66358463f84cd1df637948c141618262027c6738037002631640b08d611be2) (ReplayFast.packedGroup 6 0x20ac0c8883910ca1d1c3a4871f0ef61bc40ca87f710aa06dc046885b021e2de419886610b22379c40c43318816020403d807f21c221c4889843310a506564158191107221943a387c5032a21c47b3887a832b0ebc32f832483230e9c38a8d2110c20cc43fb81950322030c5cc8710866320ac03e807b011a420442d81171c322152192c08d18c10c8e718801084c32f5c175414b96c63c941d041418366187c19141239ea6251a045ce8f05e500ee2ab8efd09d6198470f803b101a340465d8123091605040458aad0bea3524344814b0ce23ce20a5c1b30ce20c92045c6890366111c1dc8f2f05e60b8c0458f0c82830c3427586e11dfa387c198803b101a1a2409481b30986052c0a084470aae340465d848b02461984103866d0c1e3fa433c8f390666098419242079aaa0dfc1c48bbd1202256c1af8986829703b467641418282155c01d8d010296054c31c8478829713ac2ab8dea828313ac2ab803b1a0211d40a98dea807719c42758e1f1dfa00ec10386e1036619847ed861f0d8100ee20e8c95040e00ec20e84eb0dc2387c77e81b30d12144436083e1058205040d984eb0dc2387c77e8557108e052c7418323902e0bca103c42d09d61b843308671177d00ee21684eb0dc219843388bbf1c3e3bf42ab87510ce21074216840b09d61b840948661040e113c228908b064633ac5f9830b1a6209f40418bad0076243448943238ce20f441c881a104c1081e70f8efd0aae1d44338841d09d61b842a581411eca081c130c02b10a24722103c67109d6155c2a582070dc2387c77e81290366198454886c10d12375c654815107aa2d547a7412991fe04a401f83230cea13ac33084471cd104a670f8efd11fe04a41fb84eb0cc219d4191803f03660ef461a41299dfa156c70f8147064619d40d984eb0cc23ddc28981290d121b041308fdb14390ef630f83bc87c33404217802a864b0c9469543bd8baa39a4192c01b1e950c8e1928323123623aa192ce1f077a0c9419183210cea06cc27586610ab626d468085131e721a2469543bd885e0c8c1928a5d00550eee47d895713b6062c49640918b3a02421dcc5d108110ede2e581ec8757258c49889a301ce27d21ccc7870f22385439c856f134e25ac8a68936842f242c48288f117ba239201fc03f042e0f4c3068c07006e317210bc2170cae174c13c8dfe842f00fc422408b8126036c2ce855708e900fe214842d0862107c433803f011637fa01fc03f102a085c1e985ed0c41085e1e7865f007e4514218841f10de0f24216840b0c1e046440a85ed04aa00dc0a3855f1d2e05ec08789cf12ae26fc5ee899e807f17ac2f3803e8013085c00443939d0e0fb2119cdbb1ae20a4c5d84197846608c473a8df8831b06340cb8b57052630120cbc29f032d0cce0aa853f0a9d0bb6126840f06661cd439b87b50c7d033617680cd12c90bb612682ec8723009400c8e0116f50dd617980470fd50d86272831d1cdd0d7e134837300210d2e1d7821d1a090c6e41188a686071fd41f442fd94b626ca176c2471265041e1d4873f020e43da092c025024a03fc6e542e780aa3b8a172c11913190b6e18b8e8485732cac06142898b8e33f4126860920210a1e2728dfb0b961e3c3ed41c183821222141c1191b890a06101888a84e704647db42678cbe2a72130c4f518c509661d88d8284930d2c4924245822e139c0c38bc30f2a0dd211fc5671efd08f62e590f282070c34306806f0e122d445cd8ba9053a0c34543825721120eb42b080270186122410c8103106a16743fa8755185908e613e8ba0846f2dbc5b88299051a2dac7198b6c845741bc70341498ac2052406942118c1203f2100c68d10e507e61e7832112ce3ccc39f41f1849e1724158881f1ced07b608c81171c5507961b98d9883a7374465341d189da16442c684ad0ff1073e144891c839b38fc46041cb923a39c449041bf92d606fc4b441c9866e192408c8978837f06fc4ad41c1802a123a0dfcca70e0106e60d6825882fb0464489817d0e0106c63178d0e835f23344618481117506b68ae85f0832f0a1c5ac418d9822306c1428b5c8317172c8b0899e82fb0dcc4ca416d9eda250a08dc119023504de75089ae81230ecc4af40219e3a205200ac01502da164c30e802104b646c44af40218b2606541d5868f0c9a37da00ac4391982216404885930042005415f8485026e103434b842b1765045644f88cd118e22948e6888c812333040108015057e121409b869717660244061400b801605e2088cecb1591005626d8014818b0dc433d8d54809f3b2c69f4015804205b4097801504fa09e411c849f079e19cc87a8e29074900560b6861d004204bc2c984c50aba037406f8d0f097e18ec2278607018a013c205869d010615ac248849d030a06740c584b70d221a5c0be868707220b9c32d802b0b8a08940c68197035a0c0c140805f035e00543808411206201fc26889750eea084436782f504ce0bf46a9401580be0a0c1268271022a044400a8b891a1906be141849112a224a40d786ef10aa1e8c4dc41af8e660c6c3d9805f048e24ac19b863d022a180c00a8b88835b23dc0d686ef0f5a41f20d6c8d910aa1e8c4794197832e3b744464197916222d444b91cd1142166445b418d91f227444a989d7071247342cc89808317164c2c3905f17e105f6347864d0739)) (q (ReplayFast.packedGroup 6 0x30c3158c750ca20d5c180866b0c9e194c0598389041e06d46fa824304b638bc4bb85ef08920174205806904221c3411f88ed1c7223944468905062e04ea11fc2a904d2250c48f899512f245842fd82ac84231c7439881c9123a452c16641c9a06605b40e441b58c9e17c433586511d9606d4108820d0b1e057c4ae847c842319ac76583890ce602cc7d0819b057a06f4638826904222262115c5ab0ef9083e32385910a01080633986511f4239020e3c2a111c907164728907111a24140e1c117034506f61c4899111da250c4bc824d0cde02520dbc389193e168409841a38f3e0cda098c98d12d20d7c48340f59b5e17f46d340bb8386242a059c3711ade3554059868d18e902ce6b783711aaa04640db827d01ea04646b783711aaa0e240db84431c92052c7f780b31362068c05d890b11da223427485a11c1e172c0be40bb9ade35541b889b1034602cc0de81191fde0e240db84431c92052c05d81c309d21684098860d084630bc15e8e35032a05f40e2807e826304640a58ecb04b6071c100894313220c64098420182320dc413482751a26082436d41c7823208041b98d8b041d06f608c8d6f06e235541c481b7088639240a580bb1fde02cc0de81c703863b2c27485510232168410785650401083e1b9891d12de3fcc3048e6f0f5e0cec3c942019322262c48f816d1c463fca0e3c1bd1ade04646aa8371036e110c724814b01763fbc059865f0c361594211859d014a38d481f82bd071214ec0e1819502fa068c03f85a1038b172c24083191e3d070e08c898f06e625aa0dec0b31ade0dc46aa8fef017606dc221814b037a186c32f8565084638d42ce80a5207e0af444688d7032a2dcc0be8c9111e106f62a881191d9623b4472888d062e141c2b28904836f0c4478441618c5e1dbc72383ea81670dc480d8d5506e202ec09c8fef178a02cc0d38160836b38e47498c0e834f1c2471a80c31dae31d42d5820082c30dc46aa8139023205f405d81a31d96096c0b081a7071209f415e8bc11a062644134890e834f452c158889911ae473448f41619aaa0dc405d825b1d9605f41c481390346058415888990c12235a0b0c11904fa0af4681833d1a3502ce1c481a3023239240a582d90846273413e817d02c23b2c12d81cf056202cc15e84491a0617f468e40b3822a069c18c80b30a0e27ba0d3c94312c60d844b741a3823225e44a3837311e1065608c895b12020dcc4c34161823215442a982951d75052e1728f63120d04e61b88d550b4a31cc4d840d592c22e441d38c248153068c0d080190295025630490f8811b2254446808d0e5e1d0c8eb88cc811b453443f8119114902064ad889f010a247203fc70112b6227c4b589471926247203ec579057d01ee09c88010272206c040882d00fa203c03d807f10fe091c76640818102025452480a8810304e4054837b02c21bbc3c58c7b103614e441e899d107d01f60468139108204e4054807d0076206c040883f1b921e8439985671492422c416880119fa182c421407d8272206c0b0808d027220f4420807d010201ec30b4095812a04e403e807b0fe2206c42a883c811b023411580a8811b035409c807d00f6058404688330752065441e8855022e1bbc399900d06e62002046c0d5027220cc04680a90cba04e41d4886b105a064639f857b21ed058604a81390fe103560548095027201f403d87f1103621943a486f110aa06dc41e810f047d02a609c8848812b04e44248139015204bc04a40b189523e1204ac0a900fa01fc05880d5012a3c6415e88e9199a05845f9882f194a00142dc8cc882c30f4c0618119067201f403f88e9198a202406d80df06a20d3c3ec409581aa02c4054866b0cba01f403f82bd012a04641bd8cc4812b3bfc47481610b56122404a80c282c34484849848e81ab02a415e80b101aa05842c28205034d058678c8203036a0f52058c0a900fa020403f80b1057a331a058c0a90162035632e81c5038e0642058c08100f601fc15e8c1e8153020403d807f0152058406a80b1037a307c57b8f1921d63d5a0dec0b102c202a432e81bd11d219ac44d8f19050222020dec0d502c2419a058c0d502c202a403e807b00fe02c410281bd15ed02c60b080d5016106f68338be8816316bc01d80b081ab212c054820f02c201ec040807f183e0adc57b80d5031e0ec476f81c3037a44ac1cd82590f96097c0238e7e841f058424541b580f601fc08c837b183905861d8865d064902a61d8865d064a02a40da809d00fa020403f80b11ca20b7c2458cc6816320f4420807d01023d7440d87a70e96219441940a9836a0e04049809d058602a4058807d010201fc0b0848b198e0b5c66880c307a20c1c66941b5838e0ec432e8191811a1a3a09cc07d010201ec0c8906f10d204e442d8f5d0f421e9c39986f3036a20e41d383c5171620ac41888550fee202c43f8819043a20d20dac08100fa064483788690272216c7ae87a70e9621944154139832241bc434807d010201ec415808d179a1fdc09c81b5178e1bb42748e150e8621842b988650ce2167c4b08838827306448378869011a2f34330807d010201fc10781390aea37242b984e310c2167c2da855b0ce200ec8218a732372332a09cd06f10561e843d387330e96219441c83c5027220c4405887f106a20620cac08d2101064603e807b20de) (q (ReplayFast.packedGroup 6 0x3c4205ac18b026a02d20c5c60d23120dfc09a806f0c36062c0e586510ca6193c42281ad0be200846fa82010d22163c89b85871d221a34762839d2321072e30691891aaa186c13e837f071204d40c586990b56301c7c383251c4e081c37a841f08620eec34c860d0c3616ac60386a500de04bc42881cb02f207947488cb68397221c0a791b3004a17920c5c60d04fa04d4037837f031602fc3828bf31c26389c09788fb05223c7433b811a83170dfc037861b0d2e030c4178ef50332080c2c5858f0b2a1954526826e816b197c32c86510c36183432a85f121fa0e2427d8845016a0314121806f04ce0ed460683cf07a63e1c713869708f615440e785950b1606140e589db12ae062c47d41cf839e0b944ed8957116e0edc4cf42678ca21a648518c4b0b56057c0b18c0708f504d632f8671007e13cc5e285a91fce080c4dd80c307aa38944ac819d04f6099c09a860b0bd218bc1bf88fb00ea2e9209ac671069a19ec03a88fb052204d438991192222081a192cd2501be3f742fb43078cd60e2433986711aaa0dfc71980110d220bb60db80f485cf014440242358cc208d41738f470a2d0b96482867305ca17644df42e5858604641d5838881530e9c8218971078a348409785ad034215f405442df9a42292a0f2c65f1ded030644a889f1156233445281e5111901ee03d80c0813301ec04c42d980f60f6216bc07b07050b3e03d8d3a859b01ec39642cb80f642a2164c07b0f010b1e03d869e856f01ec71b404b80962c6a156c68b0be2174c13c41ab835634ba155c40f049a03f417686410c86178c861850885530ea44af8191020d091e123884c850716dc880411b8e0605e207ec28306e203f480d895681fb0dc4790906f05062474154811b050625bc07e86071e0e0e2207ec11b05060aa408c8371203e35544b7838917561824134825b1d9603f2154c28306e20aa44ab860b203d046e141811906e2250c837856902350a0e6b7837302320aac48f828306e23c82155c11906e60a0c12380b3078a0ed44bc8319132a0ac48af87470e3e0b3c0418bf916a10aa6384828196a202ca10fc3cb106903865488421058102ee30e8c3a8073038401c86070c2225ac5038a030712242c05d824d012a1ee439c8e77134e273c8e68f05131d00e6070823f11c6280c4b5861f126e093c30e89e1140e1a2c344803913d6103c601889d0552440c4e788c313ee043c221812f043e076c470855f138900e64b5861f126e093c50386890072375c406810f08161b5c49183170232263a01cc565050216bc1c4862901861bd4071890b0c1200e2140c28107110aa68978534847f03844718a03071208fc31d84e101860a064b5890b0176093404a87af0f721eac39c86d51cee0a044c742a1a3a6343a11fc301047e0e244b5890b0176093430480950f721c3c39c82ab1cee327c140c9a70ce60f3487b423f8efa273a070c0e1047e19ac4e7423fa22e273a108d089058106e6306908904f20522070c1030c1a02e43848b5101c2030c0048301129e0f5c4b58937140e269c48581e5131d0386384844300de038405c81b90b8a445c4b58389118627dc4d389eb0a76199408b918f0f0e38820dcc61b0c1a197c0dc881481c3193c339866b102a466c4b588c3131e27dc12189eb062e2e4a05cc61b0e12197c81f812f07fa110c2ce8bd90c9e466a05bc4fd0cbe220c1e340b1879e19cc01f90f5079a16ba057d0db034101a603482c905962bc2034cac5058e2b1a025c34714c10016057823f0c62012c26a84d300d2114c0b182c31b2602c46fa8005185634da058cd93058636145fe82c5016234da034c1630551012e03484d3050236ac6cd8211054230cc070804b1dea31a46d880b703f633e205bc4d3016e02e475187a521a6335435681a90e9a3cdc1c083be80970b0c1508c3301c22d0c0258ed085430b0c16582c71a8637d46c6421184222ed20fdc1fb13a50a0626a84d30502167c7d184410a86137435c427584ea0a2c1528d7c84eb35646ce423f815e134c2cf823f056e327211fc0af09aa08fc13a8631191909d616182ac847f02bc16184530c620a84647414585260a943188c7c815f133c0578ca1099e135464b84d304ea326a057c23f09aa133c6dc82cd0a8614f45a284d31b7a36b405b815b02aa051467d8c6b00621a8c05781a90356196c66b90452192005479b40af8062133c05780b701723ea435186ad035206ac3a68cd718ae26ec1c083bf1b650b3626a84cf1b72134c2208dbc85430a8464582c7058a2f940588c78856f114c55d42ad855a321c6fa800518ee0b2c5ef42ad85860b1c1628bdf016231da154c4531b4502c602680b085430ffc24482bd002a37ba140c2c31b6e365c1408c3105960b1c6a08df51b110a06161800484eb157c220423f89a6135426781631b4a36a429b844084230d5413e420f838e22320e4c72700e506d6380824d141504ee339827c814b09f41af408d920e22344828081822e1fbc7ca89791ff61e4202ec66b18ea193c323865101663c4c41a83e906020d5c1888e810456140431580c30c5e1654052805d0b2215440b1820d030a066c15e8081048617c476540818cd619cc00fc389039e1c6c00f88e5128602048a58358803f072439a871f003e0234455405d9e2620d43238e8107d20c44339822b0a021654052862f0c62) (ReplayFast.packedGroup 6 0x1304103908b02de407a044c60d2112040c32f8f5b1db20c1c389865b020210d40448e94820b257c30681030c460b8431d82e3231215841bf810d04dd03fe10480bf2112188c8cc85f722ca174465684bb03aa004a048c0ad0c1a188c1d8821101fe17dc04888d50c620ba2048c60d01fe06cc15680d323520c3c06180c918be188c30685f70816024207fc60d211209e40818149231201fa069c60d0c462f3c07f80ad01a6188c30686570be2111419540ff8c1a422413c810323be05241bf810481a718348448279020605248c4856101a60dfc07f81ff02f1041632b86230ac203fc082826e81c3040c6aa40ad8c1a02b432b864f01c21a641e880d281c30ea43068c2501a502b630680ad1986034a056c0ad01c20f4430680d281c318347ad86230be2040c07086991db20c1a070c3a90c4618340d68f5b1d323adc20f8846815b197c3bf807d0242038405641218cbe1dfc32b864f024241742bd8698824318342e8865510f20f4434b88170f523e1c0ce8255150d02b63068f5b0816188c056908904f60ea48408091820646246aa837f071201340088091018e0d7c4c240e1978a38941cb8fe680ff0e246aa8e3306fe01fa064c6730269031e4a1826911c9008601088fa81830c3c8fa40b98b5643d2010c0210711028662882c10036028404540b7938641bc1c440ad807e0aa2051c5ad176e356a00fc935047a24f2003c0b1003e001c338834d0cf6313c1c480c500ff004447d802184d22612003c0b1003e313c03780070aa201348458d54800f001c07e807f0162007c627802104d200448c4837e804346244c240078162001c205806f004101fe8c48388809b1544845837f1c7201fc0084021a312024200fc94f1dd2001c2058c4f016201bc30d865f08461c242188b51014602cc026855108be3e1c0618301015a02e415e8389075600840c282050d32193c2f88243003e3bb411f89c11ef616846bb40218c36001c026845f00de1c240588b51018602e4056838901660eac774821903c63e1c18085510862108c05188911db2107c2058021189e031c11f853b215e1e1c3c88e150e72030405b820c8183058c0ab8fef051e0302063c1991dae16ac100820c816f167c34881bf073215c405b8137030e2ddc0c6914d04963bba05cc0b9033625c2056c04d0aa23ba40588007081601bc048404d8e12001c2188ee90846028c4488ed90162102c0108c4f00de1bd40268e3901230e2448388ed120a244c14388e4809b2d44059804d0712024411985fd173a18c413a409187122d44059807f002202447d080ad018e2e6c5cb8b5b0a460732063c3dd07c6310a048c0111b1638f44b880911cce02b40638d6d197e0af41c28d4c818f148c0738934815b05145b6404d809a01fc11c8d79183600446ba85470a4632147d0809182aa056c5f381d7117901fe1c4826900bb38ec4c6404d84662ee46be8db51b7e30dc13a82ff005e031c3be806d03c602b2003c0210162186c32f85f70bde195432782e7000e013405f8d5b152a110c77a834d02f10136003861b0bee17bc32f86550c9e0b9c01080b1009a1c24061404d869a01342af8182809b384c65940078846038430d85f70bde3c745be804d0cbe195432782e71bea3134058806f00ba001c048807f0d3208ec10283a480ff186c2f7864f00de038402e80b10cbe17dc32a82e71e3a2df4026800701220f44603807e800f04bc044800717a1022634c8bbb19e10176070861b189a17dc6fa8997047e17bc32788911e3a2df4026802d0cbe195417385c51c5e090c0108c4f016201bc64184e1180e2d9c5a882811d6e078c0ff820903ae18c4044805d1152228c45c8893191222fa044c1d7044e445c0e2405d90fa2d945ad8cdb0192084c35186f90dee08dc36e86bb01e604cc0448e451d8e017446440e18c3617bc327807f01c2138476b40e1912202c40c5407f8c3617dc7178449004211da02ec0fd04d2199418b90330e6a1cbc3e0873b0c09008630d81cb006e118c7c380e50626108c5a8807f0042069c1ee805c8043186c62684631f0e0394189807f0c9e17c46fa89970d222d447138219006e108c205806f23be08fc010815f041a06141c4853b0e36035450089f50b4238f47bd40d58b960e3a010c61b189a118c7c380e5062601fc32785f11bea265c0378037084600840588b511c4e08640598f730602477c7f78a4d034a0da4060407f88c63e1c30d80e5062602c45a88e27016600dc2118f731122114420f80490602102c8ef8c4d189e01bc32f86991dae082406a80e1016e17848b4801316fa0e24087816b024204c410b80c100fe02041d540b79e3a02da0e5c0770bee404c42240b582ee19e2058cf31016a02c209ac3d3241d02c601f86730c1a04d40e580b121ee0f3c190881d0b560dbc603815f0de9072e09a81cb0c1a186c51b8c6483970e2408c83ba826b183462740b58c361834385865f00de00fc09a86730c1a186c51b90fd084622446008367181a0f3c1e98f871c4e1a5c23b8431039602d432d8805226e0b4c2e289051226235c47288f103da22320e5c67300de00fc306861b146e0d9c606869707a63e1c7138423064a0f3c600865f026a024411f81cb02de075c285818500423c742e2853b0e360b4c1c78912839730041b58be302ae142a09ac673179640d41bc8eaf2276))))) (q (q (q (ReplayFast.packedGroup 6 0x7d4293803d16722c145138ae50346133c17b828b056d0336006803d0d06197c343865d019a04f40118fe304820bac7658ad70a4e2b3a09ec03d0d062fec30386850cba198406c890511ca0e2433285c70d96240448987b10f7a376c300843d0a4e2d1c5868ad705ee093c18240d98cbe197448740cd8cba241c01e8bfb00b60034341868700463f8c12082eb016e11940668a1915a62b5c5638ac5159e2b3490681f5099e1b347368954819b197c06640b7807a3c02006c03d0c8e1974330864b0aa2055409685491c72010c07e80b715922b5c563802303ea148413e8fe3069e090409e8ad3099e03640068ace816f1544323864b02aa04b42a486610cba00f45fd8e3901fa362c32f8e4b0c0e3cbc224847523b2102c05b83470b8e09c20d1c03d034905560d18154834b483406c8a1e82ab197c5448b4702aa29ac1a3851d0a3e2ce422492251e5e2b4a0aac65d037e05546aa8b18834715440d181a4837f00f40aa815115f5068e2d881a2837b06f40b3815514e906f652b815b14a5068e546803d037a06fc58e8afb04e605440d18a6e837f00f4586815506f229bc13e80311a122bb20dec5510cba355458e81ad82b636020d3d09114fd06965168a2b0b6228ba0d1c553068d008e0d1802314320a2c5614023852e008a0d1c03d143e2b1c1428adc833b197c32e8eca83330bac765416d807a197c3438683045e05b2034c03d00d2290451d82c5147d04ee01e8fb5158d010609d8a25008228620c6c03d05260a3450f418b8bfa0e220b6cbd504b5058601e86871a2d051632f865d0cc238744ea413b806a00cc56640d78cba198407e8e391b1d02665458abd168a2bac5938b3b14da0d0c06b82ff099a026201ec62f00790416323864d1d51010e32f865d0cc2362c71c9221049a27f201ec65d0086051407280e901da11ec1888d55020a0ce401e865f0cba096c765811114322aa40b78163027505160b0803d028905860b080430cbe197401e825b1d962b3c0b6865d071209f4919416d8d0e04641bc811106162d5451c83e68087010c32f86470c9a1a1c32e816d007a0c4412d8ecb1716030c5a882810d3247bc5658241184a29dc5618343037905b6021816101ca03b406f844100861a1432f865d0d06131401e825b1d9605141208ad3158628645688a3b05261254480416197d6030a0a4cabd15d62c9c56a80cf1379044632f865d04b604420a2c65f0cba3c3a021cb530085044e32e8d548087010c082c03d0cbe197412d837f1aaa0442021c64d020a37fc3258042820b00f4089855f0209044e13c80e504fa0c4c51c8e2c820b00f4343827d04f2006c01281130492041209dca770f122962082c66102263f541aa86850d0e0de40bd8e4f1d1204ac1ef8104822719348d28e971ed502960f482c88123029408987010bae013409d88cd1eb205f448981b50556068c4f38a010122281c1228f03135d04ee8378112814b044c4fa870106fa253c09d8989120602944f8413b93ea0df41e481608227013488b89da8127205c046c61f0762442c061405d8c3e0ec415c8b2b061e024c294825880af171c2e58a0a809b0134335867300ba258c02b808d006e25ba046c61f0cd6239407e86730712031c4a1827d00220dfc1d6830d0c6a1c0202bc6710cd625a427288e5071202344ad80ff00ae25ba046c66b123a0e24472864f011a1eb47f986a712dd0236335891d0ce6250c1c486630ca21d143d087010b96255c0468947063a266469386a908fe06143d78f551fe6048c4b78df3113d0236338866b12d2194c00a852b0e41020601b80fe80bb017407f86730cd600da02ec66b009a01744f7866b0102243c07e867113fa13943398991062e0e2433181131416172c3228739234e0232089c66b0ce6264418b867113fa3b2c283812f118d020633583890ce62644487826901fa19c44fe84e50cc602044d588c70fde044c0468ecb04b640cc397873713aa463c3c7821d0276173c2e6850519b20d7c68882d902ee2e02046c66b118e275410e86931069017602e808d0d2602ca046c3170cd60e242e3804d0ce619c43318647028a241c48284e502920234478807f202e1cbc207832f120237547ec41498cd624143388907062e013432381491202374c10787d6829319ac1c485c70cc638420a2c66b026f0a241c4405d8cd60e242e3804d0ce619c432388ed1316263407e824d0c121b2c4c3805d1ba606f202ec98b02da068a026c66b0ce2362c339838900ba38e407e82891c96183413e804c826b44e42a989c6809b001c081804c82673a9413d41318442474c06141219356093c4a3404f84b6013a086ceff091904160ee904703c1040668782a113a503fe306800681c3183408180068123157c16f40898c76342c177407f8cca2e1a01fc1b9006f040c03f8103015a0dfc01b80e1002618348449199071209ec32a864f0ba2004434c83c10892080c3d482ec806f040c30680ad00263f941bf8bf3018600dc66e4013812202b430681030c460844009803f0b5a0d3480f881700fe0baa009c0ad0c1a084404886230026022440b82ea8113004c311860d01120b84069cc070c75022631180ad0c1a084404882ef061e030c009c60d015a42243118279042202444af80d3020616ac0ff82050412082c064909901fe095c08282ef011217442f580130c62) (ReplayFast.packedGroup 6 0x1b40018040810700f45fd844f0d06197c343865d1c623f8c1758ecb15a648e4566402d807a483432f808304b60b0c001802d013e00f45848eab160d00b601e80d680071a0c34284bf068e00f432f8687005a000c01a852f16062cc45718b2f150629941ae84cb05ee0b2c55a40cf807a033c06bcb03122a2b8a067c03d241a021c04fc91515ce3aac57440838082008c04f808701063424573409f8b7a2cc203dc03d17f6113c22c920d0cbe19743308449048211047978041004601ac35b87851c7201ea041c03d241a008c03586b70f0a021c7558ae905ee03ea03dcb33168a3aac5a14027800a00f432f865d0cc208242a0801717f6116422482411e5e009c011814f06721a5c71c81050291005e0028209180d0036145829715de38c456c4005802e035c02c800d007a1384002846b08a6117c03d8b0d166a2cf45a780d1006a0fc47a182a50d5a1abc35a86b10db21cac0418a8d02de05d45378abf01e61e240f387e723060b1c19c8b290cd21494112831f04f6301c576820305ee08b45538ce51e3e27e2041c03d161a3bd459487e702ba2afa03dc46b08be114c0b1816f02ea020c03d897d054a1acc35a872b013e2a145338ab70fce2c8c603820303562a8204fc97d0d6a1cac35886ad054a034402c84d5175e222453c8a7503d61f9c3668a81068229ea03dc6850d0e1a0c59f8b37151e01ec4274083807a2c0c5828a7d14be01ee26a8527013d00163238699000a003403d840b0c5a11e203dc64b0c8e00142a2800d09c2005c06b807b0106033c5a7882f0b6a2b02067c03d0cba19842308e3900862c0c1458acd04ee2b8a041cb3308c22d3203dc005001a138406b803d1dea20bc603820301062a2c5a58b0b157a2cec152807b1c11020e002860708f2003426d86850c96197c3308ebf0c8e151400b837101ae135c343865d1b162e9c0bd810f1d4e06a40ee808309421de43998e79019e2a342da8a74819f00f48ec8c0b15322a9c550897d00f72224356400581ae003401e844b000a355c03d8a8323ce2cd45818b3303ea148406882a5180e0cfc10180f7153d01ee323864b0a92115426d865f0cba198403d8b4d169e2a3c7258ba70a42103c4f4407b807a13844178c0703c6080c03d8b0d161616d4557407b89b61a1432585891be200d43238549054a3d0c35686d900f62a2c5a58b43154a134c72c82d70672054203dc6610cba38e2002c03d001a115422584e1002e035c77a8005161a2cd45a78b29054a3d0c35a872b0fce056c55f4005801a035c00b84e100f600140ad8ab2800b003406b801709c200f422a807b025a0dc40fb80cf006a03645858b4d01a20a9417c91a3000a0b3206cc00d08aa005c06c815b1581036606b803d002e03640ad8aae81b300d40fb812d01a20a9417c82cd09a6056c0de8ab906b60d1a067c44b02b62ad203dc455089600f4067807b23ce2c0c1528ef500e62c848d786b480f700f42da8b0b169a0a947a18ef50d6a46bc593401781ae003400b80d9163a044c558807b0b6a2c6a03dc4e1007a2bfc02c846b08a62c7c58a82a509aa3bd403d8b10822700340fd801681b300340b08112802f0034323864b002e03642a440fb81a2439a00bc00d002e03ec5a584db08be051c59a40fb802e2c7400680fb167a112c0a28b3481f7485c09e401781ae003432f865d0cc2005c53f80fd01f615440c0817f02962a1490b84d50cfa271c54184db043a30a20a5c44b1506051626d814681f7005c0068a8b02c2136c22f81451505005e06b800d007a07d400b85210a4e03ec08c814b16162cec38b81519e922baa0a5c4db08a6117c596814782c2051207dcb1b08a62c5200bc0d7001a03ec2a8818102fe138426d835d027a290c78586ad0db2272400b8a9a827b19740a540fb801a035c32e814b007a2c6c57f846b08a6117c58f8b1516260a943b840d78c8e192c51780d7142604f451685490a420d1c508814702ce03ea0a3c65d0296288209eca2f01ae284c0fa800d007a136c229845f144e289429384d51df61da46f19159142205a40b78afb0289036622990b281af035c517816302b603ec51640d7945e035c51680d90a3a0d1c508815101f716d450b40d9801a288408c864701b2284407d87030d31036606b810f03f6060a06bca21023200f434286870cba19840ab815d14222bec2af8fa103b60aca066c28b059d016e01e8ae105162c02006c05b001a236c01e8bfb00b603340a3800d0c8e192c2af8545245206b45bf822115f50336323864b0a9d016e02d800d007a2fec342864b019a483406b8a89151a2a2c22c8465150a2a0c8ee86ad0d6e1d8c3c289550b72136453a85a1093200e451a8d2d0b11035e01e865d01ae058c0ae8afb1aaa2c7458c85b91561035e006865d168a06b458d811901fa355413980d702a20d2c472888d022e29b2066c05b001a284c516803d0cba058c0ae8a2115f63552043c03d1612287c08f8b0680b704b401e8bfb0c8e192c2a7803d17f6181c32f865d019a090c12d90db00b6052c06c865d0cbe27f44b4803d0d0a193434386830c9628041358da11782269423f82af010e0ad42c382ef034202746bb40d98cba241a02dc03d17f6197c0668f2f0892096c1618e31001a181c32e866100b62d1c5178b0d167a2bb417b84cd051613bc18285ff01b21b2c482405b80b6)) (q (ReplayFast.packedGroup 6 0x11740af816b0a96010c52c40178aa20014001803d0d0a197c32386870cba1a0c325815f02d6296452f884f0532243c2ed8a6508a2152c021400f800601e4002815f02ee00f4343865d06063932006c16b14d9001600280fd000600f432386870cba198432580791aaa09cc47283e515f61fd40b9821d02ca05644468c47022e38e45364005800600f4002800d08da2fea006c005163e00f457f865d0cc22c6c0068e3900860a341918ac8801b000c01e86470d06192c28e804b02a6381431d4005800611c48a78b1a8007005c01e80031602003457082f71446034402d81c90611000e343803d00060fa40118e5f0009000e00280230b4e009c316801f01661474007800d000600f4326865d1bfe486c1bf920d16322bfc54d8011162a2c5c26582f903de0332013c03d0d0618ec2708cdf0047003c002859f007a1a14343865d0cc21a0c325802309b6009c0168389071618b42c68bcf00720fa417e89da805b001401184db09c23b542454027800a008c27087f48047001434b80270d0a192c00780230b1a001401e800d0c9a1a1c32e83e91aaa16bc10480c924360dfc57f8b110022069c55840278d0a192c00780230b1a37740024023800a007c34b85ab018602cc0118809007a003c00680030cba0414110921b06fe2c6457f8b111536004458a8a4305f207bc14584cd0d89008e01e80050d2e02cc00f85ab0186003400186470c9a1a1c32e80ef07d23a2c23a836724360dfc5898aff0fa200d4684401f88fe001401e868317f6181c007800d0cbe1934343865d0d2e123c1cf8f2f20ce008c175890f12263b2c6d0400f801e007c74580050b0a081434180c30916245c876401f800a003c2c2803d0d0a197c3438683004e007c179808b1e5e436c2438b830a59009e00287dd001d007e002800f0b0a191c001864b0abe152c470812f19d1003e0028205001a000c01e802d005e007c0118041004e483423a80c300d61adc3c280cf0586003c07780050d2e02cc0ba8110801f00b4013800f005e003400f8023008200f4906806b0d6e1e1406782c30d061a1425f82bb19561e3200fc00f003e00bc00282050c5a3a3401e80c301de0014001847502ba1a0c3428e8d098e08c4323800d0c9a197434b82c106de04c4103402f801e007c23086850cbe19843418031005d007e002803d0d06007c31d402f801a008c205800f055e181c017402d801e003450d8003144e0abc342865f0cba1984341818b146200b42058461005e008c018cf2f1d1a131491f402f8cbe19744898411121d00b632e8003001a286c513818b146228a43428683144a00b4011862d097e28ac2498900805b000c513803d143e197c3438e8d04b6283c29782c301963cfc24b80510d7a1b0c508875d14561cf42358a2c801f00141028003001a00f4342865f0c9a1a1c32e86830c961a5c1ce800f143e289c50d8a291446017c17b84d1031628c4017862d04b6436c0168a2b05de2bd420d8a25034606ec24980a5142d00be01e86870d062864175819c801f009c0078687000a1a0c34b8205007a00b4175802f033a2b1a017c005040a1a1c326839d005e01a402c402f806200bc0198a3b1f1e2962034c2f7007a0034011920d21cd0166006802315c22b6c17c8ac300660b148d1402d8d0e19341ce803d0d0a197c330864b00aa3cbc12d90db0a5e48fc04e841b15e9003e02c86870c9a000c00680050d2e0e74102803d001e009c9068475005a01a45728ae315d22b8457384cd05f2047c24980fd059200440f9816314f101a614582f721ca098a016c00308ea00340028697007a2c245828b0316022bc45838add099a021c17d849301fa0b2457f81f302c629f2013c005003f0814603400f806200d40178a651f1e291a006c661001a136c01e865f0d0e1974341800f004e09ec13f8389003608bc1758f8500d2247c498892f1272247472e8317081e007a013c00d0006191c32580a3180d003e7f18005001a138434b862d007a197c32686870cba1a0c0b6839d05d62f3c75b8ecb07262a4c5628aa315950036001803d0cbe1a1c33086831c6209e413e8fe305d6006c0148119033a28645698ac7159e3f245628ac900b2133417a8355069e29dc56581f30d9a0b243588491086e41aa001c03d0cbe1a1c32e8683000600347188fe303322862006c003001a116451684551456003c2df8a16802f1a5c002400f800a1a5c082800503fe000c723921a801b00f400180050c8e193432e86830c7628c400b86971426288c0068a1b06de06341a188ec801b00f4341806d0c75000e002803d0d06000c22584550d2e003c5908b0301a2003403986b50e562f3c3f38ab4801f00f40018455005a2c3c007829f05262b1c7188adc801f009c01e802d14fa001434b8b01006a01c435686d91caa01ec56e8f2d001e09b203dc06d000500b601a80050006115434b80d1001a00b4035400d854a0032016c6b5000600b4036c4e101f100b639584e1000a00b457087e7170a2aaa016c72b01a24822001c005007a2fec22c844f00f6111c0018b33168a00d403680b7023e00b45a1406d807a2c2c32f825b1c620b0c48a8aea8007000c03d8447000a00b634b8bc5091d000e03d851d007a1a0c5fd844f241a009c32f86870cba000c7188fe30106010417587830d623b2c09d4003807a483401687830d62) (ReplayFast.packedGroup 6 0xba41c68ba51202097448341019b4212044d9408389e2020a07fc00301f61d0407c40fb8c3e00240fe8a1500e218ec303863301ae088c34b80dd016f03ec17480b7055e3ca426440fb8486394c6d082ef200a11fc085825281f3000c30f81fd142a18ec30380f90036035c06180dd01e6090c35540f98006187c00481fd142a01c41ea863b0c0e013406b880901e6090c17486ab071a29141ca8029028200c4600909681e7002430f80e11782101c15340e192ae036e70e883b137d01c650a81fd0012187c1d480bd0446037403882ef04860abc06cc0d7015a000c6138bc0817b07f410d80c28013002406b406381b60dd2004c10300060eb4186861f00122ea430380631f4a038406040638012007c5a88835170a01345b34009861a02f4531837101b20ed41d681030006187c004863b0c0e462c39a83890b920de407980bf0dfa343c08a8063128e250c1a288e480c7018c8bd91a712f103ce5a880d8817b187c186821d044202f2070c2af0299036641a8221106a0c3430f8b9b017b0eb409880a080130eb4186861f09c22d4441a800902020282004c00913a5018e081800301b200ec1b180390b92018c24080bd180e309c12e8da1049a241a06cc90518ce262c08181370005018e081800301b203f4126806301c21ebc3dc87ab0e720e2473b86d513460f0c4c54063875a0d8c01d801f0072277c2748b8b0206000c4c3806307110386081800301b2093418689dd1752181c80580d681b3241400f890081af017c07089da811b159414a405f922606d40be80030e02017c4d78e770e6a1ed404a838880bf276c380808d078a04c41c488350512017c4ca40cd8ce60f3c87a83cd06420ea482e80ad005e12dc0c88083034102364ed80d7019a187c18680bd0186023472982dc81af0ebc5c589950e020e24489828901fe000a066c12f173e276a054c321004d028e74f80b9018502162ce802280e307f44118c5280db480444f405b8ff22de2001c9d500b6282c00189ab121e03f41c4896f1272039c487400380b624e40668f0513c604c400189910712343c4638b8f04fa02144878eb504b63b9a02dc30d00b604c4687405b81e226444b789ab00b6282c05189fd0712172c05489ef009a01fc036872f048601c481940a993fa164401c85a1015101b60ec82af0ffe0c6403684e322521d141c383b5106a3bcc34c40bd8432087a051c443017e19c406b8039017a13cc2d38d211de2010c8ed80a31fa1035e22180bf06220e242e5896f0ad602a42cf90431fca26ac1da831906da0abc44c808d0076016c7d2859c815315ac4ea896f01b2035c06680a91e0a39f41c489fd1322015c70b40d992de275450589ab063203cc30e80d9118e061c1c4805701ee27f422183111ff224e41d68e6481ef13a407b8e0281e70e244b789ab063215ac02b80f313fa3ac427480f78cca3832079c0571356282c4f18a5b03be139c0c389ef118e00ec00140bd81b2000c0d480ca80e303f4487400393aa282c09789ab1132000c4fe80710d1202f44b783af12722e2c10e81270bba243c0ed8371030a091a05ec12f113226ac4b783af141624e472582bd121e3ad412d80fd048e346405e8d2280e3278c5058071007216840e94003825e22641d78671057a03cc0388e7d17160874001855f1b1a170467940f3825e22644d5896f19461464221877d06e2252c1da83c91dd626443a287331d9640ca06cc59b13aa0ebc03540d7819e2752068c6990712167c52d40cf82623b82066c015115a01340548bd88197101c30f8064816f1a2476140ab91c6271a001c0030219029600181328147000c77f409f80063a0204ec00304c1026600181f88117000c31340878006220a041c003168101ee00190b880f3000c757407380063ce2038c0031dd901b60018a9080d7000c77c406980064152032c00318c1017e001880280b7000c7af4059800610ea025c00300c9010e0018a508083000c280403d80060cb201ac0031a6900ce00190588063000c87e402f80061dfa016c0030805009e001865a8047000c347401f89b6007c213894d0aca165c77e8dc30c3a305200fc565084e165c1688cbb0c4a136c24784be802f006c00e85d4801f000c16a8ee2801b000c6ea40059ba6000e001800502be05dc0b5800f002e11bc22e8469243e007c0068a8b168a2ccc5a580f30155007e0028003001e005c237817123d9005e00b800f00060014341868702d605dc0af8685109e2d345479215169d005e0018005002e197c325815f0c8e003c62381771c62197433086070046115c00f83891c96182471c400f800600143418687002e197c12d80471e8a05ac01e808b02be036c0b88e310c8e19343fa836f001d005e002800302ee005c001865f0cba1984013802d005e11742288ad9166e140c9018962805f005c0168347021e0014001815f24420942016c027002e043c0028003007a197c343865d0d062b545a6846f08ba11a45a28b3b16663b2c17980db02e2057c55e8a8b03ce03cc0558b4b0fea308404c4027800a00f432f86870cba1a0c3038027005a2c2c56a801f05323b2c175827f06f223ea016c017068e1474013810f000a000c021815f04a1009e00184570047181c01e8bfa802f001400b800c803f2bac5a6865d03162cea006c00302ee003200bc0050006191c3258551002e))) (q (q (ReplayFast.packedGroup 6 0x3c31d800704b6014413e802903821a341d383131c9e3a2407285f3004a0d34041c67b00b30a4447d40258d4a00a40128031029e11dc82788e306fe05e2028c00f025e19cc1e7832121ee0f3404c91a900a2009402c9077082a01ec2c1813e80b3003c33983cf21ee0f34061802901ca0c8440e836f0e5219fa028c673079e003c87b83cd025e02648d480c301ca0c8413c881d06de058c6ff86f4801f003c02880590ce602c41e7832121ee105409783cd00e2160c03d405984fa003a028c0510c3e0ea400780cd0c6209fc71982ea80a300bc0078595179201446618e3104b1014602681070149003e6038cc307a2003c1d480ad00a2373c02c8bc9031e0c54190808187420abc8c4807781ae01ce1c4800300ae392429d8fcb224901460078c0700a218c4017859100720ea430f899b07a202b466182a100aa1a6478c86530712035c1cf81851366035427480aa80ab167c3488f690712035c02b89b3045202aa028cc0707a2003c017804d0d3218c42d58ba90b39003e8c48007180e330c31883d100e60a8431480770d1a04bc3f980830d220f3472480bf1d6e07fc2cf80390712035c2e580031d9602046fa8e6b023a0e940e084491766196418a805100aa003c263853b02023c7c5fb81ae81071a64026806f04b6020203bc2a100ee37d4040cbad11f501ce31891df175201ca03bc3d11c1608148714073800e301c1e880770d1a01cc705819b040a01f4871407788ae11b423183d1017e1fcc245807d00fe1a6475b83a500ee21d203fc6510a26013203ec0d7054237d415d8327019204e4765837f05461f1c69c407183423734084807080e701f4252848a803f184400f40719c02009a02fc8e3003d011e02389c6803f09f400f800906fe3554010c0210021007e02f838901ae172c03880c711ca250c4a3891d229603f4333831d00220dfc035889f003e01344b180730d2e3fe430a81230f922f143df84e512d101c606b805f003e0e242e5805f009a01c447888e711ae0ac447d806b111a071c0398697016638aa039cbe10d3101c6026805f071203f40388921123e09a4333835f06fe01ac14d807313060b6a039c931009a0a6c44a87d7048a24d42d3803880e303f41c485cb00e2039c4bc4071871221fc144873500061f0400386070f2d017e1c4805f12b624040ca89a1130e09f41af837f001224bc07380d680bf0204001805f1d960024038824d12ad01c600488fa80bf000c1c485c700e21cd43da87c51f2e178c304840b081e23c4482856511f63e34004803911ae400c02f40718006035c1c4807100e6182447888e71cee0dc46aa80b318920ed446b915f05621862039c3890b8e177c3d7874300e623c44738e771aaa02cc00483b522be235a039c0fd239a39dc4bc40718712171c47289430c123c8a032c04d0d3101764ab899f06323d448af88b7125a00360068036808b01cc4ab83890b8e011401c85a7178a035c1da805d133e0c641b682b1125a187c01d81b3137e027c03289b3113a22da02ec0d712ae016400a894501b622da022c38912ae01143e487ad00b9011606b838912ae01cc7c1847f008a267c6aa8070808b01fc0418ba901ae136c02289bf12ae01cc6618005116e20ec20584c101be030a041c07f008a26fc1c4895700e6181c7cb8d550f7201c439c899f066e001408b88b680ff01141c485c700e626cc70e85e30f5e1eec80480d6808b15ac33880730bae159401d84eb003e08d44d9807f008a035c2408d430b66351203fc59f003e26cc1c4895700e6035c240896d1f2e1ebc3dc8e150e72355486c856e80e7441c4ab40719cee1cd43da805d812a23ea023c0710cca171c1278319008e139403f8e6f0e5e0cd408b805d11e901c61278071008f01cc3dd804680e71ebc04a890480e3171c03f87af0e5e178c73b840f0329017602e806b875e166c035405d8b8e0c644df84e50faa1f14023d00701ad00de3a089bf0352032c01c84e712ae267c18c89b301ae39cc1c485cb008e00dc4c280031282199c70e877705063c7a023c0d70352032c01c83890b96139c3a0804d01a20f4c02e81b9181a02ac09a8003184e1b2a00cc0710012187c1d4808d008e035c05683d1079e1d0401d8c99136601cc17582f10d823cec636801906fe046a039c3a90c3e420401c848100121d040018243010619643298329010e102c2b280730a2d021e7de87af1c2a43ba041c3a9015d011e1d4861f011a011c04182ea808f026c04683a900e2187c121802f07a20f3c02680d7015a000c04e80470126205c3038088808f0ea4004861f016e31040a7808704be0dfc028804702f1024e00489b3137e03840498e5b11810276026861f0126205c2ce84f3013902de19481928137003426d80b700570ea4056801521b63cbc0cb81c10056026c02a84c0816f187c1d480c11a5102be05783a2811b020c7f180ad055e0ea4004861f005e0f4460380d90186090c03183cf06fe2e9447d408387a2205a038c1fd102e020c05e8171001201c4071800303fa187c0ba822306ee03ac06e8c2706a60d2406b8697016e03e4121810101e6023401c40f985d2050415780311cf5038e306861f142a18ea041c61f142a18ec306861f001207f450a807107aa18ec303800301f603e409480ff0446037407186930d2e035c2e48083033e320401c81010486) (ReplayFast.packedGroup 6 0x4400780070c1a238c00180cd01e2181c00089b3002611d42a885650a761edc89c4013819a03c44718389000e1834001800f0c3e00444d981190c0e00a403682430072015c224803108b200742008a330d821a3401985590936144c4f44011825206cc04240018916033408c80f1000e238c0078a730072117479d80070c0e1834001802908e201b44d98481177a057c0b58171082e000457e821517ea2fbc2078f2717fd003e06680070c1a035c380800f14920242007c0d7023226a44628a490a7227b473089fa800f001c02f8673124e001c02f811901ae004c001801b001e00444cf81f112590046003805f00222da2007c00700be0044007895707922e6a007c01b000e452c4a3805f0ce60af4009800f00720464539889f030e009c667401b800e017c07889570022187c06b83890b96003c01c800700be008c1da90f50b3e009400d80bf165600cc18c80350142101c0c380f703be277a01ac007004a017c07880368067269412e89a0804b00445d4402380222ea4003805f01e2035c009800f0072008c30987cf0e960172011c00f000e017c0788e728037004430f80d28027001c011805e8023001c02f80110162004c1878e9f21e90046003805f0ce6249c003805f00060044595877d0089004601980110602003c003805f0ce600f401a801b1d3203b40728079004900d600180d7000e251c48e8ecb18dd006e003805f023219cc00180d7001e00e400d8034807b001c02f8673063500d600180351242268c45589a50242070a01ac1f11262091444a401b801e14ec003805f01ae00e433981191d3e034401a806b003500d649789a103e2256a019c00f000e017c339811901e20c3c15c9189102e3a7c18d90f50b3e08140198bdb006d0046008803b000e017c33980f10e820c3c00781191d3e43d42cf8927006700e41c4800301ae015c4138029005b01b44cf89570632061c13580f7120d00a64cf8a4f12ad00468c48007001e00e402f8673023200441e4885f07b618c412d8ecb004e351c2e18ce2804f000c1c4860911ea23c40c38052802346240018045222a18c42b286f4801f001c02f800f0b22028c05f802700221df418780410dd20eca013c05f104a008e01f80b08023001c02f800f014602fc05d80110252008c5e24011800e017c05180110c3e17e2008c011000e017c339800f09da01ec05180bf0176008c2c8863b004e074402d858d0a26055c220893f06c9009e003805f0ce6003c27680a3017e1ba40214023800e017c339800f014602fc2c881190d2e320443b84890ac601a48258f2b0692008c314802c801f003c30d918901ae187c3458003000e017c08c8b8b0037267c49681f112ad003e0078011800e017c00d801121e9006e0038c0d00bd00462d58c06801f001c02f86730c76003c05880270b4e16ac0618e2701be004413c807b0482006c01484050aee11dc2f984368023009c2d3863b000e017c007822b01620c04008838901ae000c7658033128e31bc48e4033933e011c4964011800e017c08c86730c760c0400780b1004e16ac713837b0021009e003805f0ce618ec18d800f0162046487a802d069e009a016c25b0cf63b2c03040278c76001c02f867321ea0f4c713800f01620c6c180811900220dec012c00700be02c412d903505a623ea008c25b0cf60a4447880d71d96239436488d6801f18ec003805f061e3a7c05c8816800f003c003861f005e18ec40b83d1002216442d580648023001c007861f0c76205c66180110dea159400780070c3e18ec40b8cc3020e0f4418780ad07520134049808d062a3adc0404011800e003c30f863b102e330c08383d1061e02b41d4829d00220134049808d010e0c5475b867b0742035c15780728023001c007861f0c760ea440b8cc3020e09f41e880b3053a2f24896806707120dfc2458f3b0022081c0db804908a2107467b80f4800f0094003856500990096003800f0ce21bd40128007009a1944344807f0a2a18743458007009a01bc3358653025e1a44349862b12ba25141ce839f024a41dc03e81a0804b003c31d8e27004a0e9c7274025800e1a4c012800f009a01bc335800301ae194c1ce82af224a1f243d6847308163b2c70d4025800e013433886530ca204bc228807f1f1a145c34681891b95001e02880250cb200cc0978007005a187401e8035004d00f63448131009500d634e825b018a021c33d804f0712000c76586091d263022016c00f0c7600b47278e2700a2009432c8033005a001c013d189004d00b6007863b12e225841888eb6804f096c1bf8058804b014400780250576265c00380350c760c4c72780e501d201d4018802d069a1754013803d209a060203ac0250576265c003825b018a014413d91891d960dfc69b8d3f0316004201ac007004a0aec4cb805104f61a2c6e080c3006a039404140358d1600940078dc1025e001c46e807101860aec1ce861d0d12265c028827b0d2e022415f8c5b006201d40978035204a11da049c08d184a030a046cd290d31009600d8051001e09f4003802512c21a641e880c3011218ec71380838106445c1bf408384b6020a044c00f000e096c028827d025e187431580a7006a021c33d82a311f5021e05a837e806b096c0778bad11f619e40ba867a804b1a5c09780350d16009201ac02900360e7401a8846804b)) (q (ReplayFast.packedGroup 4 0x6c2005c007000202c43088ecb0006035c00586730c0e18b4317808b17820abc0a183b3079e0c8487b885d079a12dc03880c300f602a400a881d06de005c0ad80a71291002e00080b10232001c303868d0c22035c0018ecb17820abc24f8b8b0051000600086530ce619ac02f801900122bcc13f813906fe0082000c0070c1a000402f83a90016019c00a861f0c5a18bc0158ec91b3e03041578093062a184403b400b8002017c01783a9000e183430f800f0b3a033c0088013178a1a64316862f0b5615ec061905d00c603bc194808f029e04ac00540138002017c00980068023000402f80070022004e30880188023187c000805f075200bc007859d063625ec15780cf000e1a6431685ab18320bcc121861101b1003e00386110c3e000402f83a9210200e401d80070c1a006400480550d310006003860d0c0e046406680f1001e238c1c4800300020044014806d003632ec70e801320f9006e303840b08ca41f414a80138f72267c4ab89bf0e7245ea008c0070c1a000c2c9861f000e181c31680a3017e025c2068ed30be50006003860d0002033408c80f10c0e238c001800f0052090c316862f04ca025c15c80390712015c74f90f50b3e00b2000c0cd01e2001c303860d11c6000c0078011081618b4000401180723e2c4d940018c3e) (q (ReplayFast.packedGroup 2 0x13400289b30352032c00c803901ae139c068400391c60024000800d000e007c08c88e30012267c4ab83890c0e24b405880030b8e1b7a004c001000e0024097801f079218bc5cd40018022002c000800f000e181c30686110712000c7658f970f721ce44ab8cfd1309004647188fb001f002c02f80070262) (ReplayFast.packedGroup 0 0x2000c09788e3001200040018bc92272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31731 : (runProg 6 (evenMask 217) (s31731,get4 s31731 0) p31731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h69 h76 h84 h90 h100 h112 h119 h120 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4139 u32 32) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R (R Z5812 u60 60) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z6941,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2634 u55 55)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4906 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z971,Z6198,Z971,Z971⟩,⟨Z1879,Z7220,Z1879,Z1879⟩,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z5146 u60 60) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z6498,Z1182,Z1182⟩,⟨Z2140,Z7486,Z2140,Z2140⟩,Z3498⟩,⟨⟨(R u76 Z597 76),(R (R Z5438 u32 32) u115 115),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1447,Z6793,Z1447,Z1447⟩,⟨Z2332,Z7637,Z2332,Z2332⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4291 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z5990,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1743,Z6978,Z1743,Z1743⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z295 u69 69),(R Z4953 u32 32),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z987,Z6266,Z987,Z987⟩,⟨(R (R Z1950 u46 46) u54 54),Z7283,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3322⟩,⟨⟨(R u76 Z467 76),(R Z5233 u60 60),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),Z6570,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z7507,Z2196,Z2196⟩,Z3533⟩,⟨⟨(R Z647 u69 69),(R Z5540 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1497 u125 125),Z6816,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u48 Z2402 48),Z7743,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4439 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z6058,Z859,Z859⟩,⟨(R Z1788 u36 36),Z7063,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z327 71),(R Z5027 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6342,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1972,Z7326,Z1972,Z1972⟩,Z3378⟩,⟨⟨(R u76 Z523 76),(R (R Z5323 u90 90) u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1349,Z6654,Z1349,Z1349⟩,⟨Z2233,Z7548,Z2233,Z2233⟩,Z3585⟩,⟨⟨Z684,(R Z5619 u32 32),Z684,Z684⟩,⟨(R (R Z1578 u32 32) u63 63),Z6886,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7844,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4615 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u90 90),Z6130,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1856 100),Z7126,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z5082 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,Z6414,Z1114,Z1114⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7407,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3428⟩,⟨⟨(R u76 Z581 76),(R (R Z5378 u90 90) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1385,Z6733,Z1385,Z1385⟩,⟨(R u76 Z2278 76),Z7590,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3641⟩,⟨⟨Z704,(R Z5730 u60 60),Z704,Z704⟩,⟨Z1646,Z6911,Z1646,Z1646⟩,(R Z2584 u58 58),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4182 u60 60) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R Z5855 u60 60) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z6949,Z1706,Z1706⟩,Z2670⟩,⟨⟨Z269,(R Z4913 u84 84),Z269,Z269⟩,⟨Z975,Z6214,Z975,Z975⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z7232,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5167 u84 84) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6514,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7492,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z620,(R Z5469 u117 117),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),Z6800,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z7669,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4306 u60 60) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z6006,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z6993,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u120 (R u119 Z2907 119) 120)⟩,⟨⟨(R u7 Z302 7),Z4970,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z991,Z6294,Z991,Z991⟩,⟨Z1954,Z7299,Z1954,Z1954⟩,Z3327⟩,⟨⟨(R u76 Z481 76),(R Z5241 u32 32),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),Z6590,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2208,Z7513,Z2208,Z2208⟩,Z3548⟩,⟨⟨Z652,(R Z5573 u117 117),Z652,Z652⟩,⟨(R u126 Z1535 126),Z6833,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2440,Z7754,Z2440,Z2440⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4463 u32 32) u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z877,Z6078,Z877,Z877⟩,⟨(R (R Z1817 u103 103) u115 115),Z7074,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5047 u115 115) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z6362,Z1082,Z1082⟩,⟨Z1976,Z7338,Z1976,Z1976⟩,Z3385⟩,⟨⟨Z531,(R (R Z5341 u32 32) u90 90),Z531,Z531⟩,⟨Z1368,Z6682,Z1368,Z1368⟩,⟨Z2238,Z7564,Z2238,Z2238⟩,Z3595⟩,⟨⟨Z689,(R Z5626 u32 32),Z689,Z689⟩,⟨(R u127 Z1586 127),Z6890,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u57 Z2512 57),Z3805⟩⟩,⟨⟨⟨Z141,(R Z4643 u60 60),Z141,Z141⟩,⟨Z926,Z6146,Z926,Z926⟩,⟨(R u100 Z1860 100),Z7159,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z368 71),(R Z5093 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,Z6430,Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z7416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨(R u76 Z585 76),(R (R Z5388 u60 60) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,Z6746,Z1390,Z1390⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7594,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3647⟩,⟨⟨(R u7 Z713 7),(R Z5759 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),Z6920,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2590,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z762 48),Z5958,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1732,Z6957,Z1732,Z1732⟩,(R u120 (R u100 Z2709 100) 120)⟩,⟨⟨Z286,(R Z4924 u32 32),Z286,Z286⟩,⟨Z979,Z6234,Z979,Z979⟩,⟨Z1924,Z7266,Z1924,Z1924⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨Z446,(R (R (R Z5185 u60 60) u84 84) u115 115),Z446,Z446⟩,⟨(R u120 Z1228 120),Z6534,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,Z7497,Z2180,Z2180⟩,Z3517⟩,⟨⟨Z629,(R Z5497 u60 60),Z629,Z629⟩,⟨Z1479,Z6804,Z1479,Z1479⟩,⟨(R u126 Z2380 126),Z7676,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4363 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z6022,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z7018,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u120 (R u119 Z2914 119) 120)⟩,⟨⟨(R u7 Z308 7),(R Z4985 u32 32),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1032,Z6310,Z1032,Z1032⟩,⟨Z1959,Z7307,Z1959,Z1959⟩,Z3353⟩,⟨⟨Z512,(R Z5275 u60 60),Z512,Z512⟩,⟨(R (R Z1311 u30 30) u58 58),Z6610,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2220,Z7518,Z2220,Z2220⟩,Z3564⟩,⟨⟨Z663,(R (R Z5604 u32 32) u117 117),Z663,Z663⟩,⟨(R u126 Z1546 126),Z6865,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 Z2459 48),Z7783,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4546 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z885,Z6094,Z885,Z885⟩,⟨(R u100 Z1848 100),Z7082,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z340 7),(R Z5063 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6378,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z7347,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3412⟩,⟨⟨(R u76 Z573 76),(R (R Z5346 u32 32) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1373,Z6713,Z1373,Z1373⟩,⟨Z2242,Z7578,Z2242,Z2242⟩,Z3610⟩,⟨⟨Z693,(R (R Z5638 u32 32) u115 115),Z693,Z693⟩,⟨(R u127 Z1595 127),Z6894,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2541 121),Z3823⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4687 u60 60),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z941,Z6162,Z941,Z941⟩,⟨(R u100 Z1864 100),Z7203,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z387,(R (R Z5113 u60 60) u84 84),Z387,Z387⟩,⟨Z1127,Z6450,Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z7421,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3456⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5408 u90 90) u115 115) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1394,Z6762,Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u61 61),Z7614,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R u7 Z720 7),(R (R Z5779 u115 115) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z6926,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2608,(R Z4071 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4247 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),Z5974,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1738 u36 36),Z6965,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z290,(R Z4946 u90 90),Z290,Z290⟩,⟨Z983,Z6250,Z983,Z983⟩,⟨Z1937,Z7275,Z1937,Z1937⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z460,(R Z5199 u90 90),Z460,Z460⟩,⟨(R u57 Z1242 57),Z6550,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z7502,Z2187,Z2187⟩,Z3524⟩,⟨⟨Z638,(R Z5512 u32 32),Z638,Z638⟩,⟨Z1487,Z6812,Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z7716,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4415 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z6042,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z7055,Z1765,Z1765⟩,(R u120 Z2923 120)⟩,⟨⟨(R u7 Z316 7),Z5003,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6326,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1966,Z7316,Z1966,Z1966⟩,Z3372⟩,⟨⟨(R Z518 u12 12),(R Z5301 u60 60),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,Z6634,Z1341,Z1341⟩,⟨Z2226,Z7525,Z2226,Z2226⟩,Z3570⟩,⟨⟨Z679,(R Z5611 u32 32),Z679,Z679⟩,⟨(R Z1574 u32 32),Z6879,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u48 Z2463 48),Z7823,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4582 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z6114,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1852 100),Z7097,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5075 u32 32) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1107,Z6394,Z1107,Z1107⟩,⟨(R (R Z2053 u36 36) u56 56),Z7398,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3422⟩,⟨⟨(R u76 Z577 76),(R (R Z5369 u90 90) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1377,Z6718,Z1377,Z1377⟩,⟨Z2271,Z7584,Z2271,Z2271⟩,Z3632⟩,⟨⟨Z700,(R (R (R Z5645 u32 32) u60 60) u115 115),Z700,Z700⟩,⟨Z1638,Z6898,Z1638,Z1638⟩,Z2564,Z3837⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4714 u60 60) u117 117),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z6182,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R u100 Z1868 100),Z7211,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5122 u32 32) u84 84) u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),Z6474,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z7475,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩,⟨⟨(R u76 Z593 76),(R Z5429 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),Z6779,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2323,Z7621,Z2323,Z2323⟩,Z3674⟩,⟨⟨(R u71 Z733 71),(R Z5802 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z6936,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2616,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4166 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z5826 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6942,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2635 u55 55)⟩,⟨⟨Z247,(R Z4907 u84 84),Z247,Z247⟩,⟨Z972,Z6202,Z972,Z972⟩,⟨Z1893,Z7224,Z1893,Z1893⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5153 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u32 32),Z6502,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,Z7489,Z2151,Z2151⟩,Z3500⟩,⟨⟨(R u76 Z598 76),(R (R Z5439 u32 32) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1458,Z6795,Z1458,Z1458⟩,⟨Z2334,Z7639,Z2334,Z2334⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4295 u90 90) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u112 112),Z5994,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1744,Z6986,Z1744,Z1744⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z296 u69 69),Z4957,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z988,Z6274,Z988,Z988⟩,⟨Z1951,Z7294,Z1951,Z1951⟩,Z3323⟩,⟨⟨(R u76 Z470 76),(R Z5236 u32 32),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),Z6574,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z7508,Z2198,Z2198⟩,Z3534⟩,⟨⟨(R Z649 u69 69),(R Z5549 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1498 u125 125),Z6823,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u48 Z2408 48),Z7748,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4447 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z6062,Z864,Z864⟩,⟨(R Z1789 u36 36),Z7064,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R Z5034 u60 60),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103)⟩,⟨Z1076,Z6350,Z1076,Z1076⟩,⟨Z1973,Z7332,Z1973,Z1973⟩,Z3380⟩,⟨⟨(R u76 Z525 76),(R (R Z5325 u60 60) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,Z6658,Z1358,Z1358⟩,⟨Z2235,Z7553,Z2235,Z2235⟩,Z3589⟩,⟨⟨Z685,(R (R Z5620 u32 32) u115 115),Z685,Z685⟩,⟨Z1580,Z6887,Z1580,Z1580⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7846,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4631 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z6134,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1857 100),Z7146,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3018⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,Z6418,Z1118,Z1118⟩,⟨Z2083,Z7409,Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u76 Z582 76),(R (R Z5380 u60 60) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1387,Z6734,Z1387,Z1387⟩,⟨(R u100 Z2282 100),Z7591,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3642⟩,⟨⟨Z705,(R Z5741 u60 60),Z705,Z705⟩,⟨Z1649,Z6912,Z1649,Z1649⟩,(R (R Z2585 u54 54) u58 58),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4183 u60 60) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R (R Z5858 u60 60) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6953,Z1712,Z1712⟩,(R u120 Z2703 120)⟩,⟨⟨Z270,(R (R Z4917 u84 84) u117 117),Z270,Z270⟩,⟨Z976,Z6218,Z976,Z976⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z7234,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5170 u60 60) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,Z6518,Z1222,Z1222⟩,⟨(R (R Z2162 u46 46) u58 58),Z7494,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3506⟩,⟨⟨Z621,(R Z5471 u60 60),Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),Z6801,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z7673,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4307 u60 60) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),Z6010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z6994,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u120 (R u119 Z2908 119) 120)⟩,⟨⟨(R u7 Z304 7),(R Z4977 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z992,Z6298,Z992,Z992⟩,⟨Z1955,Z7300,Z1955,Z1955⟩,Z3339⟩,⟨⟨(R Z491 u90 90),(R (R Z5243 u32 32) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1282 u90 90),Z6594,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,Z7515,Z2210,Z2210⟩,Z3550⟩,⟨⟨Z653,(R Z5575 u60 60),Z653,Z653⟩,⟨(R u126 Z1536 126),Z6835,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2443 127),Z7755,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z878,Z6082,Z878,Z878⟩,⟨(R u100 Z1845 100),Z7075,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5049 u60 60) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z6366,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z7339,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3386⟩,⟨⟨Z532,(R (R Z5342 u32 32) u90 90),Z532,Z532⟩,⟨Z1369,Z6690,Z1369,Z1369⟩,⟨Z2239,Z7568,Z2239,Z2239⟩,Z3596⟩,⟨⟨Z690,(R (R Z5627 u32 32) u115 115),Z690,Z690⟩,⟨(R u127 Z1589 127),Z6891,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u57 Z2518 57),Z3806⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4675 u115 115),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z935,Z6150,Z935,Z935⟩,⟨(R u100 Z1861 100),Z7163,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z369 71),(R (R Z5097 u84 84) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1124,Z6434,Z1124,Z1124⟩,⟨(R u121 Z2112 121),Z7417,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3446⟩,⟨⟨(R u76 Z586 76),(R (R Z5395 u60 60) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1391,Z6750,Z1391,Z1391⟩,⟨Z2295,Z7595,Z2295,Z2295⟩,Z3649⟩,⟨⟨(R u7 Z714 7),(R Z5766 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1657 u128 128),Z6922,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2596,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z779 u12 12) u32 32),Z5962,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1734 u36 36),Z6959,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨⟨Z287,Z4928,Z287,Z287⟩,⟨Z980,Z6238,Z980,Z980⟩,⟨Z1925,Z7267,Z1925,Z1925⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z450,(R (R (R Z5188 u60 60) u84 84) u117 117),Z450,Z450⟩,⟨(R (R Z1229 u84 84) u87 87),Z6538,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2183,Z7498,Z2183,Z2183⟩,Z3519⟩,⟨⟨Z631,(R (R Z5501 u60 60) u115 115),Z631,Z631⟩,⟨Z1481,Z6807,Z1481,Z1481⟩,⟨(R u126 Z2382 126),Z7690,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4371 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z6030,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z7023,Z1755,Z1755⟩,(R u120 Z2916 120)⟩,⟨⟨(R u7 Z309 7),(R (R Z4986 u32 32) u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,Z6314,Z1044,Z1044⟩,⟨Z1960,Z7308,Z1960,Z1960⟩,Z3355⟩,⟨⟨(R Z514 u12 12),Z5279,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1312 u58 58),Z6614,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2222,Z7520,Z2222,Z2222⟩,Z3566⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5606 u32 32) u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u90 90),Z6867,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7787,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4547 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z887,Z6102,Z887,Z887⟩,⟨(R u100 Z1849 100),Z7084,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z341 7),(R Z5064 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z6382,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z7364,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3413⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5347 u32 32) u90 90) u115 115),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1374,Z6715,Z1374,Z1374⟩,⟨(R u48 Z2243 48),Z7579,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3611⟩,⟨⟨Z695,(R (R Z5639 u32 32) u117 117),Z695,Z695⟩,⟨(R u127 Z1598 127),Z6895,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2542 121),Z3830⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4695 u115 115) u117 117),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z942,Z6170,Z942,Z942⟩,⟨(R u100 Z1865 100),Z7205,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z5117 u32 32) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,Z6454,Z1128,Z1128⟩,⟨(R u121 Z2121 121),Z7428,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3458⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5410 u60 60) u90 90) u115 115),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1396,Z6764,Z1396,Z1396⟩,⟨(R (R Z2319 u46 46) u61 61),Z7615,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩,⟨⟨(R u7 Z722 7),(R (R Z5781 u60 60) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6927,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2610,(R Z4103 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4263 u32 32) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z5978,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1739 100),Z6969,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨Z292,(R (R Z4947 u90 90) u115 115),Z292,Z292⟩,⟨Z984,Z6254,Z984,Z984⟩,⟨(R (R Z1945 u46 46) u54 54),Z7278,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3317⟩,⟨⟨(R Z461 u12 12),(R (R Z5204 u90 90) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1245 57),Z6554,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2188,Z7503,Z2188,Z2188⟩,Z3527⟩,⟨⟨Z641,(R Z5513 u32 32),Z641,Z641⟩,⟨Z1490,Z6813,Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z7719,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4430 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z6046,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z7058,Z1779,Z1779⟩,(R (R u120 Z2930 120) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z5010 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6330,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1968,Z7320,Z1968,Z1968⟩,Z3373⟩,⟨⟨Z519,(R (R Z5305 u60 60) u115 115),Z519,Z519⟩,⟨Z1344,Z6638,Z1344,Z1344⟩,⟨Z2228,Z7526,Z2228,Z2228⟩,Z3572⟩,⟨⟨Z680,(R (R Z5612 u32 32) u115 115),Z680,Z680⟩,⟨(R (R Z1575 u32 32) u63 63),Z6881,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7828,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4583 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z6118,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1853 100),Z7100,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z5077 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z6402,Z1108,Z1108⟩,⟨(R u120 (R u100 Z2068 100) 120),Z7399,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z3424⟩,⟨⟨(R u76 Z578 76),(R (R Z5371 u60 60) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1378,Z6720,Z1378,Z1378⟩,⟨(R u76 Z2272 76),Z7586,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3633⟩,⟨⟨Z701,(R (R (R Z5648 u32 32) u60 60) u117 117),Z701,Z701⟩,⟨Z1640,Z6899,Z1640,Z1640⟩,Z2576,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4715 u60 60) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z967 u84 84) u115 115),Z6186,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u100 Z1869 100),Z7213,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5125 u32 32) u60 60) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z6478,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7479,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3472⟩,⟨⟨(R u76 Z594 76),(R Z5432 u32 32),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),Z6780,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2325,Z7625,Z2325,Z2325⟩,Z3675⟩,⟨⟨(R u71 Z736 71),(R Z5803 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6938,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2617,(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4167 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R (R Z5830 u60 60) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6946,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2639 u55 55)⟩,⟨⟨Z267,(R (R Z4908 u32 32) u84 84),Z267,Z267⟩,⟨Z973,Z6206,Z973,Z973⟩,⟨Z1902,Z7225,Z1902,Z1902⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5155 u60 60) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u56 56),Z6506,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7490,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z599,(R (R Z5441 u32 32) u60 60),Z599,Z599⟩,⟨Z1461,Z6796,Z1461,Z1461⟩,⟨Z2336,Z7645,Z2336,Z2336⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4299 u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z5998,Z811,Z811⟩,⟨Z1746,Z6988,Z1746,Z1746⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z297 u69 69),(R Z4964 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z989,Z6278,Z989,Z989⟩,⟨Z1952,Z7295,Z1952,Z1952⟩,Z3324⟩,⟨⟨Z473,(R Z5237 u32 32),Z473,Z473⟩,⟨(R u121 Z1277 121),Z6582,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z7509,Z2204,Z2204⟩,Z3545⟩,⟨⟨(R Z650 u69 69),(R Z5557 u60 60),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1499 u125 125),Z6829,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2427 u63 63),Z7749,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4451 u32 32) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z866,Z6066,Z866,Z866⟩,⟨(R Z1790 u36 36),Z7069,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z334,(R Z5043 u117 117),Z334,Z334⟩,⟨Z1077,Z6354,Z1077,Z1077⟩,⟨Z1974,Z7333,Z1974,Z1974⟩,Z3382⟩,⟨⟨(R u76 Z526 76),(R (R Z5327 u32 32) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1363,Z6674,Z1363,Z1363⟩,⟨Z2236,Z7554,Z2236,Z2236⟩,Z3593⟩,⟨⟨Z686,(R (R Z5621 u32 32) u117 117),Z686,Z686⟩,⟨(R u127 Z1583 127),Z6888,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2507,Z7849,Z2507,Z2507⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4635 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z6138,Z917,Z917⟩,⟨(R u100 Z1858 100),Z7147,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5086 u60 60) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1119,Z6422,Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z7412,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441⟩,⟨⟨(R u76 Z583 76),(R Z5384 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1388,Z6735,Z1388,Z1388⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7592,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3644⟩,⟨⟨(R u7 Z707 7),(R (R Z5745 u60 60) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u128 128),Z6913,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R Z2586 u54 54) u58 58),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4191 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z754,(R (R (R Z5864 u60 60) u115 115) u117 117),Z754,Z754⟩,⟨Z1720,Z6954,Z1720,Z1720⟩,(R u120 (R u100 Z2704 100) 120)⟩,⟨⟨Z284,(R (R Z4919 u60 60) u84 84),Z284,Z284⟩,⟨Z977,Z6222,Z977,Z977⟩,⟨(R (R Z1922 u69 69) u117 117),Z7241,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z3209 126)⟩,⟨⟨Z436,(R (R Z5178 u84 84) u115 115),Z436,Z436⟩,⟨(R u120 Z1223 120),Z6522,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,Z7495,Z2171,Z2171⟩,Z3509⟩,⟨⟨Z625,(R Z5479 u60 60),Z625,Z625⟩,⟨Z1475,Z6802,Z1475,Z1475⟩,⟨(R Z2346 u125 125),Z7674,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R Z4319 u32 32),Z35,Z35⟩,⟨(R u1 Z827 1),Z6014,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1752 100),Z6995,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u120 (R u119 Z2910 119) 120)⟩,⟨⟨(R u7 Z305 7),(R Z4980 u32 32),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z996,Z6302,Z996,Z996⟩,⟨Z1956,Z7302,Z1956,Z1956⟩,Z3351⟩,⟨⟨Z493,(R (R Z5245 u32 32) u60 60),Z493,Z493⟩,⟨Z1302,Z6602,Z1302,Z1302⟩,⟨Z2212,Z7516,Z2212,Z2212⟩,Z3551⟩,⟨⟨Z654,(R (R Z5579 u60 60) u115 115),Z654,Z654⟩,⟨(R u126 Z1541 126),Z6837,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2446 127),Z7759,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4535 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z879,Z6086,Z879,Z879⟩,⟨(R u100 Z1846 100),Z7077,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5052 u60 60) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6370,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z7340,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3388⟩,⟨⟨Z535,(R (R Z5343 u32 32) u90 90),Z535,Z535⟩,⟨Z1370,Z6694,Z1370,Z1370⟩,⟨Z2240,Z7571,Z2240,Z2240⟩,Z3606⟩,⟨⟨Z691,(R (R Z5628 u32 32) u117 117),Z691,Z691⟩,⟨Z1591,Z6892,Z1591,Z1591⟩,(R u57 Z2521 57),Z3808⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4679 u117 117),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z938,Z6154,Z938,Z938⟩,⟨(R u100 Z1862 100),Z7176,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5100 u60 60) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1125,Z6438,Z1125,Z1125⟩,⟨(R u121 Z2115 121),Z7418,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3451⟩,⟨⟨(R u76 Z587 76),(R (R Z5404 u90 90) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1392,Z6751,Z1392,Z1392⟩,⟨Z2310,Z7598,Z2310,Z2310⟩,Z3651⟩,⟨⟨(R u7 Z716 7),(R Z5775 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u128 128),Z6924,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2602,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4239 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z5966,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1735 u36 36),Z6960,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨⟨Z288,(R Z4935 u60 60),Z288,Z288⟩,⟨Z981,Z6242,Z981,Z981⟩,⟨Z1928,Z7272,Z1928,Z1928⟩,(R u127 Z3256 127)⟩,⟨⟨Z457,(R (R Z5195 u32 32) u90 90),Z457,Z457⟩,⟨Z1235,Z6542,Z1235,Z1235⟩,⟨Z2185,Z7499,Z2185,Z2185⟩,Z3521⟩,⟨⟨Z635,(R (R Z5504 u60 60) u117 117),Z635,Z635⟩,⟨Z1484,Z6808,Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z7695,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4403 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z6034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z7025,Z1758,Z1758⟩,(R u120 Z2917 120)⟩,⟨⟨(R u7 Z314 7),(R (R Z4987 u32 32) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,Z6318,Z1046,Z1046⟩,⟨Z1963,Z7309,Z1963,Z1963⟩,Z3357⟩,⟨⟨(R Z515 u12 12),(R Z5283 u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6618,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2223,Z7522,Z2223,Z2223⟩,Z3568⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5608 u32 32),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,Z6870,Z1553,Z1553⟩,⟨(R u48 Z2461 48),Z7792,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4571 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z6106,Z897,Z897⟩,⟨(R u100 Z1850 100),Z7091,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z342 7),(R Z5067 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1104,Z6386,Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z7384,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3415⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5348 u32 32) u90 90) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1375,Z6716,Z1375,Z1375⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z7581,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,Z3613⟩,⟨⟨Z696,(R (R Z5641 u32 32) u60 60),Z696,Z696⟩,⟨(R Z1600 u87 87),Z6896,(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R (R Z2556 u115 115) u117 117),Z3833⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4702 u60 60) u115 115),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z943,Z6174,Z943,Z943⟩,⟨(R u100 Z1866 100),Z7206,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5119 u32 32) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z6462,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),Z7442,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3469⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5413 u60 60) u90 90) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1415 u12 12) u32 32),Z6765,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7616,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3670⟩,⟨⟨(R u7 Z723 7),(R (R Z5784 u60 60) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6928,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2611,(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4271 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),Z5982,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1740 100),Z6972,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨Z293,(R (R Z4948 u90 90) u117 117),Z293,Z293⟩,⟨Z985,Z6258,Z985,Z985⟩,⟨(R (R Z1948 u46 46) u54 54),Z7279,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3318⟩,⟨⟨(R Z462 u12 12),(R (R Z5206 u60 60) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),Z6558,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z7505,Z2189,Z2189⟩,Z3528⟩,⟨⟨Z644,(R (R Z5517 u32 32) u117 117),Z644,Z644⟩,⟨(R Z1495 u125 125),Z6814,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2396 u112 112),Z7728,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4431 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z6050,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z7060,Z1782,Z1782⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z319 71),(R Z5019 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6334,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1969,Z7322,Z1969,Z1969⟩,Z3375⟩,⟨⟨(R u76 Z520 76),(R (R Z5308 u60 60) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1346,Z6642,Z1346,Z1346⟩,⟨Z2230,Z7528,Z2230,Z2230⟩,Z3574⟩,⟨⟨Z682,(R (R Z5613 u32 32) u117 117),Z682,Z682⟩,⟨(R (R Z1576 u32 32) u63 63),Z6884,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7833,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4607 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),Z6122,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1854 100),Z7101,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z5078 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1110,Z6406,Z1110,Z1110⟩,⟨(R u100 Z2069 100),Z7400,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3425⟩,⟨⟨(R u76 Z579 76),(R Z5376 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1381,Z6729,Z1381,Z1381⟩,⟨(R u100 Z2276 100),Z7588,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3635⟩,⟨⟨Z702,(R Z5715 u60 60),Z702,Z702⟩,⟨Z1643,Z6909,Z1643,Z1643⟩,(R (R Z2581 u54 54) u58 58),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z6190,(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u100 Z1870 100),Z7216,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z5138 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),Z6486,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z7481,Z2131,Z2131⟩,Z3488⟩,⟨⟨(R u76 Z595 76),(R Z5433 u32 32),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1439 76),Z6782,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2326,Z7628,Z2326,Z2326⟩,Z3677⟩,⟨⟨(R u71 Z739 71),(R Z5805 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z6939,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2623,(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4170 u84 84) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R Z5833 u60 60) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6947,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2666⟩,⟨⟨Z268,(R Z4910 u84 84),Z268,Z268⟩,⟨Z974,Z6210,Z974,Z974⟩,⟨(R (R Z1919 u69 69) u103 103),Z7231,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5163 u60 60) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6510,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7491,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z609,(R Z5462 u60 60),Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),Z6799,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z7654,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4305 u60 60) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z6002,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z6990,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u120 (R u119 Z2905 119) 120)⟩,⟨⟨(R Z298 u69 69),(R Z4966 u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z990,Z6282,Z990,Z990⟩,⟨Z1953,Z7297,Z1953,Z1953⟩,Z3326⟩,⟨⟨(R u76 Z479 76),(R Z5238 u32 32),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),Z6586,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z7512,Z2207,Z2207⟩,Z3547⟩,⟨⟨(R Z651 u69 69),(R Z5564 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 Z1530 126),Z6832,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2439 127),Z7751,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4462 u32 32) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z875,Z6070,Z875,Z875⟩,⟨(R u100 Z1793 100),Z7072,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z335 7),(R Z5045 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z6358,Z1079,Z1079⟩,⟨Z1975,Z7337,Z1975,Z1975⟩,Z3384⟩,⟨⟨(R u76 Z529 76),(R (R Z5338 u60 60) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1365,Z6678,Z1365,Z1365⟩,⟨Z2237,Z7559,Z2237,Z2237⟩,Z3594⟩,⟨⟨Z687,(R (R Z5623 u32 32) u60 60),Z687,Z687⟩,⟨Z1585,Z6889,Z1585,Z1585⟩,(R u57 Z2509 57),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4642 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z6142,Z924,Z924⟩,⟨(R u100 Z1859 100),Z7158,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z367 71),(R Z5088 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,Z6426,Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z7413,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨(R u76 Z584 76),(R (R Z5386 u90 90) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,Z6737,Z1389,Z1389⟩,⟨(R u76 Z2284 76),Z7593,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3645⟩,⟨⟨(R u7 Z710 7),(R (R Z5748 u60 60) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u128 128),Z6919,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2589,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4203 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,Z5954,Z758,Z758⟩,⟨Z1729,Z6955,Z1729,Z1729⟩,(R u100 Z2706 100)⟩,⟨⟨Z285,(R Z4921 u90 90),Z285,Z285⟩,⟨Z978,Z6226,Z978,Z978⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z7244,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z440,(R (R Z5181 u60 60) u84 84),Z440,Z440⟩,⟨(R u120 Z1224 120),Z6526,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,Z7496,Z2177,Z2177⟩,Z3515⟩,⟨⟨Z628,(R Z5486 u60 60),Z628,Z628⟩,⟨Z1476,Z6803,Z1476,Z1476⟩,⟨(R Z2347 u125 125),Z7675,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4362 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z6018,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z6996,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u120 (R u119 Z2911 119) 120)⟩,⟨⟨(R u7 Z306 7),(R Z4983 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z6306,Z1023,Z1023⟩,⟨Z1957,Z7303,Z1957,Z1957⟩,Z3352⟩,⟨⟨Z509,(R Z5266 u60 60),Z509,Z509⟩,⟨(R (R Z1310 u30 30) u58 58),Z6606,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2217,Z7517,Z2217,Z2217⟩,Z3563⟩,⟨⟨Z657,(R (R Z5582 u60 60) u117 117),Z657,Z657⟩,⟨(R u126 Z1542 126),Z6846,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2449 u103 103) u112 112),Z7766,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4539 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z6090,Z882,Z882⟩,⟨(R u100 Z1847 100),Z7078,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z5060 u32 32) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6374,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z7341,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3390⟩,⟨⟨Z545,(R (R Z5344 u32 32) u90 90),Z545,Z545⟩,⟨Z1372,Z6702,Z1372,Z1372⟩,⟨Z2241,Z7572,Z2241,Z2241⟩,Z3609⟩,⟨⟨Z692,(R (R Z5630 u32 32) u60 60),Z692,Z692⟩,⟨(R u127 Z1592 127),Z6893,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u57 Z2522 57),Z3809⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4686 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z940,Z6158,Z940,Z940⟩,⟨(R u100 Z1863 100),Z7202,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u121 Z3048 121)⟩,⟨⟨Z386,(R (R Z5102 u32 32) u84 84),Z386,Z386⟩,⟨Z1126,Z6442,Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z7420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3454⟩,⟨⟨(R u76 Z588 76),(R (R Z5406 u60 60) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,Z6753,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z7599,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R u7 Z719 7),(R Z5777 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z6925,Z1659,Z1659⟩,Z2607,(R Z3967 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4246 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z5970,Z787,Z787⟩,⟨(R Z1736 u36 36),Z6961,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨⟨Z289,(R (R Z4939 u32 32) u90 90),Z289,Z289⟩,⟨Z982,Z6246,Z982,Z982⟩,⟨Z1931,Z7273,Z1931,Z1931⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨Z459,(R Z5198 u90 90),Z459,Z459⟩,⟨(R u57 Z1239 57),Z6546,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z7501,Z2186,Z2186⟩,Z3522⟩,⟨⟨Z637,(R Z5511 u32 32),Z637,Z637⟩,⟨Z1485,Z6811,Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z7714,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4414 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z6038,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z7032,Z1763,Z1763⟩,(R u120 Z2920 120)⟩,⟨⟨(R u7 Z315 7),(R (R Z4989 u32 32) u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z6322,Z1054,Z1054⟩,⟨Z1965,Z7314,Z1965,Z1965⟩,Z3359⟩,⟨⟨(R Z517 u12 12),(R Z5290 u60 60),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6622,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2224,Z7524,Z2224,Z2224⟩,Z3569⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5609 u32 32),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,Z6876,Z1564,Z1564⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7819,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3782⟩⟩,⟨⟨⟨Z88,(R Z4575 u117 117),Z88,Z88⟩,⟨Z909,Z6110,Z909,Z909⟩,⟨(R u100 Z1851 100),Z7096,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5071 u60 60) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z6390,Z1105,Z1105⟩,⟨Z2030,Z7388,Z2030,Z2030⟩,Z3417⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5350 u32 32) u60 60) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1376,Z6717,Z1376,Z1376⟩,⟨(R u100 Z2270 100),Z7582,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3620⟩,⟨⟨Z699,(R (R (R Z5643 u32 32) u115 115) u117 117),Z699,Z699⟩,⟨Z1637,Z6897,Z1637,Z1637⟩,Z2560,Z3835⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4703 u60 60) u115 115),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z964 u84 84) u87 87),Z6178,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u100 Z1867 100),Z7208,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3117⟩,⟨⟨(R u1 Z398 1),(R (R Z5121 u32 32) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z6466,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z7462,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3470⟩,⟨⟨(R u76 Z592 76),(R Z5418 u32 32),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),Z6767,(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨Z2322,Z7619,Z2322,Z2322⟩,Z3671⟩,⟨⟨(R u7 Z725 7),(R Z5794 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z6933,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2612,(R Z4115 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4290 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z5986,Z798,Z798⟩,⟨(R u100 Z1741 100),Z6976,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R Z294 u69 69),(R (R Z4950 u60 60) u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z986,Z6262,Z986,Z986⟩,⟨(R (R Z1949 u46 46) u54 54),Z7280,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3319⟩,⟨⟨(R Z464 u12 12),(R Z5220 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1250 57),Z6562,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,Z7506,Z2194,Z2194⟩,Z3531⟩,⟨⟨(R Z646 u69 69),(R (R Z5519 u32 32) u60 60),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1496 u125 125),Z6815,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z7742,Z2401,Z2401⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4435 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z6054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u36 36),Z7061,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z320 71),(R Z5025 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6338,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1971,Z7325,Z1971,Z1971⟩,Z3376⟩,⟨⟨(R u76 Z522 76),(R (R Z5314 u32 32) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1347,Z6646,Z1347,Z1347⟩,⟨Z2232,Z7529,Z2232,Z2232⟩,Z3579⟩,⟨⟨Z683,(R (R Z5615 u32 32) u60 60),Z683,Z683⟩,⟨(R (R Z1577 u32 32) u63 63),Z6885,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u48 Z2472 48),Z7838,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4614 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z6126,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1855 100),Z7105,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5079 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1112,Z6410,Z1112,Z1112⟩,⟨(R u120 Z2072 120),Z7401,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3427⟩,⟨⟨(R u76 Z580 76),(R (R Z5377 u90 90) u115 115),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1384,Z6732,Z1384,Z1384⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7589,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3637⟩,⟨⟨Z703,(R Z5723 u60 60),Z703,Z703⟩,⟨Z1644,Z6910,Z1644,Z1644⟩,(R (R Z2582 u54 54) u58 58),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z969 u87 87) u115 115),Z6194,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z1871,Z7217,Z1871,Z1871⟩,Z3121⟩,⟨⟨(R u65 Z421 65),(R (R Z5143 u84 84) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z6494,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z7484,Z2136,Z2136⟩,Z3489⟩,⟨⟨(R u76 Z596 76),(R Z5437 u32 32),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6791,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,Z7630,Z2330,Z2330⟩,Z3679⟩,⟨⟨(R u71 Z740 71),(R (R Z5809 u60 60) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6940,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2629,(R Z4131 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31731 ok31731)
