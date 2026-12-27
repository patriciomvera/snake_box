import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38271 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326235) (lf 747682206847385626) (lf 90117)) (node (lf 2617548835) (lf 126451354222603) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117047) (lf 8043591158634331406380) (lf 140200686117047) (lf 140200686117047)) (node (lf 136904298930391) (lf 1103500669115629636) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 900799099506311300) (lf 3162443) (lf 7305739406784581795878) (lf 900799099506311300)) (node (lf 10920724719606218129416) (lf 117659824472116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125907840344261) (lf 963870383332311094) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 7305658325498614562824) (lf 1859747) (lf 1859747))) (node (node (lf 11879456905) (lf 112159246352395) (lf 11879456905) (lf 11879456905)) (node (lf 26941055115281) (lf 126458065109076) (lf 26941055115281) (lf 26941055115281)) (node (lf 13893198019) (lf 9150593979034708475980) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 6493992581253686394892) (lf 1941677) (lf 1941677))) (node (node (lf 120409073901723) (lf 109960491499560) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 8486511165991677591580) (lf 105015642841255) (lf 105015642841255)) (node (lf 8043744303020015894674) (lf 1103490769484300296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130777) (lf 7231952420594004721684) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1204359) (lf 3408169) (lf 7305658338692754096160) (lf 1204359)) (node (lf 29139809902627) (lf 109961632350236) (lf 29139809902627) (lf 29139809902627)) (node (lf 1581121) (lf 1008900882047959084) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 6051198663690790535176) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 7969822198936891752496) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 125356540198966) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 7896107285733515526202) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 8781478916191355863048) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013756563) (lf 12482723851) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (node (lf 14832738501) (lf 9371972926716181774420) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452495) (lf 7969885229540465754124) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521223397525) (lf 1026919680415924276) (lf 88521223397525) (lf 88521223397525)) (node (lf 66524279136309) (lf 819754091852234792) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307415701) (lf 1103486372243030036) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040497) (lf 7010456384819777716246) (lf 1040497) (lf 1040497)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 1026919682161262724) (lf 13422362664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1597507) (lf 9150539922645040398388) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 6789077433839769534472) (lf 14832738461) (lf 14832738461))) (node (node (lf 253963) (lf 3514795) (lf 7453376419664914595896) (lf 253963)) (node (lf 792728653582860428) (lf 139650460008506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933166964805) (lf 1116994970223247418) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 7010429357724455305228) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 954848892909928580) (lf 14630469643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387139475112869924) (lf 774704900767809564) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1695943) (lf 9150621006130030886998) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 693635712783958036) (lf 2023635) (lf 2023635))) (node (node (lf 2080595991) (lf 954875276826345483) (lf 2080595991) (lf 2080595991)) (node (lf 136352328261812) (lf 954868679756480552) (lf 136352328261812) (lf 136352328261812)) (node (lf 135804250415303) (lf 1103478676735262756) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 7231916392896497319958) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3244351) (lf 7231952429390097743908) (lf 73735)) (node (lf 1035923583015338118) (lf 112161729380396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 7305631303900850290696) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 123158724870216) (lf 11879702699) (lf 11879702699)) (node (lf 1646789) (lf 8265105225299742343240) (lf 1646789) (lf 1646789)) (node (lf 16644866248) (lf 6493947545257412608012) (lf 16644866248) (lf 16644866248))) (node (node (lf 963870385950048390) (lf 17046757502) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638441930775) (lf 7822239228152575868956) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159128375440) (lf 1144037459111051360) (lf 123159128375440) (lf 123159128375440)) (node (lf 7986798647) (lf 7010501419716539875348) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756950164884652048) (lf 1035945568885194763) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956091) (lf 117655261069352) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769431) (lf 134701583679530) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 891795195900248086) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 7231952423892539605018) (lf 155659)) (node (lf 6644097059) (lf 136348770959472) (lf 6644097059) (lf 6644097059)) (node (lf 105015911309471) (lf 8412535047308448284716) (lf 105015911309471) (lf 105015911309471)) (node (lf 136903762026697) (lf 1103512763877933126) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 109960827576452) (lf 3342667) (lf 8781478932684030279718) (lf 109960827576452)) (node (lf 10994466657705893576714) (lf 126455917625396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125908377247941) (lf 8412724203990356328502) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542244) (lf 6789194527430081380360) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1450129) (lf 10470121500) (lf 1450129) (lf 1450129)) (node (lf 62125695639569) (lf 119861129461846) (lf 62125695639569) (lf 62125695639569)) (node (lf 42336231399437) (lf 8265105231896812109908) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7969732107153134878732) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539944263818) (lf 125353386082344) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322663) (lf 9150620974244193681436) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 828743701605318676) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335435) (lf 3195179) (lf 7231952427191074488352) (lf 1335435)) (node (lf 55528894341157) (lf 119857237147676) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592305) (lf 6863008549512073887796) (lf 4362592305) (lf 4362592305)) (node (lf 120960977551514) (lf 6789068426640514777096) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 112710479126669) (lf 3342681) (lf 7305793455477668479024) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 139650191573046) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 98531217821735768226848774) (lf 918836586081779770) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400238163494748198) (lf 7969876220142187741192) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 46732801187861) (lf 12886040640) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 136354475212896) (lf 12282405043) (lf 12282405043)) (node (lf 15906480269) (lf 1144030862041284692) (lf 15906480269) (lf 15906480269)) (node (lf 202317723713584) (lf 6789077440436839301140) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 121506840682637) (lf 100064887177270) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524816023605) (lf 98963563118632) (lf 66524816023605) (lf 66524816023605)) (node (lf 9002984002601856041108) (lf 134700107284500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991329) (lf 6125057705276382412822) (lf 991329) (lf 991329)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 6494019616045590200356) (lf 9463472261)) (node (lf 30239724216359) (lf 14630469672) (lf 30239724216359) (lf 30239724216359)) (node (lf 5570617411) (lf 8265123228703135580212) (lf 5570617411) (lf 5570617411)) (node (lf 53332690001999) (lf 7969669054559328321544) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 81605370723245044590002182) (lf 3457381) (lf 972878680890736696) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 117660629778496) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1477229061188665412) (lf 963875880890449984) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 131407143297191) (lf 7969660049559096819724) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 954862087519248516) (lf 15033524320) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1387139475112755220) (lf 85769423487004) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16040714439) (lf 1008926170815397978) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 6272613642368306118676) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 1035940071326973963) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629402) (lf 1116998268757737512) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135804116066455) (lf 1103490771363348516) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 7231952421693516349462) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122439) (lf 3547567) (lf 7969885242734605287460) (lf 1122439)) (node (lf 26940786663461) (lf 123156845821996) (lf 26940786663461) (lf 26940786663461)) (node (lf 55530505183301) (lf 8412553067204515938358) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 6493992579054663139336) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 136352864600136) (lf 11745452199) (lf 11745452199)) (node (lf 1777865) (lf 9150548940839411433544) (lf 1777865) (lf 1777865)) (node (lf 15906463915) (lf 7305604284502109274124) (lf 15906463915) (lf 15906463915))) (node (node (lf 50031738724379) (lf 1026906483658555403) (lf 50031738724379) (lf 50031738724379)) (node (lf 65425170161703) (lf 9371765730346996776988) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 9372063007504822370404) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 738671709057744916) (lf 16712130775) (lf 16712130775))) (node (node (lf 123705863954589) (lf 119854284357643) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705591) (lf 123152819290152) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526426865737) (lf 1103500667773452336) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 6272613645666841002010) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 7969876230037792391194) (lf 548883)) (node (lf 15235063971) (lf 1144050653250650123) (lf 15235063971) (lf 15235063971)) (node (lf 140200551833775) (lf 7896107278036934131756) (lf 140200551833775) (lf 140200551833775)) (node (lf 1117015867454570708) (lf 5682227753418909384712) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 352267) (lf 3539277) (lf 882796792738512934) (lf 352267)) (node (lf 11611234467) (lf 102266795671606) (lf 11611234467) (lf 11611234467)) (node (lf 7822338331541218279556) (lf 1026920778115612726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676963) (lf 7453277314084833198088) (lf 15906676963) (lf 15906676963))) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 14362214486) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738507) (lf 9371909876321398472788) (lf 14832738507) (lf 14832738507)) (node (lf 69826438291535) (lf 6789167508031340363788) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18143888236565) (lf 136347495235595) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925158) (lf 837764092583575592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531270608053633044) (lf 1103500665357533196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089087) (lf 7969885233938512265236) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3375405) (lf 7969849211738563002400) (lf 1597603)) (node (lf 125906229436579) (lf 10469900316) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389089) (lf 837768494254080052) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853205) (lf 7969660047360073564168) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552966797) (lf 3473755) (lf 7969885249331675054128) (lf 112711552966797)) (node (lf 130304007577771) (lf 116560715481146) (lf 130304007577771) (lf 130304007577771)) (node (lf 127008023044291) (lf 954865383100809274) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007335) (lf 5534689831825006821388) (lf 15504007335) (lf 15504007335))) (node (node (lf 99516339626131) (lf 13690830859) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550856883) (lf 136354743648356) (lf 12550856883) (lf 12550856883)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059))) (node (node (lf 990879889489084556) (lf 1026926274868150283) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11511308769138242404392) (lf 864793387331960872) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 52232775721031) (lf 1103490770423824406) (lf 52232775721031) (lf 52232775721031)) (node (lf 794689) (lf 7969732112650693017622) (lf 794689) (lf 794689)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 7969759141945038684196) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 917544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161584323) (lf 1008905280094470196) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 6125012661583527231496) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1433745) (lf 3408231) (lf 7969885257028256448574) (lf 1433745)) (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (node (lf 110514274869385) (lf 9371954901322555981888) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504023753) (lf 5903633720499123699724) (lf 15504023753) (lf 15504023753))) (node (node (lf 10256777044238822162438) (lf 15436144742) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973625493) (lf 8412490002516081475612) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101173961) (lf 1117012562409291866) (lf 15101173961) (lf 15101173961)) (node (lf 2007253) (lf 7305631310497920057364) (lf 2007253) (lf 2007253))) (node (node (lf 12819112095) (lf 1117004867103031372) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 112157702848552) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 1103483074916057126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 7305766419586253045782) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3162439) (lf 6789167522324991524902) (lf 1122313)) (node (lf 26940786663433) (lf 136350985551916) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926090784102505085681668) (lf 9371810780636921724982) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 7305649318299359805448) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731785) (lf 3449251) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 125358016593996) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 9371927884122838220872) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 6125039685380314759180) (lf 15235375275) (lf 15235375275))) (node (node (lf 85232590831888008332066826) (lf 1116978478823964700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123407757334) (lf 7896161312436369653788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698586323) (lf 1103463281693196296) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 6789149498030877360148) (lf 17114783927) (lf 17114783927))) (node (node (lf 123708011454621) (lf 1144034161448697946) (lf 123708011454621) (lf 123708011454621)) (node (lf 96114251527134608856825886) (lf 1144039658134208552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12691900407449987498068) (lf 1103490772705525816) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227927) (lf 7305631313796454940698) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 6493992592248802672672) (lf 1138821)) (node (lf 12013887651) (lf 98966515908636) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588751548574) (lf 8412679162496524402732) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1794139) (lf 6493884492663606050824) (lf 1794139) (lf 1794139))) (node (node (lf 1400971) (lf 3473749) (lf 6789194546121779052586) (lf 1400971)) (node (lf 6862972516324592599178) (lf 116560447045686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412670172896167501956) (lf 9371981917422762115126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676933) (lf 7305739390291907379208) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 12080734260) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 125358956118106) (lf 97318457409680) (lf 97318457409680)) (node (lf 130305886871749) (lf 1008922872280514644) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 7969786150348663422988) (lf 16040911055) (lf 16040911055))) (node (node (lf 10477894764999764770828) (lf 954857684640038923) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653868811560468630) (lf 1008900880973791272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 1103473178103300116) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204243271870) (lf 5903651740395191353366) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1409359877) (lf 3522861) (lf 7453376406470775062560) (lf 1409359877)) (node (lf 125906229436549) (lf 12080021544) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624272032) (lf 918833287546896436) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305037) (lf 5903633718300100444168) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980976582794) (lf 3211615) (lf 7969849224932702535736) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 125356808634426) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 9150593969139103825978) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 6124985642184786214924) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 14362402902) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (node (lf 6375989319) (lf 9150593984532266614870) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 7010456383720266088468) (lf 2007267) (lf 2007267))) (node (node (lf 2214846491) (lf 918844280247222283) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 981886979388424232) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232641372183) (lf 1103478676466827296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 7231871356900223533078) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 7305703376888051138596) (lf 13221666949)) (node (lf 127005338427555) (lf 100067101294636) (lf 127005338427555) (lf 127005338427555)) (node (lf 15235342531) (lf 1116991671688364084) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 6051252706886319079432) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695883) (lf 3285391) (lf 972885277960503364) (lf 1695883)) (node (lf 7449468971) (lf 112163608428616) (lf 7449468971) (lf 7449468971)) (node (lf 14564270279) (lf 9372062987713613070400) (lf 14564270279) (lf 14564270279)) (node (lf 16644882660) (lf 7969669056758351577100) (lf 16644882660) (lf 16644882660))) (node (node (lf 118209782145171) (lf 1138800) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 8412526031313100505116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159128408264) (lf 1035951067114553440) (lf 123159128408264) (lf 123159128408264)) (node (lf 8121147495) (lf 6125057704176870785044) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1035944469373550603) (lf 1318945) (lf 1318945)) (node (lf 102816283967642) (lf 116555749425192) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287348821) (lf 134701315244070) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326221) (lf 7969876227838769135638) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 7453277330577507614758) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 105565196386356) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289283) (lf 918834387058524214) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 6494001586253917896712) (lf 1892579) (lf 1892579))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 26941189365801) (lf 117661971955796) (lf 26941189365801) (lf 26941189365801)) (node (lf 12175256455500754599946) (lf 8412679180088710447180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757540335786) (lf 7231844329804901122060) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 120407194837147) (lf 100064618266664) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 8043744272225569259548) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 1103478674856214536) (lf 14430134467) (lf 14430134467)) (node (lf 9372063017957162926262) (lf 7969741118750436147220) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1008911880453079196) (lf 123154631360608) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691405471) (lf 1144050653250650152) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622509781) (lf 1103512762938409016) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 6493992588950267789338) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 7231916395095520575514) (lf 155653)) (node (lf 2885984291) (lf 1117019159478976523) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117039) (lf 8264952087519248678956) (lf 140200686117039) (lf 140200686117039)) (node (lf 136903762043081) (lf 134703328510020) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 900799099506311300) (lf 3195211) (lf 7453313359374526644262) (lf 900799099506311300)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 9150548930943806783542) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7453232278088559411208) (lf 1876069) (lf 1876069))) (node (node (lf 1187977) (lf 126452897726475) (lf 1187977) (lf 1187977)) (node (lf 62125695672361) (lf 14227996756) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698504387) (lf 1035940071998275660) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 6789140486433576091660) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868947) (lf 112159514787880) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 1008892085954936860) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 1103500665089097736) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 7305739396888977145876) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1335431) (lf 3457321) (lf 7969741125347505913888) (lf 1335431)) (node (lf 29140078370853) (lf 112160655638556) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356228145) (lf 9150611975841031946284) (lf 35738356228145) (lf 35738356228145)) (node (lf 120410684874907) (lf 6124985639985762959368) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 7231979457584931782704) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 126456051843126) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 9371846811632964010042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 7231979435594699227144) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 12483387450) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 125359358771296) (lf 3691421747) (lf 3691421747)) (node (lf 15906480325) (lf 1035944470044786772) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 972854491634925580) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521223397517) (lf 98963563118603) (lf 88521223397517) (lf 88521223397517)) (node (lf 35737953558569) (lf 864790088797028392) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 1103489670777962516) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040481) (lf 693636812295585814) (lf 1040481) (lf 1040481)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 13690830888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 8265105214304626065460) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 7010438362724686807048) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 385031) (lf 3375461) (lf 7969885253729721565240) (lf 385031)) (node (lf 1062946280693907620) (lf 109964048269376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 40136939708425) (lf 7896107289032050409536) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 7231790286609372577804) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 954862087519248530) (lf 14630871130) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387139475112869908) (lf 810733698323644444) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1958095) (lf 1117010363386036310) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 8781343814799604269076) (lf 2023603) (lf 2023603))) (node (node (lf 4228112411) (lf 981896874993221643) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 963875879145439272) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1103483074781839396) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 7305703369191469744150) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3277119) (lf 7969849213937586257956) (lf 188423)) (node (lf 1035927981061849222) (lf 116559775957036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336097181763) (lf 7822257256844736544822) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101304993) (lf 7969714090555602108424) (lf 15101304993) (lf 15101304993))) (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (node (lf 13490495625) (lf 8412679177889687191624) (lf 13490495625) (lf 13490495625)) (node (lf 16040960227) (lf 6789095450437302304780) (lf 16040960227) (lf 16040960227))) (node (node (lf 963870386419851398) (lf 17046683659) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772698647) (lf 7896026204447548293148) (lf 31339772698647) (lf 31339772698647)) (node (lf 123158994157712) (lf 9372063005305799114848) (lf 123158994157712) (lf 123158994157712)) (node (lf 7986667575) (lf 7231862348601457147924) (lf 7986667575) (lf 7986667575))) (node (node (lf 87046201075363972919820304) (lf 1117010363385823243) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956087) (lf 1117010363385823272) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426882121) (lf 1103483075587145776) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1071939182069006358) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3178785) (lf 7305739400187512029210) (lf 286731)) (node (lf 11208532131) (lf 139647037456496) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 8412553061706957799468) (lf 140200551866551) (lf 140200551866551)) (node (lf 136904298930377) (lf 134704670687320) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1138699) (lf 3440973) (lf 7969849215037097885734) (lf 1138699)) (node (lf 10994520702000933650442) (lf 12080513076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125907840311429) (lf 1008906379606097974) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 7010555456314998652936) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1204243) (lf 1105960) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 123159664394326) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 182524098199564) (lf 8412679184486756958292) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826572574823) (lf 6789149493632830849036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8043618171440365453450) (lf 125353654517800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322647) (lf 1116978477548830748) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531272257522516036) (lf 1103475376589717516) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 7305793440084505690132) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597579) (lf 3244331) (lf 7305739403486046912544) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 123155772080156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953509409) (lf 8264961099116549947444) (lf 35737953509409) (lf 35737953509409)) (node (lf 990912328639266970) (lf 7010429355525432049672) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112711552868493) (lf 3359067) (lf 7969876242132420296752) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 105565599039546) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 98531217821735768159698950) (lf 7896161328929044070458) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012120989734) (lf 7969885227341442498568) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 10182836931262867980292) (lf 13422878792) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550840499) (lf 139653010145376) (lf 12550840499) (lf 12550840499)) (node (lf 121509793800333) (lf 9372062998708729348180) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 7305586274501646270484) (lf 974931) (lf 974931))) (node (node (lf 121506572181645) (lf 1116992771199516683) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279119913) (lf 1144013269854748712) (lf 66524279119913) (lf 66524279119913)) (node (lf 9003002017000365523092) (lf 1103512760522489876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991297) (lf 6272631657866327261206) (lf 991297) (lf 991297)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 6789167521225479897124) (lf 10000343173)) (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (node (lf 6644359235) (lf 8412697181293080428596) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701911) (lf 675614717204676616) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1187979) (lf 3506533) (lf 7305793463174249873470) (lf 1187979)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 981890279399964736) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 666609716973174796) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 1116978477548240924) (lf 101716973740197) (lf 101716973740197)) (node (lf 13893214409) (lf 9150593986731289870426) (lf 13893214409) (lf 13893214409)) (node (lf 1108019663920054450) (lf 6789122476433113088020) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375858207) (lf 112157702848523) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814563866) (lf 963880277192015912) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108004270019068102) (lf 1103500666968145956) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293449) (lf 7305739397988488773654) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3195205) (lf 891802892481642532) (lf 1237127)) (node (lf 31338833174565) (lf 125355869110316) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042054213) (lf 8486340043499488362550) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 6789140484234552836104) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 139651399532616) (lf 12819226795) (lf 12819226795)) (node (lf 14564270217) (lf 9371909869724328706120) (lf 14564270217) (lf 14564270217)) (node (lf 16040878283) (lf 7453178237092054122508) (lf 16040878283) (lf 16040878283))) (node (node (lf 50031738740763) (lf 85769423388683) (lf 50031738740763) (lf 50031738740763)) (node (lf 93694038668630720082395158) (lf 837755300114546716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933395) (lf 1117019159479058534) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 8781388850795878055956) (lf 16712130743) (lf 16712130743))) (node (node (lf 123708011454623) (lf 119856096477274) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705583) (lf 1117015860944044072) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526963769417) (lf 134701986332720) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 6789122479731647971354) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 7969885237237047148570) (lf 548899)) (node (lf 11476983971) (lf 1144050654123114616) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833759) (lf 8265096202707324796972) (lf 140200551833759) (lf 140200551833759)) (node (lf 1117012018962530504) (lf 5903588682303826657288) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 614411) (lf 3375445) (lf 7969885243834116915238) (lf 614411)) (node (lf 12550774955) (lf 105565330604086) (lf 12550774955) (lf 12550774955)) (node (lf 8412634141899923931268) (lf 9371972910223507357750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789637) (lf 7969786148149640167432) (lf 15369789637) (lf 15369789637))) (node (node (lf 10134659219) (lf 11543085067) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 136353804124246) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906480331) (lf 981901274516242516) (lf 15906480331) (lf 15906480331)) (node (lf 110621361578709332299202606) (lf 7453250294686092181516) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143888236557) (lf 139646432772107) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925142) (lf 864785690750451752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531272257522401300) (lf 1103464382010146836) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438225983) (lf 891794096388620308) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 7305793446681575456800) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 136349911810076) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691323553) (lf 8043645206227906461748) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 666607517949919240) (lf 14832853197) (lf 14832853197))) (node (node (lf 6346382602072256233604) (lf 3490139) (lf 891809489551409200) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 117660227125306) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023109831) (lf 8043744288718243676218) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 5682263784414951669772) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 14228185172) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 139653278580836) (lf 12282388643) (lf 12282388643)) (node (lf 5302214727) (lf 9371927891819419615318) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 990878240020267148) (lf 105560632983563) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719541) (lf 918836583665713192) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232775720983) (lf 1103500666028621846) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 738672808569372694) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 6789194542823244169252) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 16643981352) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15235326147) (lf 9150593965840568942644) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424395685918) (lf 6789095448238279049224) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1695889) (lf 3424615) (lf 891817186132803646) (lf 1695889)) (node (lf 7449485359) (lf 12885819456) (lf 7449485359) (lf 7449485359)) (node (lf 14564270279) (lf 1035933474928508992) (lf 14564270279) (lf 14564270279)) (node (lf 16711999689) (lf 6051207673089068548108) (lf 16711999689) (lf 16711999689))) (node (node (lf 10256777044239291965446) (lf 15436177510) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098979476296319140) (lf 774704905331245084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 13758963857) (lf 1026943867859796064) (lf 13758963857) (lf 13758963857)) (node (lf 2007221) (lf 7969714097152671875092) (lf 2007221) (lf 2007221))) (node (node (lf 10671579287) (lf 1144026464867303500) (lf 10671579287) (lf 10671579287)) (node (lf 104466155454634) (lf 1117004865827602472) (lf 104466155454634) (lf 104466155454634)) (node (lf 1108004270018969750) (lf 1103489671985922086) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244301) (lf 7969849206241004863510) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 6789194543922755797030) (lf 40134926016521)) (node (lf 31338833174537) (lf 139649520484396) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 7896107283534492270646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 7453223270889304653832) (lf 1876195) (lf 1876195))) (node (node (lf 3288473609) (lf 3473785) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 126457528238156) (lf 16040583343) (lf 16040583343)) (node (lf 99739700883462732043010058) (lf 9150593976835685220424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 6272613637970259607564) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 85232590957989897410068490) (lf 94567328481320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091763) (lf 8043735265026314502172) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916739) (lf 1103464381204840456) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7010510426915794632724) (lf 16577781975) (lf 16577781975))) (node (node (lf 123708011454609) (lf 1035951066443415563) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251527134608588390430) (lf 126451354222632) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12691900403601495457864) (lf 1103492971728814136) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277079) (lf 7969714100451206758426) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7305649331493499338784) (lf 1204357)) (node (lf 15235113123) (lf 100066027552796) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588751483038) (lf 8265123224305089069100) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 52232909840411) (lf 7305541231908302716936) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1663115) (lf 3490133) (lf 7969786166841337839658) (lf 1663115)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1116992771199991862) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7453313342881852227592) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403111059) (lf 12214919222) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 126458467762266) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 7305739392490930634764) (lf 16040911023) (lf 16040911023))) (node (node (lf 1279039888305635348) (lf 94567329038380) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1515577) (lf 94565516541992) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 1103475377126588436) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114775742) (lf 6051225692985136201750) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 7969885240535582031904) (lf 2483101701)) (node (lf 810742502000967812) (lf 12214255656) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624206496) (lf 7896161325630509187124) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101304989) (lf 6051207670890045292552) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980775231620) (lf 3277151) (lf 7453367412465659838520) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 126456320278586) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466157489772093574) (lf 1026922977138868282) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577781927) (lf 6272559594774731063308) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 14362001419) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 16643981424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449731143) (lf 9150611998930776129622) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 7231817312605183361044) (lf 2007251) (lf 2007251))) (node (node (lf 2214846487) (lf 963880280480464968) (lf 2214846487) (lf 2214846487)) (node (lf 105565532897460) (lf 1035930175722176552) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151174) (lf 1103490771094913056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 7305658333195195957270) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 7453277329477995986980) (lf 13221798021)) (node (lf 127005875298467) (lf 102266124582956) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 1144013269855240244) (lf 14161633475) (lf 14161633475)) (node (lf 6510338081) (lf 6125039683181291503624) (lf 6510338081) (lf 6510338081))) (node (node (lf 1302663) (lf 3309935) (lf 972886377472131142) (lf 1302663)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (node (lf 119310502125705) (lf 8265096218100487585864) (lf 119310502125705) (lf 119310502125705)) (node (lf 15436906696) (lf 6051225687487578062860) (lf 15436906696) (lf 15436906696))) (node (node (lf 118209782210711) (lf 16644104312) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296204436) (lf 810733702350274588) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008919579920498832) (lf 9150621011627589025888) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147479) (lf 6272631656766815633428) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528777233) (lf 116555749425163) (lf 53328528777233) (lf 53328528777233)) (node (lf 855786745484361882) (lf 1117009263874179112) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48934106603593) (lf 1103483075184492586) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 882787996645490710) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152082650513412) (lf 3342663) (lf 7969786164642314584102) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 109963242962996) (lf 31339370061833) (lf 31339370061833)) (node (lf 125907840311491) (lf 954863184077553718) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 6789149491433807593480) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 119860995244116) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893214411) (lf 963882477960216652) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 7305631306099873546252) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 102814874558611) (lf 100059182333963) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 963856089681149980) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 1103483072902791176) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 747678908312502292) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079184) (lf 125351842578443) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117051) (lf 6715425585324827770924) (lf 140200686117051) (lf 140200686117051)) (node (lf 119311441764553) (lf 1103489673596534846) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195163) (lf 6789149501329412243482) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 7305703371390492999706) (lf 286725)) (node (lf 2886000675) (lf 1144040757645852683) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117023) (lf 810742498443296812) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622493385) (lf 1103500669249847366) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 109960357789828) (lf 3244363) (lf 7969822193439333613606) (lf 109960357789828)) (node (lf 32438747504683) (lf 123157382692916) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111478853765) (lf 981884781841825846) (lf 117111478853765) (lf 117111478853765)) (node (lf 55531981545509) (lf 7969741112153366380552) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11879587985) (lf 10470088732) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 136353669906516) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043708269824413548682) (lf 1117004865827897420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 7231862344203410636812) (lf 15906676909) (lf 15906676909))) (node (node (lf 6862900449933387776138) (lf 117656804573224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 9150593952646429409308) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369429) (lf 134699301978120) (lf 48933972369429) (lf 48933972369429)) (node (lf 16711884985) (lf 7453313349478921994260) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1597575) (lf 3522857) (lf 7305676353091263610912) (lf 1597575)) (node (lf 55528357437477) (lf 116558702215196) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356228129) (lf 1116987273641852972) (lf 35738356228129) (lf 35738356228129)) (node (lf 120960977617098) (lf 6272559592575707807752) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 7305766433879904206896) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 12214730806) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 98531217785703672605851654) (lf 8043699252721969889338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 7305766411889671651336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7748434236364146507923) (lf 12886007872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 126458870415456) (lf 3959857203) (lf 3959857203)) (node (lf 13758931085) (lf 9150621005030519259220) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712428351662) (lf 5682272796012252938260) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 86322065875085) (lf 1116991671687872523) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524279136297) (lf 981883680853491752) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406084) (lf 1103490770289606676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040449) (lf 7305631311597431685142) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 7453232293481722200100) (lf 4630683653)) (node (lf 1026919682631049348) (lf 14227767336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5033730115) (lf 963869283820683316) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 7231799291609604079624) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647199) (lf 3391845) (lf 891813887597920312) (lf 647199)) (node (lf 1062946280693907596) (lf 112163071557696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933166964745) (lf 9371846814931498893376) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 7305577262904345001996) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 954862087049461892) (lf 15033491552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363446580124630417428) (lf 864776894657396764) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 13893198023) (lf 1144031961552912470) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 6051252713483388846100) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 1008918473160097803) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 981890277923356712) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415255) (lf 1103486373316771876) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3309887) (lf 7305793448880598712356) (lf 319495)) (node (lf 1035927981531652230) (lf 117659287601196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734143692867) (lf 7896044233139708969014) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101272225) (lf 6125057697579801018376) (lf 15101272225) (lf 15101272225))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (node (lf 14564270277) (lf 8486466154184659615816) (lf 14564270277) (lf 14564270277)) (node (lf 16040960203) (lf 7010456379322219577356) (lf 16040960203) (lf 16040960203))) (node (node (lf 7896026205551422750854) (lf 85771235426332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680295) (lf 8264961085922410414108) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 1117018059967430756) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 7305649324896429572116) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756967207516225552) (lf 1144031961552699403) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823350956079) (lf 1144031961552699432) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332287332425) (lf 1103489672657010736) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 6051252716781923729434) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3211553) (lf 7969822186842263846938) (lf 548875)) (node (lf 11476967587) (lf 139646433361931) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 8043645201829859950636) (lf 140200551866543) (lf 140200551866543)) (node (lf 9150593986187843240136) (lf 1103512765085892696) (lf 9150593986187843240136) (lf 9150593986187843240136))) (node (node (lf 106507) (lf 3457357) (lf 7305793449980110340134) (lf 106507)) (node (lf 11745468587) (lf 136351522422836) (lf 11745468587) (lf 11745468587)) (node (lf 125908377182341) (lf 9150593966940080570422) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 7231916385199915925512) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1543675923) (lf 327691) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 125358687682646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1495237412451287052) (lf 963886876006727764) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856897103) (lf 7305658327697637818380) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 8043618172539877081226) (lf 9060614184) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135801968320663) (lf 1144000075715706908) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531272257522515988) (lf 1103478675124649996) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 7969876226739257507860) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335443) (lf 3260715) (lf 7969822190140798730272) (lf 1335443)) (node (lf 99517413499043) (lf 125354795368476) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362477601) (lf 8412535051706494795828) (lf 4362477601) (lf 4362477601)) (node (lf 120410617757850) (lf 7231790284410349322248) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 95118293049477) (lf 3391835) (lf 882802290296651824) (lf 95118293049477)) (node (lf 97318390292645) (lf 109963645616186) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497987) (lf 8043735281518988918842) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911075) (lf 891787499318853640) (lf 16040911075) (lf 16040911075))) (node (node (lf 10182981046450943836164) (lf 13422362635) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170915) (lf 126459138850916) (lf 12148170915) (lf 12148170915)) (node (lf 130305886822541) (lf 8412697199984778100822) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899))) (node (node (lf 720662262378037388) (lf 102262098051083) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 66524816023593) (lf 1026920777309929512) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002018649834291348) (lf 1103478675795738646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 925793) (lf 6493992586751244533782) (lf 925793) (lf 925793)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 7305676355290286866468) (lf 11074084997)) (node (lf 30239724199971) (lf 15301640232) (lf 30239724199971) (lf 30239724199971)) (node (lf 13356277955) (lf 981883682330198068) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 5903651732698609958920) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1187975) (lf 3539301) (lf 7969876249829001691198) (lf 1187975)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (node (lf 119310502125765) (lf 1008911877164236864) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870067985174806694) (lf 8781316788803793485836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256632915856606773254) (lf 15301640203) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973740181) (lf 1144000075715117084) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101190349) (lf 9371972930014716657754) (lf 15101190349) (lf 15101190349)) (node (lf 2040053) (lf 7010483405318030360596) (lf 2040053) (lf 2040053))) (node (node (lf 10805829787) (lf 112159515082828) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 109958679560232) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 972895731106496662) (lf 134701181026340) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326217) (lf 7969822184643240591382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3227973) (lf 972867685774458916) (lf 1368199)) (node (lf 22542605918217) (lf 126455380754476) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042086981) (lf 837769593765707830) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 7010501413119470108680) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731789) (lf 3375481) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 116561923440716) (lf 16040452267) (lf 16040452267)) (node (lf 1646729) (lf 8265123239698251857992) (lf 1646729) (lf 1646729)) (node (lf 16040878251) (lf 7969687071156861091852) (lf 16040878251) (lf 16040878251))) (node (node (lf 50031738707987) (lf 85771236016156) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855654) (lf 8043645193033766928412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 1144040757645934694) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 6272640663966070390804) (lf 17114783975) (lf 17114783975))) (node (node (lf 106113677893777) (lf 1117012562409111563) (lf 106113677893777) (lf 106113677893777)) (node (lf 96111964126363120197550110) (lf 125351842578472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 103972048137830297584173128) (lf 1103512762401538096) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3162391) (lf 7010483408616565243930) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 972862188216320026) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 10469310492) (lf 12013854883) (lf 12013854883)) (node (lf 7084410014100092207262) (lf 8412670155297269645356) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867454570696) (lf 6051162634893771505672) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 1155211) (lf 3391829) (lf 891803991993270310) (lf 1155211)) (node (lf 12550791339) (lf 109963377180726) (lf 12550791339) (lf 12550791339)) (node (lf 8412670170696942895236) (lf 1035927977370370102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789605) (lf 792708307516522504) (lf 15369789605) (lf 15369789605))) (node (node (lf 10403094675) (lf 12080701492) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 139652339056726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13758980237) (lf 9150566961834990714964) (lf 13758980237) (lf 13758980237)) (node (lf 13503584176538181550126) (lf 7969759128750899150860) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 15944730714125) (lf 864785690750451723) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076626847213796245654) (lf 900814488306286632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 1103469879568367636) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388927) (lf 909808494898135060) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1089541) (lf 3457325) (lf 7969876233336327274528) (lf 1089541)) (node (lf 125906229502117) (lf 139648446742556) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 7896107282434980642868) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853149) (lf 8781316786604770230280) (lf 14832853149) (lf 14832853149))) (node (node (lf 7526974222789667537028) (lf 3539291) (lf 972874282844225584) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 119859250413626) (lf 130303739125925) (lf 130303739125925)) (node (lf 7896134315035445444742) (lf 963872582355566650) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 5903624713299868942348) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 14227767307) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 15435956326) (lf 12282388627) (lf 12282388627)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 6272586620770541846548) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 990879889489035404) (lf 105562445316160) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 136901614297269) (lf 954865381221548072) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106488855) (lf 1103490770692259866) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7010555471708161441828) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 17046683688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624729795) (lf 9150611980239078457396) (lf 13624729795) (lf 13624729795)) (node (lf 105785658223678075989245982) (lf 7010456377123196321800) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1302667) (lf 3457383) (lf 972881979425620030) (lf 1302667)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (node (lf 1646791) (lf 1116998268758130752) (lf 1646791) (lf 1646791)) (node (lf 16711983305) (lf 6272568601973985820684) (lf 16711983305) (lf 16711983305))) (node (node (lf 84023517546408279781031942) (lf 1106032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296319124) (lf 9371720694350722990108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101173905) (lf 9150612004428334268512) (lf 15101173905) (lf 15101173905)) (node (lf 2023543) (lf 720657310548230164) (lf 2023543) (lf 2023543))) (node (node (lf 12819095707) (lf 963886877550231636) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454618) (lf 963886874261880872) (lf 104466155454618) (lf 104466155454618)) (node (lf 1108003719927611542) (lf 1103490771497566246) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260685) (lf 855766398881218582) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061023700435124228) (lf 3227975) (lf 7231916401692590342182) (lf 9740061023700435124228)) (node (lf 31339370061861) (lf 100067638165556) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853827) (lf 9371846809433940754486) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 7969732104954111623176) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288604689) (lf 3539321) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 13691125836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12175202411205714526218) (lf 9371954905720602493000) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 6789122472035066576908) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 87421711769747) (lf 98965106622504) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957927) (lf 954848890426392604) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 1103472077786349576) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 864779649745649808) (lf 123152819290119) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691405495) (lf 136347495825448) (lf 106115691405495) (lf 106115691405495)) (node (lf 12691900407449987498056) (lf 1103500668310323256) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293463) (lf 6125057707475405668378) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 6494001599448057430048) (lf 1335429)) (node (lf 8338730055520019054755) (lf 102265050841116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371810785588483047582) (lf 981879284283686956) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1558297154224275482) (lf 5682263782215928414216) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1155085) (lf 3539285) (lf 7231952435987167510576) (lf 1155085)) (node (lf 26941055131685) (lf 119858981978166) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834058006599) (lf 1144014369366868022) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 7969822176946659196936) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013723795) (lf 12214255627) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 14630649946) (lf 105564995960976) (lf 105564995960976)) (node (lf 121509793849485) (lf 9371954912317672259668) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718415) (lf 7969822179145682452492) (lf 17114718415) (lf 17114718415))) (node (node (lf 1279038238836817932) (lf 1116987273641295883) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953558581) (lf 1116987273641295912) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237829) (lf 1103478675661520916) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114710206) (lf 6125012669280108625942) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 972865486751203360) (lf 4630585349)) (node (lf 1026919682631049378) (lf 12482723880) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 869299194036617376) (lf 8265096207105371308084) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832804045) (lf 6124994647185017716744) (lf 14832804045) (lf 14832804045))) (node (node (lf 385041) (lf 3318163) (lf 7969876246530466807864) (lf 385041)) (node (lf 130304007577741) (lf 12483166266) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489704943750) (lf 1035930176393625658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 6493920523659648335884) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 14362435670) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 17046683760) (lf 1482805) (lf 1482805)) (node (lf 7449862223) (lf 9371972927815693402198) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7305604288900155785236) (lf 2007219) (lf 2007219))) (node (node (lf 4228128799) (lf 981894678989979720) (lf 4228128799) (lf 4228128799)) (node (lf 136351858475188) (lf 102262098051112) (lf 136351858475188) (lf 136351858475188)) (node (lf 119311441748167) (lf 1103473179177041956) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 7969741119849947774998) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7969786163542802956324) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 105564659515436) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235375299) (lf 9372062981116543303732) (lf 15235375299) (lf 15235375299)) (node (lf 6510288929) (lf 6493974564656153624584) (lf 6510288929) (lf 6510288929))) (node (node (lf 1433735) (lf 3441009) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (node (lf 13490512009) (lf 9371900862525073948744) (lf 13490512009) (lf 13490512009)) (node (lf 136354878750920) (lf 6125012663782550487052) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 819742003734659206) (lf 16643981323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 6863008536317934354460) (lf 1499191) (lf 1499191)) (node (lf 113263389507728) (lf 9371981940512506298464) (lf 113263389507728) (lf 113263389507728)) (node (lf 8121147447) (lf 6493992585651732906004) (lf 8121147447) (lf 8121147447))) (node (node (lf 53330676293661) (lf 116557561593940) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 1144030862041055272) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 1103489672254357546) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 7453376400973216923670) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152083120300038) (lf 3408201) (lf 7010591501604692099110) (lf 9740205152083120300038)) (node (lf 10920724719606218145828) (lf 112162266251316) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377182403) (lf 9150539923744552026166) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7010510420318724866056) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187981) (lf 3383707) (lf 1187981) (lf 1187981)) (node (lf 62125695688745) (lf 123159530176596) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758980291) (lf 8412724216084984234060) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 7969714092754625363980) (lf 1941733) (lf 1941733))) (node (node (lf 120407060603027) (lf 102263909990440) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 9150548916650155622428) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 1103486371437723656) (lf 14698569923) (lf 14698569923)) (node (lf 8120901689) (lf 6789194534027151147028) (lf 8120901689) (lf 8120901689))) (node (node (lf 1008911880453062800) (lf 125353654616164) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691372719) (lf 6862999537914772619308) (lf 106115691372719) (lf 106115691372719)) (node (lf 136903762043093) (lf 1103490773108179006) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 7231871359099246788634) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 792718203121172506) (lf 548869)) (node (lf 3422871587) (lf 136347495825419) (lf 3422871587) (lf 3422871587)) (node (lf 105015911309487) (lf 9371756731943835041836) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904298930389) (lf 134703462727750) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 109960827576454) (lf 3293515) (lf 828753597209968678) (lf 109960827576454)) (node (lf 90067113590792198824411146) (lf 125356405981236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907571875973) (lf 9150566945342316298294) (lf 125907571875973) (lf 125907571875973)) (node (lf 195719848542276) (lf 6494019600652427411464) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1319057) (lf 10469212171) (lf 1319057) (lf 1319057)) (node (lf 62126769446953) (lf 139652204838996) (lf 62126769446953) (lf 62126769446953)) (node (lf 1679437) (lf 1144026463994773580) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 7453223273088327909388) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043492070650799079562) (lf 119856096297000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 9371972895929856196636) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734814781461) (lf 1103512759717183496) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 7969822183543728963604) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1204363) (lf 3162411) (lf 7305703374689027883040) (lf 1204363)) (node (lf 55528894308389) (lf 117658213859356) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 1144008871808729132) (lf 35738356162593) (lf 35738356162593)) (node (lf 120960977617050) (lf 6493920521460625080328) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 95118293082253) (lf 3277145) (lf 855780692532379696) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 136351656640566) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 98531217821732469624815622) (lf 8486421110491804434490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219110) (lf 7969849198544423469064) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1220629) (lf 12885426187) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 15033303136) (lf 3959873587) (lf 3959873587)) (node (lf 14832738445) (lf 1117009263874408532) (lf 14832738445) (lf 14832738445)) (node (lf 7584210993) (lf 6051207677487115059220) (lf 7584210993) (lf 7584210993))) (node (node (lf 88521223348365) (lf 100064618741814) (lf 88521223348365) (lf 88521223348365)) (node (lf 35737953542185) (lf 1008905279020367912) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406036) (lf 1103500665894404116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991345) (lf 7969714098252183502870) (lf 991345) (lf 991345)))) (node (node (node (lf 4630814725) (lf 3473717) (lf 7969741127546529169444) (lf 4630814725)) (node (lf 1368103) (lf 14362001448) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 9150548929844295155764) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 7305586267904576503816) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 647215) (lf 3424613) (lf 7969903268128231079992) (lf 647215)) (node (lf 1062944631225090188) (lf 116561118134336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933166948361) (lf 8043735284817523802176) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7822230220957683957892) (lf 15033171979) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387137825643986964) (lf 1026906483658653724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040714443) (lf 8412724223781565628506) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 6125039689778361270292) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 1026932871938015243) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629418) (lf 1026926274868150312) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 118211661586583) (lf 1103489671851704356) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 792716004097916950) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3350935) (lf 882795693226885156) (lf 581639)) (node (lf 8486322024707295297670) (lf 119858310889516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 8264979114614571089974) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844512) (lf 6272631650169745866760) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 7600842271574581133446) (lf 3506547) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 13422690376) (lf 16040468655) (lf 16040468655)) (node (lf 119310502109321) (lf 963880278936961096) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960171) (lf 7231817308207136849932) (lf 16040960171) (lf 16040960171))) (node (node (lf 1269787) (lf 774704900767711243) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 819740901605031964) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1144039658134306916) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 7969732111551181389844) (lf 16712130791) (lf 16712130791))) (node (node (lf 106113677910173) (lf 1035947767908483083) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576148527) (lf 1026943867054456872) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769429) (lf 1103490772168654896) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 6125039693076896153626) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3244321) (lf 855768597904474138) (lf 286739)) (node (lf 12013838499) (lf 139647305891952) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 9150449846254446313516) (lf 140200551866527) (lf 140200551866527)) (node (lf 1008925627905638600) (lf 5460866824533992112136) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 221195) (lf 3490125) (lf 7969876236634862157862) (lf 221195)) (node (lf 102815948431523) (lf 139650057355316) (lf 102815948431523) (lf 102815948431523)) (node (lf 8412670172896167502018) (lf 9371954895824997842998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 195719848296484) (lf 7305703361494888349704) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1812111379) (lf 1138728) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491159056) (lf 126458199326806) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 13758980293) (lf 9150548947436481200212) (lf 13758980293) (lf 13758980293)) (node (lf 62129856897071) (lf 7969741114352389636108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1286173) (lf 9329049640) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 819749693805658152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544182333624451366932) (lf 1103490769752735756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16376496348) (lf 882786897133862932) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1597587) (lf 3309867) (lf 7305766425083811184672) (lf 1597587)) (node (lf 125905692565667) (lf 126454307012636) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389105) (lf 819754095744565300) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 7305577260705321746440) (lf 15101305051) (lf 15101305051))) (node (node (lf 112711552835717) (lf 3440987) (lf 8781532981377116962864) (lf 112711552835717)) (node (lf 97318390292621) (lf 112162668904506) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 8486457139288823463994) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007367) (lf 972852292611670024) (lf 15504007367) (lf 15504007367))) (node (node (lf 10182981059645083369476) (lf 13422911560) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170899) (lf 15301738596) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 981902374027870294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 675621314274443284) (lf 811091) (lf 811091))) (node (node (lf 990879889489084564) (lf 1116994970222805003) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11511056563710617616424) (lf 1144014369366392872) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1761367) (lf 1103489670912180246) (lf 1761367) (lf 1761367)) (node (lf 925761) (lf 7305649325995941199894) (lf 925761) (lf 925761)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 15435874344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 8412724202890844700724) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 6051225685288554807304) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1302673) (lf 3359079) (lf 882809986878046270) (lf 1302673)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (node (lf 13490512069) (lf 9150593972437638709312) (lf 13490512069) (lf 13490512069)) (node (lf 16711999717) (lf 5682272791614206427148) (lf 16711999717) (lf 16711999717))) (node (node (lf 10256777031044682629126) (lf 15301959780) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 6641602571436743295004) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101190345) (lf 9150621008329054142554) (lf 15101190345) (lf 15101190345)) (node (lf 2007269) (lf 7231844334202947633172) (lf 2007269) (lf 2007269))) (node (node (lf 10805829783) (lf 1117004865827602443) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 1144024264971190312) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004270019068054) (lf 1103478676869480486) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178765) (lf 7231979443291280621590) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3342661) (lf 8781623046772594769956) (lf 1630343)) (node (lf 31339370061863) (lf 11543642156) (lf 31339370061863) (lf 31339370061863)) (node (lf 55531042021381) (lf 7379562420672666271798) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024035) (lf 7231862342004387381256) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473613) (lf 3408249) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 117661435084876) (lf 12819226791) (lf 12819226791)) (node (lf 14564270217) (lf 8486484168583169130568) (lf 14564270217) (lf 14564270217)) (node (lf 16040681643) (lf 6051252709085342334988) (lf 16040681643) (lf 16040681643))) (node (node (lf 85231410240267290920763402) (lf 1116978477548142603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104703966975552176150) (lf 9371846795140289593372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 1144050653250650224) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 6494001592850987663380) (lf 17114783959) (lf 17114783959))) (node (node (lf 123705863938193) (lf 1117012563684425818) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251527134608856891422) (lf 1117018059967332392) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 12691792317210438565960) (lf 1103489673193881656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211543) (lf 7231844337501482516506) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 6125057710773940551712) (lf 1106053)) (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588751548590) (lf 954857686519414828) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1117015867454554312) (lf 6272523563778688778248) (lf 1117015867454554312) (lf 1117015867454554312))) (node (node (lf 1269899) (lf 3424597) (lf 972868785286086694) (lf 1269899)) (node (lf 12550758563) (lf 112162400469046) (lf 12550758563) (lf 12550758563)) (node (lf 8412670172895966150788) (lf 9150620988537844842550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 7231952413996934955016) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 12080021515) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 123159932829786) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793849541) (lf 8412724220483030745172) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 6789194529629104635916) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888187405) (lf 918828887084204043) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651826838) (lf 981879282806915112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530389) (lf 1103472078591655956) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114775790) (lf 972858889681436692) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 872488965) (lf 3506477) (lf 882793494203629600) (lf 872488965)) (node (lf 125905692565637) (lf 11543085096) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624272048) (lf 9371846808334429126708) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305045) (lf 5682272789415183171592) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046280383705464964) (lf 3162463) (lf 8781623053369664536624) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 123157785346106) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486430125394151096454) (lf 1008908578629353530) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 14228217940) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 7449731147) (lf 1008923971792142422) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 6789095454835348815892) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 963872580610506792) (lf 136902151184567) (lf 136902151184567)) (node (lf 47834326425623) (lf 1103472079396962336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 6789149499130388987926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7231916400593078714404) (lf 11074183301)) (node (lf 100617059360931) (lf 98967589650476) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161600707) (lf 9371972909123995729972) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 7969687068957837836296) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 3260783) (lf 891820484667686980) (lf 1433739)) (node (lf 4228243499) (lf 139650862661696) (lf 4228243499) (lf 4228243499)) (node (lf 13490512009) (lf 1144019866925006912) (lf 13490512009) (lf 13490512009)) (node (lf 136354878750920) (lf 6493929530858903093260) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 100615985488019) (lf 917515) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 6862999529118679597084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101141137) (lf 9371972933313251541088) (lf 15101141137) (lf 15101141137)) (node (lf 8523817079) (lf 8781370836397368541204) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819095703) (lf 1026937269984591883) (lf 12819095703) (lf 12819095703)) (node (lf 104466155389082) (lf 1008922871206674472) (lf 104466155389082) (lf 104466155389082)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7305793441184017317910) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205138888510980100) (lf 3260743) (lf 7305703377987562766374) (lf 9740205138888510980100)) (node (lf 26940786647049) (lf 102266661453876) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571876035) (lf 8412634131997808754742) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 738665111987978248) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 136353133035596) (lf 1450033) (lf 1450033)) (node (lf 12175256455500821782538) (lf 9372062992111659581512) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723052202) (lf 7010483400919983849484) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 102815008792731) (lf 98965375057960) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957911) (lf 9150539909450900865052) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602707) (lf 1103473177297993736) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7305658332095684329492) (lf 16577650871) (lf 16577650871))) (node (node (lf 1008894837821505680) (lf 123152819290123) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691405487) (lf 139646433361960) (lf 106115691405487) (lf 106115691405487)) (node (lf 12691900407449987481672) (lf 134702523203640) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326231) (lf 6272631660065350516762) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 6789149504627947126816) (lf 1597573)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 8412724198492798189612) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1558295504352788506) (lf 5903624711100845686792) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 42334217805837) (lf 3359063) (lf 7305739412282139934768) (lf 42334217805837)) (node (lf 26941055131661) (lf 123157516910646) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630151028807) (lf 7379562422871689527354) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307497435301) (lf 828737104535552008) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161207443) (lf 12214951990) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 136354072559706) (lf 105564995944592) (lf 105564995944592)) (node (lf 130305886871693) (lf 9150611997831264501844) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718383) (lf 7305793435686459179020) (lf 17114718383) (lf 17114718383))) (node (node (lf 1279039888305586188) (lf 1116987274916986924) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 31339772813353) (lf 1144008871808172072) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237781) (lf 1103483073708097556) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040505) (lf 6493947550754970746902) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 6494001601647080685604) (lf 1409392645)) (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115221553312) (lf 954862084565925940) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832803997) (lf 6493929528659879837704) (lf 14832803997) (lf 14832803997))) (node (node (lf 647185) (lf 3342687) (lf 882806688343162936) (lf 647185)) (node (lf 130303739076749) (lf 136351925076026) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 9371981919621785370682) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 6789068428839538032652) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 810733704834072708) (lf 14630838362) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638579237) (lf 139654620758136) (lf 31339638579237) (lf 31339638579237)) (node (lf 1695947) (lf 1035945569556414550) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 7969687075554907602964) (lf 2023651) (lf 2023651))) (node (node (lf 6375612447) (lf 1117002666804314123) (lf 6375612447) (lf 6375612447)) (node (lf 136352328261814) (lf 900825483422728232) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748119) (lf 1103475378200330276) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 6494019608349008805910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3162431) (lf 792723700679311396) (lf 1105927)) (node (lf 819750800901554310) (lf 109962706092076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8338874188302428700867) (lf 7379535399074901999670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305049) (lf 6789122469836043321352) (lf 15101305049) (lf 15101305049))) (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (node (lf 14564270277) (lf 8043744296414825070664) (lf 14564270277) (lf 14564270277)) (node (lf 16644882632) (lf 6272586616372495335436) (lf 16644882632) (lf 16644882632))) (node (node (lf 963857191810515078) (lf 16644137080) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930791) (lf 7084369465202851627036) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159128408208) (lf 1117015860944175200) (lf 123159128408208) (lf 123159128408208)) (node (lf 7986798679) (lf 6789140490831622602772) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625612834976808796176) (lf 1117009263874179083) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244535) (lf 1008923970718318632) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348809) (lf 1103490771766001706) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 7969885235038023893014) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79174032212100) (lf 3490121) (lf 7231952430489609371686) (lf 79174032212100)) (node (lf 10920724715757726105608) (lf 116560312827956) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 117111747322053) (lf 8486466144289054965814) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859779) (lf 7231871349203642138632) (lf 1859779) (lf 1859779))) (node (node (lf 10805715081) (lf 1105931) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605737) (lf 125358553464916) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698520779) (lf 1008918474234003532) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 720652912501719052) (lf 1941709) (lf 1941709))) (node (node (lf 120409073885339) (lf 109960223064104) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669479) (lf 8412724189696705167388) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569875) (lf 1103489669972656136) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264353848) (lf 7969786154746709934100) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1335331) (lf 1117018059967332363) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 7084360466799689891884) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622509769) (lf 1103490773510832196) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277083) (lf 7969741122048971030554) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p38271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc052524981921f7c3e38078a48f1af425d52458cca15823f2c7e50191490e25f8560a4830a6c18c523f80c2053a91ec0cf2477038418c48fb8fb60322122c24504a1238e47d88e30e6948e6030826d007601d291bc7c7107948d60788271059e2072919c7b103c146660db80cf01c21e4c1f984210639207603091d5117a2074127800f000a46628eac0610f961fd48ea51c3a386094a918c79307e5218e46c8862a34703248d181e4a45f033c070831ca45b0a6c18a521b8222070404883c506ce05bc90d922ba38e1ff2417c8bd105d21b6475886ca453083416252278226462243dc86710f545b68b691f8902b2054064522580a60acc106823a8fbb1f740645223a3e2077a910c20b2371487e03080eb014201dc90ec7c70fa5486e088814c850f0f1414352198ada191430e52178c8a355a8bdc06d22f548560488286a42709f441188f2a423041421a9208908723ec421485791f6215a907c06101e206ec0ef814d238e203a416c8d9105901fe034804b00fd45d6034804b22e94836082831ca417033c18e520985c60c728f2c09501f60ae48f2520785c6097a902c8471047237c4115203819e036c8e8517b85c645ea456c8fb1159480626a855ca3ff18042e747e38fc6032244ac8fb112947f61928342a27f0c941e44827904e44fc18551fb83e210ea8fcc3250681460607c91808fd31fa447c87c4a3db150c07347c181ee1f028c4c06b03ae46228d4c32523d91c4603287e1103603243888254905303248d48828a3ef23dc4135145809a45128fac069020613b404351f38192470c8c2481991d6206203fc10300fd47c640787c791d61f1a8d7c06504e246ba8f7c063019247140aa51ed868245841e4485591fa21528f5c1070cca07ea8f4c0e3083d210e42183408fa323e43e851e78d12463639a918d1185479602980b2a3b30244032820523b20a2440b91e391f220a28f0c4d70101470e8e18818a3bf07c421f51bf80ca476240ac7db11ee1f3a3e0c095009202ca3dfc87b01921f043f247b5902a20743da87bf0f8621e48df51dd8fbe03228dfd1bf00f121d64758874a3b7207445e8878a3b3081412851d7888e16e425551c180c647023ddc06301e609ec06487db0fbe1ed43dd87c30fe2475603a80030299474e0269116a3a3012c03f51cf80c6053289cc04b2271473604d91cb8a7e039a8e4d1c5019147068e080c8a38f23ac3f851c58fe2470e47587dea3831f8489a814c907f1efc41f51bf800e12928c0c095034e46023f6c8f70fd946f6031803b01e246ee03a91838192460c3e151b985de01b41bc825ea36f23643ff51b58996124a8d9c25f06ba05328cad195102946c60e0814ca35f00e403a51ad91ee20523fdc8f90ff521c647b8870a35703243fd91a991f21f728d3c80b03c146960ef80c92347460c4054189812e06228d0c41f05ca10fa8cfc0cf0629467607b807ea337044c0ae47f38fe6236440d5199829a01d48cbc7ed232b23dc3e1519383be04ac8c8c80d231f23e43f4518d91fa23828c5c7bf103946261bd815ca30f0b9407d8318848b207406487bf0fc508f611e801d0489139e2738084831b025c0c65185840a093a0c6c11b031920ee18580c91076460e47b87daa3030144059517f81a2107a8bec06d05de45ee105825e810b01a4042517980da0bbc1058260a2ef007c018823aa203013c880517581fe01fa613c097031910663cf87a7184d105e20c80e1082d45ce3a8847f0c7a16928b0d16110a945c63a885fd0f0d45be10a82170e9502a632080a8a2db23bc8b5c8fb1085459e3a99166a2d31d7c25085baa2cf0ca41aa51658ed61d341db8786a2c744ac019484d91fa21328b0c8fd1081457e2b4858ca2bb0c8c125836c900b201444bc8f1112d22ae45588fd1005456e3b28798a2b3041c21f515791fa22aa472c61d0e6a22bc47888e4913f23f444f5155900a21164788844a2a715b430e40a983da02a40d8456385d60a622acc55901a6158a8a8c5db229f159c2c5514d803600bc248514b841e08341ec514987f60f528a3c069020201fa8a2c06909de02122e9c4550ba5450e357874aa28304fc0168240a27f23dc41d485f91ee217a89ec0d301c607da89dc06f096e1dcc25a513980d203fc040513790ee44d646c87f2a26712dc898c6af0d721d2a897c32b06a544b606c80df006544ae10782110e9544a603785450969449e3c28616a24b01a408384eb0101448e08c8580a2431cfc3a285cea23f3e5c79785b51f2544760e781f6a23703fc88b511981fe01a42738080916f23dc45b41fd822605020fcc1fd019e07e288bc06909da020a88ac7070f1d444e3a687650f0d444637086db0ece1e1a887c0690202020a87fc06921fd443608284350639442e17387248ba7026c2a285048b9b174c3a085cca213198c3c751078b9e17343b99104a1fb026c22790fca20b1504881c06f0996113425b50f98a8243e2880c069020643fe2718080a1fb143c29f8504a1f7150426b84b4a1f3135c2b050f78af215ec3a4873b06a643d611c8231006543ce383873b21e319043c750ef84260a62462c8fb118943b639d870721d718e43c750e98e921d040e981d50725439e2a7855701cd43960918186a1c7438c68c85dd1a6d438e2f085e71a1943862b985750065437e10982e904cd43762ef84a10991) (ReplayFast.packedGroup 6 0x3840fa530f8d6a12da986c0e50ab54c2e082855ca24f1994893530986620f62983c3f901cd4c1615d86f90e8e0844339835504814c0e0a08149022e0d4a980c6790df14bfe2fd856f22e54bf622184a2a5f716bc0af52f98e020b1a94bc1d700d64a5a97bc15f005e12d297ac1e101464bce3e8880ca5e30d8c8d852ef87160e0c3a552ed8ce61be2975c7eb0fa54ba63e487cb102220fc0f287ad061d4b9e8f881e0a51b1f1c3f591c7251a01da972c03700e94b8e19283c6a5c31ec40ef52df8c7a169a96ec785077d4b6e0188240a5b3150425a5233a466077a96bc34b04814b560a787f304a94b4e2a0855a872f03e41cb52d181fa06ac29380b4a59f00c424952cd8d2a08fa965d12b047d4b263c28612a58f1d343c752c58b720552961c881234d4b061798724a57f1624096522b829e48ac0b852bda56a105295dc205235a47dc127828b06ba4ae61e18414a56f152422684b6a56b0bcc3cb524b86f6492a959d10903f54ac629480b6a55f11342678494a55b1a7424a52ab899e23f2954c5270f1d4a9e1e1842108294a963e3807ca54703f429280b6a543113424a529f905e0a2294ec7010589209e048829d0406209a946c12d0bb6053a186c30d0f5e0c2a229c10703ed06a60d4878e88a3114c228874a857f014c15f852d016d495e03a91972361492e8c48163023a0f6420a841705e648fe3b78796a46b2134420521f857e1e3a8f0c04b222d476e0a2863f0361476626e87e0a3af041c2ad51d1903246128e1c7850dbd0e5e2b0928d0ab90e3e1c78743072d46f612991b3a3b612928a0c7c700e91f7e03687de904f0b344134815811a2052122c065048944ce03291c28e230b7438848fd80de44ca3dac0670f6923ee0dd91bc8fff0b5c3ff428781220a1a47cc53d24ad23de29a91d691e3023490f48eb80ae45020a6c1bb029923a603791e091cf01bc8d948df837648fa46dc1bb24692366046924a91ab0b548ec407980c201e203ac06100e901ee030807a80ef018403b407d80c201f2127c065049d029604680a4851302441444171811e05c20b9c08f02e5129e03384a6894b019c25240a1811a028227ac09309e9128e03384a28957019c25544a980ce12a212ac06504a90946032825084a70194129415580c605520a7c063029d0546031815082a7018c0a944f3812613ca27bc09309ed028e04680a28517024414544f9812613e2469c06b23a1231e47888d2914323c445048c191e2231a3dcc8eb0f71229647588a48fd723ac3f5488191ee23ea3d9c8f70f6521a647b888090bb21a442e484b90d2212a41cc869107120964348824901321a440448b3918222ca44dc8c11135223e460888e90ff230443f48079182201a467c8df11a9223646f888c9193237c46447bd91fa1ef245fc8fd119d219e43388be9153219c454486f90ce21ba45ec8bd11b522ee46c88ba914f2364453485391b2214a408c8d910211ede47c87b690d723e4435481391f2204a39ac8e90e69238647387348f7b238439a40158f7a00523dcc7b900291ede3db80148f671ecc00a522381e20184911529b878a070c16b83eca53301840dc80f304e200e40c89222a30b01948c251b18222018c8d8416f837205ba923c541248d481e0369206a2e31da48b845638132158a87dc06f21f543e608190f88a0b026c28240bb812a02ea05bc095016d0d5e3a9835686b31d4c1ac425f80da097a133c06d04cd098e036826284c301b4130426580da099214cc099053143be04c90ee8b4f1d442d344b780de12da0aec06b02b9058e035816282cb01ac0b2408780d2021a05ac095016902ce04a80b28173025405c416180d605820afc06b02bd1a863a786a08b5b1d442d645a98ea216a22d2c7510b4916ae3a885aa810701a404143558ea60d521adc75306b50d4e3a983528f0f1d343c350e5812e43920c3c097030d061604b81848317025c0c544b980de12e225dc06f097512d603784b4a25f1d4c897512988aa44a2887c04d221d474e08191d2a233013c88c50df80da437a94bc2f323d9209e4138288a447488c03a5295839e466e035919a82df023c087819102dd4a4e33f8032a5231bfc3c7528f908e20d646f8834a35f03cc8d7528d8a524422945c06b039e0572944c70705854a1e16880f5084e0c2a3ffc09103860f143ff816ea50b1eb40f252838d3a124a940c021005e12da25ec06f097949fe138927e8fff1ffc145482d8f0a18523ffc82d0ffd219645e8864a4ff03cc40e527d86c62072444c86711111fe647b87f8a4f7023407782a3008202820a6c10d029949e6105927785e249a60369268a4eb04141718318a4e7073c0735271841608fa937c4af0ba120a6414828a8fc301a40268082810301a404040c98fc203228cec04900d24672936c04d223502062ff8080a28f01348a3521b80ca486a8d9c1090a82039a40ac8150149022602780888fe30b9c18e47df80c2032403087df11d61fc48d9526b884e077a934c6b704c1499e43887c2a4cb1fec439524780da135492352638a0e1572930c10901cd470e8e180c8a30b0b548c2525f8212496a92ec873110723e4441525b81320b8407347db80c203243ed88f70f8601e40028244a4b304140fb52578f2619528e2c0c9238a053a92ac0fb24a701b417180e6a4a3034c927c0e5063149361b3881ca497)) (q (ReplayFast.packedGroup 6 0x403449e54618b1a517e1a1945d909622728edc095004e006404b91db03593fde04a8099012e3b6c7fb829f1ff1516e2b8862aa8b351541b38f251f32065c767532581aa4c92a2bc6ad0e95515604a80971fce3ccc0cb8edca8a7025400c809900521e3c9c182c6a8a323243434fe9844a4f9279ac0950132025c76f8fe9032e3cd2a27c0d701960c62806c09b012e3fb62bb862c9e9b00a411f4f39812a025c77bcef71e7127e63d487a713f13bde8068f4d032a3bda79ccf391fd9513604a80971fd63b8c0cb8f36a8971d4c3c7521d806e01dc90e88d8a8931da43c34f399e72065c772500d8322064c7604efd832a3bf278ecf87201a065478e544785d2084c1305445a32e473aa21c2e32875510602a80b6a87f086410d874aa87b024416687e2a877082c13054398212157aa1bc06504021ecaa1ac537088e1a9425554338d4a12a2a18c111238950be0498535110150b607d82af016d50ae0ea942987a20612a13c1d101cd509621a8316a847152425d542185c20c62a0fc5410ab9506617082ad282b083414c5413805e4fec870814099b3504c66c87a10f4a335266ccd6f0f5e3362a09c7a70f3e1eac66b541180d65052997d40901ce025c1ec52b5877e07440fd87690c024ad43c3941128261da495a81d103f607d430083d9012e05ec945932f083a0394a0c85cca83b1bec37f8504a83717d445487cca83307ec0fa863b0e9a1e3c26a94178dfe1572997c40d0f2e17342a1932ea82707440fd86010ed20264175841d0f2e4a5ca09941580de1732a09c76903a207eca0486010b9a0dc62a4879686d70dac3968370a3ff1da48ff541186560eeaa07c61b09e5503602b8144a8171b2413352b583a24ad295fc045257d502604c82eb01cd501e37f86f4a80b16242f747e9898e16243f48076a80704340888eb28fd31fa409654018242309a296c44d00aa14b405b8705092d471603191c4a7ff0a7c1029214a7fb016c01952b5882a4ad420b53fb8cf64fe63ba874aa7ef0c4c38380ab05894fd61668203053a0a229f9c1d30236059224cc545093147260dd91c902a54fc60ea83d105d610529f7c3d10ac54fb615e831f81f602da18bc31f01a20c5a9f5c3f506620f4a9f4c641016206d29f3c2e5083d3ef684283611f794f963358688a7c7159c2ec858ca7c322fc46151e78cd6479a9efc6370b494f762bb8626829304540c241438292006c0a153db85d610729ecc5710b494f5e30393cca7ab03f42af449988aa12da247c48f003e12629e9c2b70f1d4f4607e80b6a79f015428d844f09212816425834094031d1c35046e78dce28143d08a00a79b18c42b885a6a7971cc434353c986560f629e3c895118a1a1c397858aa78b15c42d553c3846a0d629e0c32b06b14efe24485aaa77b1ddc2ea53bb8eee0e4a9dcc483276f15bc2d453b5890616b29d9c56f0b4d4ec61948356a75f122435053ada2c247f29d4c29307b14e8633986f2a73707c421c4f138c6613fc3124a038c6a05fc31349f3811e024c9cc8569115e225c2c649e78cee19d401949c98ae21892373c6e711622234049808d13ce142c4e449e794024e844f986390dfe280a4ecc1ef03d2039a481c13b06b11b9e9d089f3275227644f3939b0c52189439d87410f361e5c0ea82f31206022c049808d01221c74073878f0dce03f4789539b94024e6c3cb86e514071e9c9638a02a75704a40ce49e18dca1e3a4ecd3a113e64ea404780932732187c4ec85650ada27843b785f90b9644142d253a9811e024c317863713ce4e644ec53a785261bd29d2c29307a54e8e19283cca7431eb4500539f81260234285539d87f61e6a9cdc7650f4e280a9ccc5690c3d4e5e032887910ea462c8ee800b04a14e56049853711014e4e04a80f901cd4e4619d938f803608ea979c1df25e60282807c05501693e8e1a8805704813e867d081c1271d3e867d18fa10392403a7d1c1c70386072c7d1538f838a070c7ea538d894a499c03c538b80c616e447b913702a94e263f687cea70f065c050538585a2109c1f653838ea61d3c12053818cf21bca9bfc2d1084e1f8c43283eca6fb03bc284804301494dee0778509008620529bcc63b036942c601e84c3094a499c03b50a9a6ee42c426390a8a6ef130c26290aaa6eb012405a537383a6046c0c253718e0e14ba9b7c76f0f314db605092f303c14dae090832b03094da608090ff809e43fa9b3c1d302b94d960e38367239d4d8e2bb862f0c494d8608a81cd034206129afc23d047e4d761968354a5db1bf4976535b830a06240918624a6b30c649abc0e50ab94d560809334a6a7073c21981faa6a313ac043534f819e0c628e1c4e923854d360848318a5271a0494946c58d7e1b143a55181820a46040d38051057a0ae405a9303269718f43a8878ea69318fc3c753478ee21e5a9a2c55101054d0e22c84570e9520a604882d7078a20a29a0d19504a14cfe3328558a67b0b9499dc42f26514ce62288490a66f150425b533589da021a999c4d309754ac615e92b0a66310cc994532f80de039a996c20124724654127532b86520d4a994c10906394c9e1728318a64b009c0ae532380d6075c0735321805a04fa98fc76f0f354c7603b931ba43a028a98cc6ff0df14c5e38e8796a62b006c88b51a78fda469a984c41b26121072989c2e7063149ce0359272a623) (q (ReplayFast.packedGroup 6 0x4ab2975c08d006e028c3e987cf0f8e471c44080750492473a7f8c19725d53ba67748ff1032a3bea774c19703223ba29dfc56f0c7a4efaa70c4ff0de5537e22384f2a8630704a1854dd81b6008487881869c27384470f8e0f03263872708ce111c2606547264e11832e064470854db84521a3a975c0a325d604b2a6cc013000a4e32a6bc66b0d0d5356319944aa9a71c143c74fa98b6a3ea2858c4432161410e821827720ed532e3b494caa9a3089c4c554cf84d209b4749498b93164f92a66c323044e19ac9f28761231925164a2892b0bbe24e2a65c06f00d615bc2e84e4b80de01ac0348eaf1c9616d475654c980d601bca63c5cd127153163b58786a98714843c754c187f610eaa5fc6350f1d52f64a8892b094224e2a5dc27104da414aa5cc705046a52de5008352a96b25543d68944a96701bc0348e9904e2427aa58c0df019a1582a57c06d00d610041c754ada22e007412f5385837a4e12a55c2cf04891ed63da8250a953074c2e1815ea94f18d40da54a58886130425154a38402528616e8250a93f18fc2d2549d894a031c1284cd38092334a273c04f09cd526e00f8025005600c487085a8a25b44b425b54998a9212daa4bc6790df5525635e943aa927146ca48c44f0a0946960de84252349523e3b88798a91b0b4c07791dca91745bc12f54898c3605ca0aac1c102220552a43c43107a5117622e874aa90b045c00e832d027d520e06680cb089e0164019548185aa0952a3fc1a5029151f60e3815499a703dc04149d383624de408a8c268d7f48fc98f85f9201a199c4e99295070615bc3a885cb0b4a441435f874a99931d643ad875d0f4e1eac6698c8128aa3322669d23f263e51f4200871719a551f691f8717192951ee42588f50efd51e65438a2d02522bfaa3bcf651ece16d4793547580d6057c01380e6a8e701b4130802901cd2396193816911c951c63b68796a8df15bca36c7770e9551ae0258084a8cf11ac2c98899113a2324425868d0e5b1cc41a2472b8e561cb4a3054558ee210043cd544d8aee189424c85d4a68311a4343530183a250222c3c72f0b0e1a327cec1b1035e014405b4f9b911e232a79ac7770b953c96197813506b13bce38380b105893b9623b848700653b3e02a80ba93a3026c04c930092a7243c48f89530136026497689d093df39ec83f84c3210127464e8836093bb13a436d49d184961d8404d809501321c0437c82c70dee19a410f87090d4e234446293e5129d26a604d809925da1b624cfc68913172814466496d812a02643828235058d25269a0807886c3248c48f894906c23954484893d13523954992896d02d2262c4cf87869317009c00c8607028219944c5496d92da18bc4a1499f81b2035c04d80990e7e1d9c3b2946692e31d943cd496d9e6a250a1b0c9491caa247c4b6893d133e25c41b0809b01324bb437f86f90aa219e436b4361a64a035c06a809b012a0264014809713a2027c4af89ef02d227747718ecf04ce0d8433c8ee50df61c5c20f49f988fe15824c5c097012a2774a2a944d06c6262c79249f18db627ae30194489353035c014825e93370c6421f498f8c0251224b6c96d0f4e26a24b6c93d1336263c4b649d38ade27363b785ce931f3e6c7ce8751131e1e3c31b89f8931f1e9ca2d8095012e27ac0b486ff139a027c4c78ee292db266c7cd896d1f3a27e449e93251e6a1e7c4fe946b13e2274c0b48ef2931f0e944c7546b8f4e036406b809b012a00ac04c8029012e27344f5809f02d2277413387170cf2507437b4ef381ae02540148097013e097c4ee49fd8136026497680950056006437f8ef292db266c7cd89f90c7218bc4b649dd9dc63b3c1b18edc92db026c04a802b0032026404b87a712da27744f589cd25da05a404f849713fa11b4773546988da2386470889b0b15519e39286fa9e733d2c79b81931d7d257e3178f34927b24f4a33895e93371e9c4cd4ef38a5e154424a49a19de63ce41e289a0a8cf1e9c4ac54638c0a1692a2cc68925572324423526f86460d0a72ac095012e39528d4c77324dd403631b85f9276540067a281931d6d3e667678edd06ce3b924d0c095012e516479c498b832e3e624bbc977044608a44c5497792ee08944d04f49863210ea79ac09b012e18a2779c0991e6a3bcc0c981951e913bce79a809501323aec0c88ef29f3b1e9c4b64ee1812a026404b8169013e3fdc770829d1dbd3e6e04a809713f2395631d81f1036124f649e83b923b607c44a4c9490f5a256249ec0d70052097c01383b906764c9406c802b003204fc806946312124aac48f945b004e00641dc813f0196445c1cd80d51232248c487894302d224f47cd8e55200246a430381f728a93e6e48780cb0032445c01480971f3a38dc125826d12a63e6c3678240a003032c00c91170736025c72a91a91ffe16cc80051a986ce09b48d44e55812a025c7288e1106ce065c72a84311c994aae2fe874d0ade1da49db92ab0ba1518e484900d28b6009c00c83b9027e035c014825f07364c9448f94631245516e04d80970c62516a806c3b9126e403448f4937921224640948936a01b24dc4848923004e00641dc813f01ae00a412f839b264a4034a31546589aa12daa31c327012e24644a1834302d221047928f3310aa0d9c1e4500d8772026c04b86290c5e2524193839b12320d0c424889b27c6) (ReplayFast.packedGroup 6 0x20b603784bf1b6a37fa3fec06f00d2081c25f806b1b02391c08687fd105a3aac7a08e610376053c8e3880f296a197c84880ed1c35424632f865700d201bc0358e47037636040f081971c3737fc70d4ff1832e3fc281bc091040a1eda7f8c0ed01453d0625f94b100d201bc41686651d55282e33281f6905b01bc03585d7298d1ff6034806f00d6391c4168a0a8fd71fac3fe4e99804a005c31b9242905b01a4037882d0b5e3a647a086071f4d3d0625f92c89d5b065c97a4ea1807e03b47f84a0b9d5a16cc755482d80d201bc4168e98928b1d142d5482d8b5e01a403784bf128a20b4755431b8c2e185431e856f0b55081e06f82071e810826034806f1d3201ac72085b90a72037c06e887b10ce12ac32986a30d4a1e443928ea0840f081c18d84bf0412197c505878e9bff1e3c06f80cd0a521572104c0690042005c3a98751028a35c2103c207063637fca7b865f00de08246d2878e841308243c74fdf86ce236a7ebc7730ba937fe25f8a0b81be0334a0b458f8f0a037c06692e68ad70a8c0524207840e12fc18d8dff09863f5c2dc853901be03342b089390392175c32b86010bf2256c4998a0b11de22542c7856b0ad2053c7eec64f10ce1fda7ebc06b1f923ebe3c28fa792b63e8e3d389549bff12fc7258dff29e13e2e44e884b06913cae30d8f369db31994a584a0b8efe1e7c3d38cc9141537fe25f8025002e0c6c2ce85210921244626284c11d2d0c6e18d84bf004a008400b89110c7218ec31b84911db205046ff4ed98042005c0a0806f00d23b6471784c71f153b6626284c11c59244618d9411097e037c066855b0a4224444a28dff80de01a47188f9109863e32488c31b0f1a12fc06f80cd29e6156a18dc31b040e12fc06f80cd00d6017c0119037255a53dc48884c3098a4bac7958dff1e5a3f147ec80f304e212747d191091f6215747d3803b0a0e14940df90911db137fe1038911097e0c6c81b84c3098a3cac2dc84bf282237fc98593769e5701b46ff908e922340dc25f806f00da244484984c71bfe4232488c207063640dc95694f7097e037c066806f00d6017c01189111b623f7c7958fc3098e03cc13882cf1fae12747d191090aba3ebc7d2850f007606fc7ee8075285e1f0a488c31b206e12fc03789112152379ca784911859e40dc13880f3040e072495694f7282249348df84bf00de381486886670f1e10c449280df019a1574383891112a952ce0798271059e22048e287c3000601d2956d03700de0c6c103941100da01ac95690c31f9a421485085b9261709c44c252ad80de081ca08806d00d613147e59081296646fe2d98984a06f033425f80df0aba37fc81b92909bff392ca78431b897e01bc034831b1bfe38bc6b88e31098253c47164dff863612fc6ff84c3098a538ca788f8c9bff081ca08806f00d63cac7978f908637081ca08806f00d601a418d8dff1d323904a7d8e9c9bff5044037806b1bfe430c7e58f2f8b6624e26ffd41100d613147e6889f8b7224e218dc209063516ee70284c71bfd0c6e25f831b0cce53da18dc78f01be0374066843526161c1c18d4207897e3cbca5a8207113e16ec26184c5255a46faa78c49d0f1d4ab695690d8a37f081c44f91bf0b7553761028244a65b4aac34751bf897e130c26291bf25d7392c70051bf898a130c25f878f093a436286dc2d5237d127606f80cd0939435e136932c8b77227c79782070b7524fe88a831892230c1448845bb897e037c066806f21b6381c26390d7127e16ea44fc207113d4ab601280170b46490e31c8490a19f13047475091859e08041518815014a127c3e9881904a140de03780691b0636042608d7e9fb709a4a554f55853e0a8c7334e4b804a005c3a8874f092924fe01280170a42168c248489f9c9653222ddc78f093b148c2ae4207a96a12fc103865f01be03342ae80691b0a4a42104c021002e1d4c3a88144840f52d479784bf040e130c10487510bf2181c31b85970bae256c49c875b0efe23b444f85bb0ada24fc312878f01be0334289855c8413130c25f80df019a01bc32f8e0712661e3c235855d0e06252a103d4b529ea3cbc25f8025002e081c1048665206d08262d08f54840f01bc036806b0042005c078820721ae431484a8fe10b4206ec0a2814106a2063c921906a840f03c42eb84bf00da01ac02f865f255a17e430385a1127223fc4ad8fdb217e4244250849d0eb616dc3bf88ed040e082416d82cf219e4cf485652ad81be03349568e03217e1e143c792e78aba1c0c37052ad804a005c7aa5243a5ce48e27cac1411f271d3c7c7c70321e13d5624a84910e0653c27a0c0cd24853cbe0378f93097e52c425f94ff09861314a71806d00d6017c7cb8f7b1e5e3e3c332865f1eaa03c4a8085070a46143c9758f951e8214cc22394dd0c3218942798595110a4ab43e392391ed1540606f80cd0ab94bae08881bb01e2141c28785251f2a3b2c299819325d553fe0348e32841306ec06487e31022462c0dd825506ba0efc21081e4840f082410387bca9fb1dfc3de88eca9f716d449c54f990ee21d489a91dd0012053aa7bc4bf296153d632b94b4a9e718f4a78c021002e0514a77c1410ea643c2a76c6e10dbe19c435054eb85b649327d1c69d1f4553a64ad879f12c1539e8b58348a9cb18f49d954e3804a005c3a8874f092a368a956c025002e)))) (q (q (ReplayFast.packedGroup 6 0x23430286070dfa26e438089bf08d2142c44588c1138926fe3d389be938b1a3c11489c493731e9c4ff49978416097a447c837111e142a418c6fd10621bfc4e3483190621bfc4e54831932e20c4816866b0dce1e9c81c86d30dfe26e2816c091011a08a4155902d106540e637f89ce938b1e9c4ce49c386620e424e0c2270d1120c641889978e021bfc4cb4831811e024c046809104520aac4198831108a23048ab86890d1e1cbc398846b0c3e0d1c3d387ad024e1bfc4e189c1138a4f5c4e750338eca40be3038786a05b2304344502b8f5a268a814c401291d409e1718264a04b00b400d8240a037044c00d802f092a53942494ff386ea098a7f0c20b04c53f6e9a193369fb3507437a4fcb81e61ed27e4c443007a09cc1b1807b0f8621c48d684a5018e094a7d7d19700ed3e9621892b49e830cac1ea4f2f8886129a790c0fd01713c7e14e92868f6b53643da4f1b840a520277ec057028d1f5e3eb8efd1fe53bb631b85a69d5b2cbc57a846d16053a5e2758cd29cc3080416d824e9cbf03dc9ba4e4b809607f2722c20d047d39062b886269c3719f40194dff889a4b626ddc3d9083d36d635a94989b1f1a7402d823f056a11943c785210ab120b68218271105935ce07f935096b307048d391b096a303c403a4b4f88364d1c20a4b47823646225a1c6ff0cfe13f43794b4196822d0c5a7822716a12d0e111822516b12d065a08b4704522d0a488c2930585204e39f87390e8a45bc3dfc2e304c112764098816829b023c03385b1038a1efca5240dd82024d42050c087010a034c00f84b480bf1a94a50402380d6017c06e80230142131425f84c3029a3f62050c06b00d212fc6b98e490982391424e80a092031f0c03a48ff834602d206ec0dd00bf3ebc02f48d98ad2162a44fc03f1d5914661008fda804b009400b85190dfa124a415d18b04a11ff60dd80f523890c361ae93f0849b03b497940dda96a0934011830d01b91f5e0cb81911dd9037625f8023098a130c97590d9093a0372186c5b92991093612680230b6a5322126c02300d2504444f8eae8413145c3c742078d321e3a02fc06900d6017c720806d1cf6008c1268e970886081c3fb830d1cbe06eca7b865704123a7a186c02300d224441868e9c840f008c034824d00be12fc4888e9d1db201a402f820700d639040868e5f0376053c2d7806900d6017c7208023127216e474f40dd9d321e3a02fc05f00e6242a02fc20700be008c26184c5097e037c06e80cd00da093485e8def20fe48e48d79061213a0c6415d87b988ca1582126c4bf029b127472580a181be0334a61855c80bf028402f8023098a12fc06f80cd00d605349228fcc829b12fc01184c501be033492280232822227c864405f8f861fb43e282070072008c2628127097e01b4035805f11fe1f5c8168fcd210a1ee40a681bb021a431c2998447049a1eda3ebc4bf1c961274a5a84658cbe1e3a18ac1c90b72053a126c24d110102863e187ed0046130c262820700d642f47e4810d29ee199485f90290b72237a011c31500d601bc0118fcb2186504479790c48047028423280228f73009400b85bb8a1e43f42c7d3cd0921119625f849d1c96037c0668463a212158218ac023061b12fc76c40a180461ff425f80df019a505ca7b866300de1e3c25f8751224e16ea011c7fd040e01bc2c7902b061a409c01180a1057a0c540668017016a01bc6dd84bf01be1e3c31d855a862b028415e806f1b764aa2050c0dd019a0c62011c06f00d63e94086806d204200e425f805f004a005c77d808d01d611943dc87d30142028c14d85070046406c91c82010f8a1edc8c78463025a40cc2c18490804701bc0358fa500da408406e80cd002e008c11d8315076610bc48d8367205d1ee6037806b1f4a04340369021238e4d9499e902e88cb01bc77d80eb00d63e94086806d204200e406e80db019a00840c78ee9030a0f0c3dc902f038e0b6c1b39365249a1fd4136886520360fb4210831505360ab423290248f73008406d818507860374066806f085e50ac812922d08cb01b40379021040a0b54075808d097e017c0128017242a20ac41787c70f721f5c91c88d92036141c231928320650c36103806f00d6163c7d2810d00da40843fe80db004246bc16787c323ee1fb49b2902f08ca063c1868efb1dd250ac0c2902507864ffa186c2070ffa163c0378465031e01b481091af0f9620fc167827101e6033400b80b305360c32232c06f00d63e94086806d204246bc3e187c5231e1f440798039097e017c096812b0b060cf46c7903308ce119405190371df64094912901b286e024c48085152071363e0378025002e1244283852501463bea2c7c06f00d6163c0dd81bf1fc1163e25f80df019a163c2b0482d84da41622c7c7fd040e363c407858f105a1f1c078803900de12fc036806b1b6a3eec6ea810d251a37fc8494db5905a03c409384bf01be03348d792391b6a37fc482855d01ba033403793e90a4a0c648544dff8cbe37fa6dac06f002e008c9c18dc88b1f081c09393790b1e24126c7c6570ffa03c40f0858f81b6063c010806f040e1ff44168ee9030e18bc0cb8f1b097e363c24e8f1f098e163c7904d8f80de363c3c7482d8322063c06d80cd0042005c05a8639105a061c0668017016a145431c8db50e7618926dac0cd002e02d431c84bf1bfd) (ReplayFast.packedGroup 6 0x15e487a5593823e0582ac8c5792941563e1828303178956362bc874aab17463c4395589a2ae1872ac3c5db161556162ef8af8ab0704dc11c8358912f22bc44b88d8aa3b0c8c111951c972f0c1c5cb53db87b24f6c1ea558188ce4542abfc7a918a135466a587ad1aa155f6aab8b28aaf71dbc9ce55798ad21872abbc01d006212429fcc74f0ce24fe2abac47b0d4134762f385e915c1337668e85eb19b90a9e18182a687530ea41d58a3eaae72ca457485e5160955c61d38a52aac7032c06c8560a1df008c4954d09aabe0f4a679ccf321de558c5824cf39a1255c46794d099a12346c2f18cdaaae317742f48ce0aadf2bac3cf8ae899e733cc2ed8d38aadb057c1c7556b8eca4e72628c7a718a155a63a0939caacf0f541eb80992abd559604b809907ad558e2f085eb15b955862b794a0aabf0cdc19c8032aabb025c04a81b2aab72a4c1cf8a3eaab307ec0d854c9a9924e72aabc7ad167555563d887ad15a5554e90c8a9caaa306bc0d980f903f5553e59387af159955363d38b26a32304b48c881e0aa971b542ac55498f42551e3d18b26aa8b07b421d554384460d02aa0c56f0bfa1692a9fc33108160f52a88c33108160f4aa05c56f281546be8d79510aa7b01440594d2d8c8e34b25ccc2291731502e2fe940aaa7700bc00f813eaa731dd433e874aaa6f03ec05955318e8a1d04a98553587420eac5d6553384522e5aa98c25b0d9954be3268d34aa5b1d1c1e9552b8c6215c42d293cd089e54a602c8492aa4f1dcc3a55459a8b20d22203c331080e0f4aa92c6310ae2016c02b85aaaa470cc41ed552191923fa2698c5671a612e4e11482271725547e3d48d56aa3b0e7c1a0551b80b61252a8cc46d278d545e3b4874aaa2b3b14a89c5b91d9554461fd8586a8bf517c2c9527fa4fe232a5cfc227173d543e3b583b7072154362368686aa171d043cd5509908e23249f2550786461d843de550586460d02a81c77507293e6e3b984af0b951a363b287968a1b14347cd868caa03014c05d445d88b611725ccc227173153fe2ee85e71a692dfe3d18b7ea9f735a43d18d54a9ef0cc41fa83d4a9eb1d0431354f380a602d291ac36d246a49baa78c8cb119a212c44d83470e671ccc2c854e381fa02d293fc89b0b253d5e8b5927e9e873d0c7ab81931d9953662bf81830c4d532e11393e4a9931d0c8a4527d825249f2a63c40b0ee21e6aa61cd550bb234eaa5dc46d229d52c619893fa8b0f161c3cd48ab91564e62a54c12913e5201640293e2a9431dbc3a5548d8ece1b32a44c7730d9934b63258d2c9a3334643d687a71a35346668c87a91a4d5206a4087a10f3e349aa40cd290f4e34aa6b0cd611adf1e843d18d189ac334a43d68d1c999f333c6b087a10f3e357a6b0cccf1ac21e9c6b14ccf8f461eb43d48d6e999b33343d787ab0f62357a666cccf0f521e9c6664ccf99aa1eb4667546f805e007c0a25463803e0902a1bc55301cd50ce2bc8032a83b18e496354178ee6172aa05c7690b954ffe3b686710d9945868b092e2a74316449c5c89b11954e1e3b686cca6ef0bb43ce537582d24e629b6c39326cf074c08d8186a6cb23bc8b5889506861ccc2c65353820e15828d7c3fb235d4c2e3b486030b954bce0948a34a5d7539c47752e7a2461d2a968c03306724ad62bd874aa56304a450f48ab91564eaa956c7370f1d4a360e6843aa44b0c4c1644cd7a74645848fc4cd199a21ebc3d8922499a333443d187a11999334666b87ad19a14a1e2359150a5071b3436984b4a4ff0e84937527d909649ba921c48b046e1a826d5cda91b421e4c6d54c5d839a039a62ccc590f421e9c62e522d9aae1e846a952259ac21e9466651c980c64722515c129145546fe1d083ab14753e2e7c58592a35f1bbc3ce5127877a10e262ccc5b0f3e3162877c5e50bce176467450c98bca176456e50c78f3e2a3a623c5e70bb2311a4e9c63b13a5430e076936c9053070c4144fc989863f225acc0f116b1053629c814c913f03b444f50bd84e649f2848c08d2919418607881e0a08707249c55039859e49fa488c701122140de08293528ad701042b5502d84e652ea7f9c065206d3fc60e294889dd71d44a374e918a7650ca739c109283d27f601f9386850f0b5c14348f9839623e247bc06711ed23c601b88f093af18dca3148398c6a20e24e5c2151fe5271e01f8ff0938b0b9c88649bf8c7227f24dcc1cf02bd1afe3b786be9363046ca54499985e2502a4cac11b26cd25a607e92b092cf0cac1e949178dfa4e82409c6b11025244e2fe94ca91230144968488f85d243ba445c6a50f69196e32d81e0907305fc3144831811e02449d141998332255a2c5c58b1ce609c482d458b84d209b47484199922e06644188093011a142c37e8701112220e43d7808d0122265415589b0833306643d689468b0f1d0c1e94199922e20c43c685870cce076408381eb03e2162c4478093011a20c4285889110722024283878d011e024438086fd0172222c093819912d2259c155c2290555222e0478093011a169c2d693cd21ca43f4775458b8a0e245c2c181430e0202e42c58129120d162e049808d01223aec3748ec68b0f26e444785870dfa25322c3c5d71062024c046846d0a1a222c46088970b26162c2c382290e02244a447c8310126023404887010dfa26644eb8229111e0aaa4dcc8310126)) (q (ReplayFast.packedGroup 6 0x418632c81bf20c11fa601c87e8a00f0724962500581fa14fc28a80b5003e14127cfd0051f3e16e480356cd8ce61bd2720c6311c8121f644a887ca1730d9c85c53e3a3fa51749f156cb87ba1e6ab64c0f300f15b1e33c93a6ad8b1d0450156c38a7608048d956c182d24862b5fc0f103be47c403b56bd8e8e1cfc1ca552da74e0a4ca9653a78e024e9a81cc363207158b6058962cabef18d4afb52438e0e490a9d7c703275d15ae077856a9ce7135473949fd81da27f2b5dc62f27b905f631a817ca7b318c49ec56b9822626e235fc6370d7d504e01894129b1f13846c7519985be46629bfc1bd26fd492e0eb924aa60b0ab498252bb85aa4aeaa7cc06329f146ce35291b300bd5ade0dd9010ad6b206c3e48075000a0942a18c08f28615ace189831101cd5ac602c914d02815abe3b2879705e625c2b56c04b01055aae462868ead531db439187988c3b05a430e56a7825247f2b52c05909215a8e1978354ad43041c8f6569f83e65a6ab4ec79b2d37101420180e6a44b029c91256998dea223c3665697ad060c62828c097012a4142b4ac095013614bab49c15907295a4629a861b29bd5a3eb25965aad1b1d043a18124ad171d0c2e740f781ee02dab44c7470e7e0e4ab43c7fb0f891b1e363874aac8707c49bc43e187c22a42b12c48d2c8541be831962520dd5a160e68c26ace706d40d881152819599e02c8144ac730cd4613558d83a206b2ab3c03302f6559aab8c7772b195566ab883a9ace60ea4b1c52b594aa1e8c52550ab8472599a84dc32927f542661e09052a0b711f42b985aaa09f1dcc95a504b812e02641ec4f079e0e416c14f904e9e23426482582a31e21414606580d52ab13c6604d90aa9e2b3c5484d8f190542417278ad051053a0a8c78a50519e120a7c82856258f2641b20bec17d2c4951b62bb946cad070b8417386f4ad030b8414c567f809e0212acbc0cf2b2d59f60e9815ea33f03848cf567b8f3e40d2b3cc32b06a959dea7b84311e820ef29c7c1d5184d4a66016938ea157113c0195035acee2a3a808c10d029d3aa681a908f1d5242ac7c69299202159de1d58a54acdf116c28255f1872a0e440eb815eab2b1d3cb37874f2cb65652850c7490e8e57c274ece9d214209c4842567585de0982b39c3a914f105d60ba81af039e0492b38c5b9286159be194946cacdb0f1451e55d9875a2952698d5d91a623452b35c1790c4d599e87a96552ccd59a63ba964b0e95599e098835498bf0f8462f5665807201da816c44d225939ae22696549a5734ac735902d2081598e111827cacc3088c8fc565f872a597608f874aacb71ddc95a5659826200ca60dc8d91835595e1df8352acab0cb41978032ac8711f4b21564b8666592a951c0552545594e1bb874aaca3038c25b564f8b8a59362df874aac7b15dcb154d2b9a5658f2b25c3350065592674785b91c7d25fe011897eac8f0bc4130564595b6179c57054b380ca52cab21c13b1ac559061ad835906520efa6b1cf2506b20cb40194d2b84ee09a473d4cf782760d6a099c63f21c200cc09985a699bb33dcb208cdc99ef33dc69585e51ac559062f485e719e956161ef8ac0aab7556c58b864d161543268649584ac7f2c843228b14ac7b41cc8168e88ac770cec3a55571951a55c456a5639875a28e21cec39d147158c63b59630ac6f18ec9635635822e04643a556338e021e3ab18c335072158be1d38ad6ac5b19049b8562b8c6a1892633c3250646319ab14c1fb0359589e08e85d09053081441449d393b2039c05389d2ac4b15fc31356238e9e5872b10d1f710154c1e1fb9306ac3f1e9c871561d8e02586e31d878eac33029c18982c4ac2f2b1c56185db1591585657d85dd1611584e58387a1160558463d08b3eac1f583c3d787a51679583e56987a115ad5816b028b04ac1b17a457c55e7804e579ab05c5130f1d582657387a115d5581e67387a119d5581657485db1625580eaed8ad4ac034cb41a055ff873e294aafec63b1f493516664877e8eaf1d5c3ad8d44abf71d5c3ae8c9cabf31dec37055f782fe18aaafac0d1019e1072af9c1a10ccd57c622f955eabdf113425c55ed8f4e1e7c59e4d2f8ad2159c69755eb91de1dfaaf4c7a70f562b4aaf3c019028a5572af2c1ef263d578e3d78ae69f4b07c433341ef8c7618044c7866703de3e92af0cb3f2bbf1e8459d55dd877210e20bbc40f02ee0f52aedc7af167557662b4856d1a1d575e2aa854d01cd54d6a9a8a869a17178468555d58f5a3592ae9c3bd086d57463b9874b1c3719ec70d55cf91261632ae6d5390065572e23c85aaab9300c411f55c78af24feaae2d18d27c9570e9c588d8ab8321a43e755bf877e44baadecb23245b1eb45974d67a45a1e8c3d68d66ab7751742c85589ab1221025cfc229173d56e62358ae6ab6f1e8c59e499f8eca1e1c1cd899eab6b5554aa755b3819222ec3275533844e54ca43fc87f119556c62fe93b2973f2e7c60355af8cd6238aaa0c63f2a81556e323864b16110e76aad839d074e28eaad6c225147156ae12586a6a86f152ca1b55a980621602abcc40d22b60bb44b34897912e55e2ad3c451092556969a184bcab4711b446c95a1a7161a3aacfc76d273956761df8354a8c30c8c2b49460ab3706bc0d88051028956663d78b2691c3159c4705585ab0a2b6aac3d58715c1565e071855aab2b) (q (ReplayFast.packedGroup 6 0x510c16357f3a38a53e4bf8c01109455fbe1ec81d507a50f861f08a92a5e74bcc54757ed949628fc0ee8a14afd704840c257e9944228942ed8a26afcf16242608ada98bf0f8c62f57e597462e4c5e357e3873e2902044c10101115f8600e803109295f7e51f87a514a952f6a5e8e16afbb15bca9357db827618fcaae4a0f8f4e1e7c50757d98ace17742c657d78e065f5a79ec63728951f5e3eb8f3cafaf18f42449694a76b18dc30293b4afab00640148240afa7181477649b58f561e9c4da57d1876610041c957cf85ae4702be6c2a1053e3d72a4bc70721e1400604d8099292d3bc604a80991de20b127f2d0011e613bbe7778fe5032a3d12778c09500320264014870504820b02774c7032ac61204b4a4ee3832a3bc270bcee91dc5385670b97cd1c2a0a7470c57cd853e0a8473457cb81ae03541b084148c5718bc31553c983260782932c5a1092926de4db87af14113a1e04c80972791399e47b92651fe1385e70b8e6705463a1abe4c031005e0cea4a2c63d091225149d757c78132026c976491185262444be2c2c72f8703ec05a578ba25e59e402b978aaf831ea4bdfc7a719155ec63a787532f611f0615787c0af7b451c21f57bb8f5a2ca2bdcca752f6f2a640948a1aaf6b0eac52657b38e9e1d3437052db8f52292a627c10d0392053a60fc74d0ea65562601cd1f044e2f6a5d3cba7189e08946014be780b64b6c24a4b999732307c1118be6af630ae411e57998e620d02421c843109d5e5e43888a2ad431d3c3a887531a2e2f5c1138c3cac2305fca7b49d58e9a2754589874d2f2e175cabe874d16761d344ad96a12c212756bcb85d70ea25e644ea8af90ea21ea43cf8afd2d422c1abccd7990f4e2c42bccc5e92f2e5ec43cf9798af63175c39b873b09aa172abccc5d72f321d44b2296a115d55ebebc18b24af5b499cb6757318a2a03f4b98579f95161e8454749d58ea25e644ea56a18f164c7c91f866705e65e7cb5057ab85264faabd4c66b231b463434357a78f4e2a2a43cc74d199d20ae43c8201059e20aabd2c201059e0942bd1c6570abd5e86292900eaf3f1cdc39d81cf0b9d5e76546822916615e5e093878b0ea21d4cbcb579b8bce2c9abccc7370e7601ac03785d0af2f557449b57959502289c0948af8ac7f16d42d98e06aab7556cb1f8b2aaf271dd41cc5791a9125e3e25786e0af1b1c0433c86f4af170a4c14b823eaf1318f4b7655ab8ec256aabc3d2052cc553260e694c8af0b19e438b86f4a6931d449a45781af021b32bc1d54d2ede2ca2bc0d77f07021d2abbfc2ef29155df638b923eaef71db438b8796aef31b4c2ac52cf803a4b3abbbc05101755dd638b9028aee70cb41a957718c7a12242d2568fad1e00cabb7c7170d195db62bb966eaed7092c193836c9c7307040dc8e38aed3018407982cd01910ce61ec834d06720512bb3c78d036148deb958277246d5d963a886310f1d464608681bb23215bae317863b030d302e3c682c497fb18fcb7540f7809203da5c8cc0b17fa089c5c8576385620c5abadd00d0c6e17e47f5c0590b4930b6bad8c2d032a3faabb0c1150232189abafc63f0b555d661af9758aebb026417696a0aeb7065c6164edd832e064476e575985b6094a445c53b11153fbe2a084ba9ea718f42d64ef9820e199a773cee7032a064477c4ee79dce065c7f74ee39dc63b1262acc551d713cfe96c801f01053cf67648f3f03263d4a77acf3b03263d3a771cf5103263cf262acf3303263d1a616cef503223b8a604c223044a31525fdcbfb185a088c6044bfb844e08945fd575786a210fab95c03b2e555d5601d8076a09b0d444754f55813a3c547aa8e69098a41627aac29f1eaa1314826575384e25ad2ba8d299027d5d3e132826106fe45baba6c02b09255d2e3cf8b32ae931e7c3d38b8cae8f04440a75745ac6a04faba1c11102e15d06a1f8298ae7f07541e8935aae7b06e4b5f573b83765afab9cc21324d15cde9a6843cae6b18dc33342438d3a090ab99d43f0ac548de91b830aae6314fc2ae572f8d621d2ab96c493005e04fab95c27700e95ca62da85eeae4f132c6ff5725806e01dab91cae92e431e9c573571f819e038c2ae571d813e29c2b8dc01b2e35209e75e8eb7104e3aeab8dc02f09255c5e018802f2e2d5c6651987a714615c5e19d8450ae2b0244166829d10755c4e1008250a6a3040c9a857118e0258da850d0a107a55c3e10982e904bd5c36b6f8265023e03840ae567d823659f2b85c04b02895c262a2845509795c1e11e92712e0b0ca41d9805706a95c0e006801304895c0656481dd144d5b3637e96ccadff14f438a56fd8c5e189ab7dc11302c15be61788264adef075c0b156f58a7e1892b79c12924dd090e02d8242ade304ec8b3568b8e925a2a84dc75321355bbe32781710ff622e2b76c6ff258d5bae87085a4add315ec2e856e78766459ab72c3b326554f5628a93d4adc7186c7fd4fcb859e3f2a8e5c1cd012e041c8e54015888a011c00a56e1834a061a924c06124915b7e8b7826292e7026404a82c112e55b7635e9102adb700e4087819101e205c4b438076adb3272c25e95a500620dfc13156d786c609cc8c256d5839216cc80854a58a725292b69c5b5294904be3f7918f025d5b4604c82e901cd5b3e299844709454c7608781b902e14b1626385092639086e14c821b0de5) (ReplayFast.packedGroup 6 0x856079842305a248dc1f6829b053a3aec1e1888e82af1c4c067821503ae073c7608ecb1d6a055c70794ad06fa3afc88b8425003a28fcc3a94551d9a1e4c52a415782ae08540e78eb501e2074c75981d71d821c4c06780e100ea1f0c3e487cb23ee2044429883f075e097cb8781ff04163aec75b8f1f050e490475e43af842a073c75a8ecb03ae3b0438981b706ba056c1be8a471d7e10941d883af03ca28fc19e864b28aa40d20abc21501c2036c06a8d89007600f475b8ec30416098412f8775070a055c9fe4215a4160852204c6bd04c108567588e0f081208523efd4951d6d085675a81d11d823b2c0e68eb301c2085412f987506ba3b348d8853d05be1fd43ef886501e6466210aceb503a23b040e68eb30e260854109966d1d751026707871301e2102476698750416084c75b8ebb007601d43e187cb0fda20fc47d92f91d8123ee0db81d530b6500c0a744099c1e03c438981b7309223ec92b8001000600ec8e08eb705a60b64c348ebd08123aea92bc71311f603c40db925700ea0024a22525780c21c4c0db80f111f6495c8dd8eb305be075476054ad819e0384a5647138e26482e0679334a1db14ec766471381c2383c389943b04ca3adc13b982f1d7a3ac487693288e27383c03081b7019e038435186b70d7a1aec7668ec50a76482c75881d703a6073c7608eb31d963ad416f8793011e03c485887dd0fc63b0c8f188bd0e2661dc12f970f03fe3aec143829b06060c6475e587781b603546c4825b305e0e140ab93fd1d6d482e35b8ecd0d7a3b1429d8e0f30ee482c76558779c1e033c070825f04163adc13b8ebd063a43b670782791d7e09dc75e8435085e43b475a520b9d8a16e476686a3036e0d740a987f710f612a42558073001a00448e082df05a60b647608ebd1d760ffc905587581c249a2c39d13702a559b61ed966ca5f33c7c97c8ebcb0e316c4a528653117621dac37c6370b5546668cc8ebc895316e4254586d89d2491247dc35d2e1e3aec16c809101c2097c1058eb7003a099406791171c1e23ec29d86bd1d8943b670780f11d8206dc07180cf01c201846c4986d06ba265c12f970f04ca3adc00e8031042e085475d86a30d7a1aec35b82770e963b147668ebd0a7660c485887c71d865d5425f84c51d921654248831921da1582c36ce0f01e23b040718d8930d23adc13b82791d7a3afc97c8ecd05be61b476286bd288e5b6475d85af01223b2c29e91c8a5f3033c35b9313288e4be2c36c1b705be14eca8994f923920244c35c00d1d7612ac3519446b0d3383c0788ec101c2265ca4a943b1d8a1dd435b8ecd05be14ec76587990f2616e44b191c8b0cf46c47595865ae563adac31d70f01223aeac30c2ad06311f7e088808f036e03843ef585f86ba097a204d17b08125062c2ed1171c1d616e35b85af00625454c2cc5490979615e0848ebcb0ab075c0b2585185a20b7cc285853859a0b64c28cebd1d9a04242a19252b09f1c1436c543d8d460ba475d82e31d7a0bc47668063059650f445e94ab0e29613621381e4a9571e4c765400f838e018c1b392d523ba47bc40c800f04a94b56004800b25a91f8604882050a3252ac75b82710fc2383a0aac2550fe60552c25cecd309314f4765571384da5c4a5cac2c1053a09dc5ca5847884e220440587e310ca0d741be938525363ac41e18eb3238260140859834b08b06ec0de98439d620e1c760565d823a5972c20c15d1d614a9e166829d246e4a9c90a58278b5e16e4c13583f85de36240168121307e1d2cb2d877304cd60fe01682ef0d820982c1ec1531d6160ee0078250b07301a408080e687df1e441ae83c308163b0421283eeb06f0f0cc1ac18f030960ce0de82d11101469621281bd01220b5c06491a510c6063c94d83ed1d660f0c0c2583181220b5c8ee5195a32a094a92fc2cf05aa3af492f8ebaa1f7115487d582f84f209b475f837d1d714ff622893fcb05b01b46c4972b00ea3adc01a820b007a00cc2288ec2ae730b2c16682cf05a63aec75c97391d9960ae21581e4b053084c10592f8b04f059475858258a723b2ac11d1d31d6d60861e1841eb03f03fc99a581d932e3ada905c2e92415537604894dca17b5ad440890bd03be3ac40c7890106be3b04c0e8091011e3aec759811b2855607644082450f8600145a8581b8122024c75d8ec70a7e5022480c253226646b40008900b03309a41388eb723a6383ac0bc1cb1d952526000800b129149369268eb0b02b09dc75b581382363accc08c1c51d95603e0df8ecaa75b1a94221853b095544fe9d6913eb01b0ae495154578d66515ac05c6d12c8b1c14a765573899e36d268ec0a7036917aeab996451a3a17ac57e580986a6459c79cc057028130b66168f38ab0b0f84ac28ad687c30f8455458078cd61aa2c02c0f103bd3b5e7188f6704ee3dfa769ced305420a7476b4ed39da60a7c7d65803a5e62c1ac00c5c90e955ffe3bb85ce942f298c50b812914ad59ae31a966aaffb0f1414557fb803e12dabe7c0912f9d5fe62da89d4afef016c24b521d81d648720a3c051028d5a8602c8146ac7f28e45228129142936c64ea8c038e9a1d443a98c031b6217642f08c409b63300c3a687532fee5a82601c74f0e9a300cb5085dd1aaa089c5f54c038e9e1d343a885d90bc2300a6d2cdb11c0a3694b1f89d4afef177462957f5a88e))))) (q (q (q (ReplayFast.packedGroup 6 0xd96139933d1d7d076e08d8eb3302214fc08d8eb3011e031c29881251d7201943f2888903b63b1c298808f018e01943f28889122e0d9430d8eca86cb14c4017801b09f213dc22384450a0e3b148da8ec283b714c42a485471d8a3b2c763861b088e13e20e1c1db023e04746c4945703b6095408d8eb3011e031c0e181251d720194017811d023e11243f2888906ca46dc0858d891d96112c763861b1fe20f1475d86ed0e9613e42238ec50b926162225ceb300ca1bbc4148eba8893362476585390a6a3b147638369b0b21bacc00436583b6095408d8eb30386049475c8065011e047c08e80c7005e03247658d890a723b1436284d529310956010802702ae03a48f641db82363acc0e181251d72031c0858021004e055c766825501d2039c2a08ec51d961a943c981db11ae5bfa0edcecb0a7e3b1c30d80bf236e22ec0b88651031e195c0ed913d1d690956766811b1d66070c0928eb900ca023c063899930921f8c06491dd231622ec43a965b0b5e23e476286a5275a3a442558ec3097e004c225844904aa0d7c1b483652cfe3afc3de8e0f11da13143bf8ec90f0a2cda47cc5af02363acc0178021004e055c76588f90c32186c7639337286e174ab2dc11b1d66023c06381c3024a3ae403298490fc622f40178ecb2cb61a94a988ec4acb71e4c06396fe9333055c4cc87730eea058a4ccc11f023a362433c874a824b047c08e8d8930a20e343a5867902491b2e36186cb0e951b1e6c4815702c61dccb9740c7818e1b1c7664125805a0982063d7fd059600b438482df05b20b4c7608ebb1d7a031c12f826127021c04bb183f50531031ebfe82cb005a097c16c8ebb0de20b4c75e82df1d82049476297fd018e02f4165802d1b120cd41c4874b0afe0984351899926aa383a4ccd0b121fa3b0a092d7fd1b1204947638999307e3b324ccc02f005a266436486eb066a596ac1fc0270596055c16982d591ce3af2092d7fd059600b42789853066a616c760838705aa049476682d91d76158c380938104c1049601786c930b215ecc1f8124b0b70cd4bfe802f1b120b7c16b8ecd1d761b24376965bacb6616216ad8532ffa0e1c19a802f004e055c16a85411d760f4426a81250af612d2c29d7fd05966146016825eb05f3fc476346c7affa0b2c01692688d831b0436357fd80423ae492fc2dd1d9a055c2a1925e85ab614c16a8eb8ace31a341df566d82ae057aa9cc15f1d6154c626a92d8a9f30ccca98953882ab0b742dc86a502a952b629d85371d8a3b1c04d88e6a4471e4475a81bb06ba03a40658ebd05e2055c9118ebf06f23b04c28842707e6218435b87c7284b50ecc32522383760d74178815704f610ac8ea886507de48548e791350f925cac75b86b7287548560dd810b0006500cc1a92229fe7605c76042878f8621c43e284bf267a13542708ec11d8a3b0c16d84430e263aec1028ff302160a1c1738ecd0a761a9425242878e263aec99e8ec10f9220443e191f702ae4ca49a6910d08420a6c75a9215050e06f41e18eb3306a077a389c2e10e254be613896c8a5670b9c8f65211888614ec26086a3094a21ec3e6803d24823ad49088eb92472606475e5211807a110c29d84c10d46129443d87cd24223af492bc0f300ed4846260803d2482484475a524181e201da91cd81f1c1e04240ab8d891d7248e4139826d1d7e3adca12843505764aca91cc7091d721a8cc0f8e0f24723afc886942505c25e3291cc4c50a7648e4bac94a321b63b0475b8ebb05ca1c4a91cc81f235a21ec3e184a5000e01ea91bcebb03fe482e16c8288a333511c75c4fdfa9f2128a429c103010d1ee635e8eb88e23440c7614425807a3b0a1d7c53910a63b120abc1572416383a0abc1571d7201940db83af1d8207440eb81d51d6a3ac475994031d9603c404784250e223b1442987b9226a4bc446f8ebf0b5e4cf46ff8ebd1d860b3c1388faf807a46ea3dcc3af1d823b2c0eb8eb103aa500c0e88eb501e210943888ec510a63acc04781571d7201940db87c924723adc3dc80c890a714f429a8ecd11f63b1a3dcc1571d72038416a82cf10a51c461d78ec103aa3acc04781d11d6a03c476581d71d62500c0ab8eb9036e038429c85b9062a52ccb3891351d7a0b543e48ebb24721c4c75b4425897e138426a8ec31d8a00f47d78314875f055c75c81b701c6033c07082db075e3ac40e981cf1d663b2c75a808f01e2109475e87b91fbe202c3884fdf82ae3ae403281b7285e2204763853d0a723b347628e6189aa23ee22a8db48f7310849944425875e3ac40e78eb501e23b2c0ab8eb9036e038c0678271084e1094388c1e50cae19642b084e91d9110961d78eb1039e3ad407881d31d66023c76581571d720b6c03281b7101a202c8f188813092109476643af82ae3ae41b382db036e038c06780e11b121c441d781531d6a03c47ef8ecb21ae3af42d985b91d6e4d347648ec50576134c3dc471182ae3ae41b382db036e038c07087f5226a21948c588fb04da09c41398eb71d7a3afc9a69329221a0ab42108eb51d760fcc0788091040a3c6c3c887110d46442c76648fb82ae3ae41b381b701c253ac730918501e63adc429cebb1d7a1c4e156934c884b02fc06381571d7206dc29a8ec7249a074c75986ef1d760814bfe43ed81ea03cc75a981f1c1d0ec6079972a875f073c0e698671d61) (ReplayFast.packedGroup 6 0x383c21a80f11d6905ce76086b10d6e05cc0a88ec51d9a0b5629d82d487e3054476282d580263ac404781c10216031ca8991ee82e705447628ecd0a76004c75881c1011e018c063810b005e00b41ae83691d7a0fb412f970f0fba039475d87fb078a05cc30c8fd882a3004c75883db00263ac40a885191d720d9c760849f1c1e112c1f886a3018e009c0ab865105aa004c758849f1c1e112c1f886a3018e042c01783ed04e21b142a496b5226a053c2d784b5097e25243ed46c5818e112c1f886a3093e383c0098eb102a20d9c760865107e21ae4357815106ba00bc00d8021004e00b40ab8d892a624b4491f841e8ca30b941758ebd1d760fb413894dc8a331af41f8449f89ba006c042444b893e112c760449f87e205440098eb106ce3ae4364984a8897112c70785310042009c0ab810301ce0bccc25444b88960fc40a880131d621af475c836704e23b041b28ebc8897112c05f80c50a620fc435180131d62031c085802f00fa12fc25a85af029e44d4b5a87b8889700bc298810b018a004c75887c30fda053c2d784d50969109676094091d750fc601782458a8251920a8c541003613540a880851c1d05461228ebd07da00bc26a84b70d4612d40638151226a5d4c3dc42458042009c0ab824502124accc2543db83923b2a0a8c0131d62042c2d78150848b004c758810b005e091417182e505c23ae47608ebb09aa12d425b85af0d4651f41c5c7f31e3509160098eb1018e042c0178021004e055c6c480e7307203a40828e0f1d6a06ec8e791c1226a023c00087c91d6601dc090812304890da6171802d30bd04961ae82628027031c085802f1b12046c08e811f1d66023c092981300263b3417382f305da0bc475e8ec11d763ae41f683c500ca26641c58ec51d960da47638ff10a6a46aa1c5c12500263b341788eb905da3aec06382e71d7a019408d8eb305e63b041e283ed3026023c085838b02e646dcc1280c88717006c09280d100263b341788eb905ce3af41ed82ed1d760e2c10280c704a2445c707806507da604c08d8eb3011e18641f887c50fba14cc24f8ec725f243f421243f1824a004c76682f302360bb47598ec11d760f1417883f087b709c4c2e438b824a004c76682f11d72046c75982f31d820bb475d83c5040a031c1c588168027604c092811b1d66023c08f811d018e36240098ebd05ca0b841718ec11d763ae4225881707b61a8c78d935506be383c75f851922623b1228cceb900ca055c29d87dd01e23ad421a923923d63b221edc12500263af41718eb902363acc1728ec105c23aec1e2811d07b6146476286a51575146609280e5005e5192225c11b1d6604940098ebd05ca3b041708ebb078a0b8c1f8ceb9040a031c1c5d1e30515004e09280e5023e0474017802d1b12004c75c838b1d8a1b2c25e815904c50e2e08d8eb3024a004c75c82ef1d820ba475d83c530260fb404780c70716383c030853b0192218c2258ebf084652ac1f8444b823a047c016837d0d8e098a1c5c12501a24c52009d81907da604c09280e502363acc047802f1d9614f40098e0f03b63b141c586a309ba12da1c5c1db1d8a0fb4068851923b23ada0edc3ed0d4a1464c114013b026019408d8eb3011e031c8ee88750fc6462c0ab81db1d8a1a9402f913300260d7425585af02c5076ec09811b1d66023c063812501ca047c08e802f1b12076c122c4bf11f9076e3ed92490d4600f43884125804e00840ab81db01ce04940e1c1071d6904961c58ecd3092046c75981b903b6070c762802f024a1a8ca324125824a3ae406380270042055c0ed80e701d2070c76286511d8e112c08f811d005e3624a6e8ebb0de21d2c2e486b90979070e1c58ecd0896009c010815703b6039c07481c31d82049475c806502363acc04780c702161a9429d81071d6a06e406487e322664e5c12291b7117a3b2c1ae801309561c543268791304205ca328c38b1d9a009c010815703b6039c07481251d72019408d8eb3011e031c29b86510f221b1476286a5020e3ad40dc87e3117a1c52362c65103b6047c08e802f1b121b1425e876d22851b16328879107163b3429b80270042055c0ed80e701d2049475c806502363acc04780c70b5e3b2c0e2861b019222ec32a465187163b3429b80270042055c0ed80e701d2070c76081251d72019408d8eb3011e031c085865102b2107c76583c3038a46ac7f846518ca23b141c58ecd0a6e112c013802102ae076c07380e903863b040928eb902363acc063810b005e12f435188288ca30e2c76681251d721a9446b438b8ca2076c3928d8902ae046c08e811f03863b041c58ec70ca21a8c36288d71d890e2e37586ef07161d2a46bc44b004e00840ab81db01ce03a40e18ec1024a3ae408d8eb3018e042c29988299d96019404781c5226603241ae91b7083e0f0c7f84651804e00840ab81db01ce03a40e18ec1024a3ae4032811b1d66023c08f811d018e00bc6c487910f2a1d2c76581c50dd63b1c29a861b01921f9445d88890caa16bc33c84f930b2111c762462d89aa23f2225c0270042055c0ed80e7024a3ae4224d81930ad0e2e3ca838b1b75076e0ed81c31d82049475c811b1d66047c0ab82551d9a150429f8ec51d9618b476386a50c36112470780f301e23af475a843323d63b24262923919de153c81b4449b03e3ad407a93551d79)) (q (ReplayFast.packedGroup 6 0x3ae43648ebb0e22603c1f7c2cf04f610ac1f683ef1d8600f49748b5087df0b3c1f6835d21ae3adc106827b00c210ac009805b1e3200cc763844d01263b14299890110761f8c351829b10ca1c941f782988e233af475f8eb51c1e3ae43658eb10026055c0ae46c9850e3af475f8069020e3ad40818e0f0a860e2c75c86cb1d620b3c13d806107da1b22365c36311b51b26048801302ae0574765835d024206fc8f946c79f9619560908eca87173af413d8eb5085603441f686b728761c9475b972b104e1f0c86f885f06ba61149118215308501a675f8ebd0a86055c1c58ec90d8a01a407380991d76195475c86b70e4a444c36340699d9201a40378e0f1d8a131449546559d7e09bc76486c507da150c36491ad0caa1f0c2158eb50ca3607c32846c99d7e436c8c286a306be0d8c3928ec11d62444c99186c7af8e1b5a32ac26f059e0fb432a46c587da0b2c17982ed05e23b0475d8eb906be108c13791850cab20648d6883d0f860c2c14e8eb723a61946707807d098e13147618ec507e31134ab9438b8a8615842ae8ebd07da055c3328ecb1d6a04840df85191d720194137838b0d4615241f882f305da3b0475d835f23a260c21f8c3f101cd1526034806b1c1e40e4758451982ae112e17886b728e50e2e21583ed02ae0194167826f0fc242f475d8e0f01320bb403480e6850f150c6c4810905ce0e2c143841d8aba1024084893e850f1ad476286b71d724d5470786a3097e1384761803d083a3afc4e2933d1d6a3b04078924105b61f0c14391ad2e263ada20ec03d0886055c1398fc900f63ac43e1806b10e2031c02f84a487170b9c084854302ae3624a398eb907163afc4e2933d1d6a3b0418c81bd05b61c043c78409097e13b42708e0f1d8603c401e8077050e3adc163826d24b601ac92644098aba18e42b0438b8a8604246c4838b09d215742b086ff08c90fc6be389bf0c0e1b5a1c5c39b0a86442c764911307161df44ad438b8736150c885911302ae26a4063436986ba0e1c9948ec1084248c212ac01302ae4bea0edc2e303b63b1413086a302ae1adc76694ad216203c49988eb483b70b8c20441738e020b220aacc271d6505460df942e824314e476284d5075d031e08492b280bf004c01480190056026c76385331d8a1ad426a912c8027054476298251d9600b40aa8eb903b60bbcc2f81551d72076c17780131d6207240a88ec50b72017c75981230242031c085802d1b12401c3fb887b02e647bc0488093001a3aec76384ab0d46099c37883890e9505ce016817283b7055475c802d1d8209540ed83ed1d7a0b8c0b9c1730d4609820edcec106d20544762810b00263ac412a90070fee21ec8e381551d7207242dc805f1d66048403180c7005a47bcc18800d1d7612ac17486a303b6099c766839327761dc43c989e486d30544762810b00263ac412a90070fee21ec8e381551d7207242dc8063018e0da48f7983130d50da602f8eb3024636241f68ebd05c65d3c351817284ab055475c83691d7a0fb41ae80131d6207240168263287a097a0aac0131d6205541b3838b1d8105561f88ebd02a23b140aa8ecd0d4a09540098eb1039216e4063810b02e64b548f7438b87e23af40a88ec502aa3b34352825500263ac40ab835d06c63afc2179671083909560a88ec500263ac408582e105ca3aec76083670716401a0aac1db07e23af4173825502a90fc60098eb10392054476285b9018e042c1f683f11d9a076c8e243f187da004c75881c902a23b142dc80c705ab1a94c0c812483b70244049849f1d7505560098eb1018e07240a88ec50b72042c8e24125a72e5c0c255405f824a017c7668021004e055c173926100be150c766412580be3b342a18ebd07da004c75881c1018e023c031844b0fca219c0928eb903b60d9c760835d02aa059c017801b0042009c0ab8ecb07e20b540a88ec500263ac42dc805f1d9a07040178d890f22195430c861b1d8e141437285110f1d0fc60a88ec500263ac402f8ecd1d7a05540ed835d024a3ae41b38ec11d9616e41f681c1018e023c031844b0fca219c3ee87fb02160fc43c886550c36127e3778ec687e3055c20f86ef078660ba16ac41f2abe36ea0edc1511d8a609475e83ed07e105561f6805f1d9a049475c80131d62054476282f31d820d9c24f405f824a3ae40098eb10382023c0a88ec5018e1a9429d805f02aa3af41f681db05aa383c1b386511d81055602f81511d8a049475c80131d620b841728ebb1d8208141b381551d95017e0a88ec5024a3ae435280131d62042c010802702ae146402f80e907da05cc0738ebd06ce0d8c29f8ec11d7e3b2c763842f2572399a02fc1511d8a14ec0928eb900263ac40e0808f00c6031c3f1918b0a923af4c0c81db00be383c00291ba8a93004c75881251d720b541b18ebf06ce4cec76042d582a20b54762451982a23b1429d81251d721a940098eb10382023c063810b06ba47040b9c1511d8a004c758810b0042009c0ab80e901ce14fc76590431d8d04960168173024a0fb43df8ebc824b05cc225802d024a0fc2225c151304a3b120b9c1511d8a00b40b982ef0896097c1ae849fb04a0fc2225c6a302a23b140098eb102160084013802d02ae03a41f680e71d7a14fc9038ecb1d8e0d7482141738026059cb46802d02e60fb475e920705c64d5499483350726) (q (ReplayFast.packedGroup 6 0x1942365c4e10d93143c2ae42b19d8a0194766853b01be19248fa8e0f088e0ac40788eb506ca1946252887323c60c7418b82e105363aec102920a893b14ec8d996c3040a3adc3898eba86cb47d470784bf098a15843328ec88563024c0328ecd05ba3b1429d80df0c9247d4707801302ae0ac43da84bf098a158476486651d963ad40df9133024a0d74c1342b18126019476682dd1d8a14ec8fa8e0f00c20d9418e831705c20a6c7f98ebb0fc6081494f4255a4123ae2115c2e130c1037e76280e504560c7432482551d7247d470782b11d6a03c429880df00c2004c0ab80650a7e497c7668ecb1d8e06fc04991dd10ea50d447b85af2a710ac621091f51c1e10d42198ebf1d8209cc16d835f2eb2206c43180651d9a3b2c3c981cb07e50956927878d2fea1adc766924f0536192429880e50a7e3b2c12a8ec684570394115831901ca47d47078369063a0ac415d8ebb1d6e09b413c8eb91d7e44342178eb51d82017cc14920686d336243c7422b9d8a192429880e523ea383c032853f1d9a0c647658ec7045600f401d8ec31d6e138434e82bb258e1b82115c29b04aa3ae41158eb70e26235475d422ba94612741154255888e0954255887310ee478c89a88630ca20d741c6836930791946903970f246d0da61c68369070e0b7c76042558b720952115c4470536528c10096c3102e08ac25f91e30d061b8490592c705623aea12ac2551d6119263248eb90d4619443f88ecd0d4a3b1426a84991ce644142a0831708124dc2363c2e106391b1634186da8ca3192475c86a30ca24c4c18c8ecd01ca1a94762910309aa1b6c24c8e7308121c0c297465da4823afc21a8eb48ca3192475c83110d46055c0328ecd0d4a3b142a088e709aa00ac25b46498d460b8ca219447204e4ca418c82c70e0a1b6c36c84e922c917168b782608a3314640c2454987da60aa215c0132cd90fbe0268084875f06fc75a438d8392072cc21405f81e20d74030801302ae0e3475e83af1d7e017c8d243af871a3af417182d701226114078835d02ae0df4758805f23925f3ca01809711ce545202fc10905c6055c29894ad24a6017c766438d85ae0a0c048984501e20d74030815705ee0e3413b83ef1d6e611c105842b0a920ebc03b45498a6201b40098035007a3b0c78c96dd1d8e14cc762442b884e1f0c215885f0a330f0c9c243af897e0ebc765442b8026055c3e187c910be204494d9805306a3aca1c6cebb308a0d7475e83ed0026055c2158ec1084e14641c6854906fa0dfc1ba8eb1305a4854a2245499d7a10ac1f78ec08a333b0475d80971d66548c1e2897c88570b34048984506ba0fb4009838706f20e241c08eb11d7e1eec2158519121e60b228cc35d0f861f243f6881102a607943248eca871b61141ae83ed00260f0c198938510c221943e391d5305a0e3475843ef9d7a3afc215827b03b20f7421e8a3e871709c41f692a480d714ec76482d307da13140358ebb01220e2c75c981911150e2e76484c524423f84760837d1d6216d40e397f280d70b4c1f6806b288e0e2a143c4c5098e3b148828ec282cb19cc350412180760b4c1f6888b00f23ae43e1806d23ee055c16993f511163aecb688eb880d71314445919880d3057c0ae85bf0b8a594a032c0650206383c1438ebd0a8601a403581651d7209c416783ed02421a8c35a8ec507de3b2427487850dc219543da84c31d861a7475b820104a246b43e1972a87df1ad476286a300ca040c70782871d7a150c034806b02ca3ae413883ef0d8d048603281031c1e0a1c75e854300d201ac0b28eb904e2034475a87250f2214648e18ec9148213542708ec51d863b2c09081bf0cb261c228cc4bf07de1b7c3c28ec882cb034435b82650e4a0df49118eb080cb150c0ab806502c9112e75d942b1d6501961438ebd059e112c034806b1d6a0fb4009815700ca3b2427487850dbe1a8c35a8ecb1d8a04840df81250b5e16e4a9c406580d20a1c75e844b266a383c167806500d63ad41cd83ed0a86055c1f7807d0f92204428c84e11d8600f432885491d82242c073865d012e06e4759465d8a86055c073981b00be46ea328c3ed05e63b042a4c1bd084e19740f2451987da150c0ab8561130225fc32b80e705e63b040de984c8897150c0ab844b0717606475c406b8a86055cc0f81071c1e01ac138816588963ae2035c49f1d92041c1f6854300d6194475d87c323ee059475c82f10715127e083854330d90fbe26384c51d863b1435a910282cb004c0ab91ad230a0d749458eb106ce3b041798431257501aec0f8e0f020e0e6c2a1815701320bb4bae927300de008c7588ec502ca3b242da807d24ce01aa0b2c4e91db101aeb67849e80d30a1c75e83ed0a86055c75f8069097e13b426a84e909c2383c7628ec91d8609ec03e84430d8a1f0c8fb8871235a01ac083838b1d72059475d80992eba49cc2a48eb1018a5b4a0b2c1070a86004c0ab91852dae0d74758816524e616bc02f84a28717055c03686b72da250ec75d93f51d6d01ae03484ed1c1e3afc143854300d63ae41c5851880d701a427484ed1d6a3afc1438ebd1c1e09ec1f68ec9097e01f43e191ad10e21b142708ec309aa3b1422185430026055c3658eb100d605740af835d0b5e46142518ebb018a017c1f740699d7e0a1c75e854300d2032c06680d1020e040c75a8e0f0716) (ReplayFast.packedGroup 6 0x1940478eb300120d7401a8eb1038e001c8fa8e0f0026055c0838eb5084e473c90787f5031e219428c406586ba00d475881c7000e03a48fa8e0f00c222048ee880b238e00d475881c7000e03a48fa8e0f00c2004c0ab810702123ad475e91b1084e4dfc75998373009017e10593fc806b001c084842b23ea383c75e805f1d7209c40328ec50b86171c2e48ec900d61f0c00380e9019a032c8fa8e0f0026362403e972b00ea0a1c75b80350962458a035c42b00ca3b142e18ec91d7a017c75c82cf23ea383c138800701d2037c035828710221a8cb5a40dfa3ea383c75e805f1d720e2c407806b916e10ac0328ec51d96170c7648ebd00be3ae416791f51c1e16bc00380e900c2041c75a81bf0cb205442a481e51d8e3afc21084271d820decafa87910ca614f426a8ecd0e2e1262032cebd00be3ae421585af1d960b3c8fa8e0f04e2001c29c8065037e070a032c00701d201ac092405f9d7a10ac00380e9019647d4707801302ae05743bb837d070a3afc13d805f0f8660b202fc0651d8a3af40ab801302ba0e1c76082d1085616bc06f86a300be3b2a06fc85f23ea383c0ab801302ba0df475f827b070e3b0421182d106ba001c07480d100c250ec75b8ecb0a720e34b8a942f07e63aec76387930dde3b32032d1f51c1e3af40ab801302ba0df475f827b070e3b041c2842b0eee0d7400380e901a2032c765838d305a1f0c42f82150fbd017e29c8871000e03a48fa8e0f00c212ac0068107075e2202003c065000e3b148fa8e0f01be017c75c827107da055435191051d8600f409091411109048609080071d8a15040aa86a3096e110416a8ec70caa498c27a415585aa3b1c0038ec50a82055c037812104aa3fcca048ebb00be3ae4102865501be0b3c8fa8e0f04e2004c86d881723c6220c14583c30aba141c27b861902d6055212ac2d51d8e024c0038ec50a82195403780df00be3ae416791f51c1e09c41f6815705d2537412a842485d3037c02f8eb9059e0fb416a8ec7012647d470780610caa001c76282710d4644147d78ec284ab195406f805f1d720b3c8fa8e0f04e20fb4009815722660d7412a4121800e048216ac0071d8a0b540038ec50d46135402f8157000e3b1403791cd01be0bdc76682e905ea3b0422a809b0a82195475c82cf07da004c6c49129227616bc0078eb10b8e50fc3cc8033006a0ba4760865501be0fb402f8eb9059e3b2c3c981cb23ea383c1388061132646ea174c0071d8a11542a0865500de47d470780df00be3ae413883ed02ae502475d84d52a62126435186cb21b61f8476191ad007a1f0c97c84c71d92170c12c42d589aa1262122c4d5225101a635a9422800f004c0ab8007018a01a2003c01302ae001c1ae984107b60912129c53f0d95001e02f8eb900d647d470780df04e20b3c12991ad0f86207c43d824507da004c0ab8075000e12ac2d7815f04b30f6c75842458026055c034c06925f60912035c6a500d50916c1280df00be3ae416783ed05aa01aa034c06900d70194766406981be017c75c8eb1059e0fb429d951305a9017e12282e91d760bc476680df07da47d4707805f097e01a475b825904f63afc26a84e909c23b147648ec3242201aa12cc4bf05d23aec04882ef1d820bc476682cb07da47d470784d509c23b14761853b007a605c924412189aa3b12034c03b04ee01e43e191f727e9017e12282e905e2017c76286bd266e126422c86fa80bf091417482f11d9a017c03482ef1d82039406b80df07da0bdc8fa8e0f04b20c6c75b88270242109c1b28eb48637082c02d869d1fc21b741208329076a0d5212cc06d23ea383c0098d8904ee09ec75b8ebf04163f841bf82b080bf47d47078ec3098601a412282e91d76037c17b805f1fc22e5475b405fa3ea383c76184c3007a01a412282f11d9a14ec1748ebb01220bbc76082cb01ca037c02f8eb504b209dc13d8eb71d7e01ac3c286650636156a12cc3ed23ea383c924838d1d9501a612282f11d9a14ec1748ebb01220bbc76082cb01ca035c03680df07da47d470786a30d761ac412c83691d8e1b2c761803d0886130c034938c86d313c437d40698d4614ec1f691f51c1e018400981571b1209dc13d8eb71d7e0ac476184c324221294764887500d247740e38eb08563016c34e92d727f909160368157239a3b1c12282b11d89091603681570a82039c01586bd04890ac676580df0026055c0328ecd05620b4c223853301260fb48fa8e0f00c2004c0ab91dd0fc621d4432836911ee12ac758982706fa0e1c1ae8ebf1d82108c918436985a60fb48fa8e0f00c24e543e186a328490ac61c681c9308109561b3984081bf3af40ab80df0a820ac412a8eb885630b8c35e947284ab037c2a084d51b1219440328ecd02ae01bc92d8ebb05b2102473985070c92081418c82e506d23b0428985231d8e3b0c29b844509ea22144438819105e22f478d828b07d21c5206fc6491d8a037c0328ecd04aa0ac475c849d0aba102432e85070a7647d470783690a26148c7638ec3098613d492e84a48cbb111c2218ec70d963b0a24ec4e11d86110c8fa8e0f09c23b0c01e84bf0a76129424e887b04e61f3432e46518aba102488a42b180ca037c0ab82e328e64004929425584aa037c76291f51c1e0ac476386cb1d86130c76280df05623b1c3658ec308860194766853b0c92)))) (q (q (ReplayFast.packedGroup 6 0x3a4609f814300b24f62735c1c12e8d1b2629f86c892ff0b744bf4e6785de09924f2c66b0bba279243fc87f21b9206633588192716543272dc1ed087d39663b0976a9c1f13646da49e593ca453a6ddc6070b4d36264f2928699df19c49d74bf78ade172a5cac66b2b552b762a1805e94031044a4749e5a8a222624e2c5712a4a4b2a4d4cef90ab926660948592833704a40cd49978a8615824c9c7730ba126060eb8387233525fe29d86a5237925ee98b969c9293047419d493f8df21bcc1768724920324042f1960c92032b6c2ee8adc91f34324ac38afc91ef18f42d248ed8cca475a46dc05924c90a8e1518ed31da9235ebe4934291ab0a5c10e48bd87f61c5c8ad48bb864a0d1a452c227110f54241a4486787260e5417785c490cb0bbc13348638d321b6a430c3b906a61d0c3c341658dfa1d242b9857521ea05942cd83588c3b193430e485f8cd6543241ec40105d120ee1949594905f1bfc87848298dfa0592413c32711c520762bb8f12903708a4462916b2f321a2240cc5d92975205e23687e290271e7c5fb47f5aa8e2cf23f9c4e90ab11fa60dd81e08e6b19ac3af87348fc70c94b0047e18d6e5be23efc76d0e421e5a3edc06f1cd51efe312818a854702747698fab05463efa3ddc09d053e3c423dcca9507462b0a020c0370082010c73747b5a68612d2396c01d005a050238ac0d126211c4609b81311c351b5e1a8940c8d9728bc580812915111aee07c80b8818b04a47c540bf8bde228c4528871101e128c06280bf03c11aae29c86590b62128cbcb85ee8cbb1db43cd4655a57a1e6a329c8730f8a128c05f80768c9f5bec913931e8c930f7c1f48cc48b9314fc282454989aa4b4a29bc5350cb2193a28cc4c720c247c49204513821e1fa227bc535281d12ae0d88051035d127602b8053036511fe08c9432889715042e644498e024b1a215c32921365732212c9e7046a054a211c115030d0fce02894e287db04540e6818687c703e41f0c05101690f6e1139458875f08d40e1c78d03860e36500835887171bfca70438980620a641768b42861b089c1868348870b0e141c48e5d04da40721c4c27704d2396a1c2d0191cb209c480b4381805a006c11f437f8e020a4c1634369add61e3a1b2c8c522d61cb434442d5826e0b5218dd65506b10c3eb8296e4861b4aac34542f58e0e0b22174c329076610dc21c927507210b5611993c0855f100498f42a5ac3e2ca458285d916250a2e1989638850f1d043a4839284b31d3ca69425589421aaa128c0e104c1093e33c86730dad08563a6876b22ca543c1c9843710265934b3e41db8e0e15720e1c47d091a168c6b1416b865e04c49e14157854a4a3c1a0415588fe3d4a0a9c7050d41049638086f28243044491540df8bba52ea060c6150b4d01f638082930df101d627f931880d708cc09e835880cb03f4059405f85e6509a01ac1152dc1004e1f0958507c60fa4555400b83aa5632004c7250a8e1be2003c0fb055e5082002c4fb00071bfc9c040018002037cb9c8ebc8003001c00181070001000e06f8ebd23ea383c13880051d71000600091f500163b1c75a98251d8a00d47588e0f00123ae400187c30fda46b426a9129093216bc351983b11bd002e29a8eca80073ad40048eb9006a3ac48fa8e0f01be001c75e8001304a3b14074807500ca13540018ec3220a37fc35185af2ea644d446f40098012001c068981d23ea383c06f8ebd0012001c07480d102ae5cac3e187cb23ee20fc0098ebb1e3e002c760401380120004c128ec50d7a437a002c0df1d7a00048fa8e0f000a6052004c00106ba002475c80351d62001c8fa8e0f020e042475a88db1d7900261ae98251d8a031401a8eb1000e03a48fa8e0f000a3adc0848ebd2e561f0c3f681530b5e491a002c20b000e034413094950d6e43b47624001800e033406591f51c1e004c6c4800900023ae4002806b06f20e041c48ebf04f609e475e8eb70416017c0ed8ec280d7001c8fa8e0f22fa3adc13b9856800b01f4002400b84064a9a002c00900023ae400280351d62001c07491f51c1e01848dd80030076470475b835d00d5001600981571b120244049808f1d763b1c759821307a24fbc61387010c421e3a000c00b001200d4758800701d2037c75e80c1084200043e187c90f960484408883f1d6a0c3c0dd92848003002c00380e923ea383c03a807d00020012090d1ad0fda00d4758800723ea383c009843103da3afcb6b92f1089503060058009006a3ac406083db000901f601a8258800b037c75e800b006a3ac400380e901a647d47078061110247748dd94b30f86206400285af00fa094425f84a10d4612ec76240c1806a3ac400380e923ea383c048808f01823aec759830d1039037e0848006801711240034009800e615c00491f51c1e002c13b827101be3adc1058eb88017001c07491f51c1e00d47588ec1038e002ca758eb8801700248fa8e0f001600ec75b806b8416001c068825e801700d47588ec1038e47d47078061000e03a400591ba80cb47d4707803d00d5002e0048ec1006a3ac400380d1012200040058ebb00ca3adc10680df00d61f0c8d68121132e3ae2090c367049d037e00380d123ea383c138825f1d7101ae00380e923ea01d47074065801200d47588ec123ea383c13b80651d720d9c4bd4065b0c60026760800730ae) (q (ReplayFast.packedGroup 6 0x13fc03a973f0c51411631787450e7e189437587969f4f1a4c3a54fa38eca18c43038e9883bb07745704f6f802e4a4a74cc01712be42f2741c7172d8d362638f8798937b4e743a0862f235e18924ddc6130ede4f744ca944c934f5a140da498d86f25c3a23cc47911ed26261f181a7027e050c08c9172930b0f440c44979802e04dcb2c4975802e1c04911829300fa1bdc3a397ef018d1b1e08286c692b7044c0af4951acba057a447c6790e021bec447948c92974fb40da4939888611c2499c23505912496381892492571bfc492c6392895246e2b388268b5716ac1ac49038276240c3a4975e922b04ec48187490b4d244e8368eaf04da425a1f3c7010de90926193824907ce0db2485ce9906b1162e7b78e2704da3d720cfc58b208a41e413b8e8280db1d44012c6370f1d005e7d1801712b5008e3059164802f52d400b80230736182c0124017802e52d2010c8cb013e201c0cf401780460e6c01080170ef61e9c485401792b62494011839b131e24e403680230736444c3038933131e24ac4a88913002e252a489c46b0cd63622470c66b11c1242ea74898d295e0e944d34565a7da5d9a011cfa721de008c9338025a2262492011d0ef0aca008c01083b9076e1b4c49c89331236159c36a8951004a242a2b2d4b50c025042011d4b521de182401187870e820d0e27093de804743bc369895100420ee487786370daa18248b28023122615944c4898512f225d4335875f0646541c8c6884108c249941a1456580420ee487786d50c124594011891b004b2454a66894a8047244c3a680230aca465c4dd856d296a26f4303863727be2724012878ea32f1594a5a84e113ad3f561958baa9d331d247764d698c624f124aac26d1f69008601089548b571d242d549618e9e1c14884492592aa1e844b047338e660d0a482cd691fa90da6382963681b7465c73540cd82765d7c037c74906a900863d78924802f1bf48898607002e19cc3a680db019a01bc010878f06d258dc74c86610c721a8448294f32979005e01080172c6e0502867ce8d219e3a4a93fc26f1cd149d636d92738ece1e1a4f2c46d13c9499e30594b480db01bc03686790e2e4e1a932c1270b59498613b8e84a4bf35a47e9525d8ae24392176c6f30df20bb4ba0525b81ca26da660c7ad198130ae193832518553f9631f85ac9ddf1e7ca8f4ba797322e9a76dcedb1fc9317604b8c5c9db73bbc0cb81911db53f7e04f80009e070a7478149b78f2e107a254c1c90b7261cc254400dafe600347ef49b5936a26da92ac7a91aa5106e06a8e870835309617f83071849494e302924f8c6e16b286ad0e10b55434eab8968ea16716d42d990b29ad335a42dc85b321a135a686985b521a935966b487a11ac949362c486aaa49759d491cd647291d341e3cf87a71a0d48de3a592318afe15f40194bdf88b6426a5e4c5dd0bce2f7a182cbf5173a0c145e44efd9dfa5a84350452b8a56403a915c07d0a8e4e9a2f1c5e31621357e8718d5f1a8617646934e4d8942385a71ccecd2d0e2d4271bce391c9a06ec71b52278e021a0414886f4a4470a4c94e52218bba2c0a90ac5b31cd548460ea83cf2fd5483e08493130a861942905c0cf01c61582345c66b044e1a2a6abd52f1aad45b6323864519d5301e8b6877e97570fec1e94b9f973e2eac1128227180d48262bb85cea40b1e845b351f7946204a454551f395322a9c2ee8a9aa3e35f3400051ef8a7642c28f1d1e3035947b60d681b50c6a4e3a8f5d1371cd52d4601c8b50a3c7529c0c651d981220b348ee51d78212158277dc0f101d63bea8eacfab24ba5b3a8e8d20505014546236927f2a1921f62d885b31fa113262ed915110fa13228e7c66b26810876148821ca3931044b5451c3aee21d149d751c185221a0410e51bd89021b7a8dac7ad206d46ceb419328a3631dbc2268371096d46ae62f8ca2a34b1c5c9c0519980325d328c5c5470a0946160e88654a2df0254160516384c2511c17182c0a2ab0a0cbc6419b82d25a9c8aa819aa29f1c6c9c05141844e1f8a614cc2916ba04a4631513380b61a74957512d89aa36d2883c08f0c3614d4ad950f181d64b92876cafb02522a0a50eca1d14ed43762b793dea1af3be40fa8666a19315bc88393dea17b1e5c56ec79b15ba199a40ac0ed1029410e5828a3302522a3281cc0ed014940068008acea06f2b4c52883a71515287650e812915614076b8d85aa85af0b6c16b9070a0332c9c56981dd146122ee42588baa02f164ca2e88baa00f51741a35001949a0e9c5434d378f521e9c69b4ff3823a61527f8c7ad1a093ac60dc8eb095bb041c56e4fdd83725b6a28cc03d0a3112a629c84a89f931d44bee4fbf8ee25f427d7c0912ed13eae29994de99bf134c66f4dbb8c6e36ea4cbc109132d3e2e38394d49e3f18f4ae54f1b812a495276cc0eb2e493b5629f93d49da716c4a524ecd83224c72765c5fb2771272631889c887c7069c1f14ec989d651aa1f6c1a107d93b1e2b7975a831b074c0c64ec581fa5e82761c02b2825363e1068d8e9d830cd4b2f4ebf8ece4a0a5a3cb4724952e7e19e8b9e9d7b100c9bb490192025812678c3a12bfd33b622684570b55337e2a088ec8c97337c678864b19d93aee7ee90109d7308f4120820d18153ade07c900e91ff03e447f4eb5a25216f447e4eb380ae458a758c0ed2791) (ReplayFast.packedGroup 6 0x2ac42ee8ab2ace31dcc3a3967126a95a6e3d39220abeb1d24afa96fcad33016424b568f88d611a457655098eda5422ad3c75300d6569a390c721270d5a363a584510b365a92b43d60d13ad4e4e3a9856f201a3b1c09a9392aa13386ca8456858cf6564220dc0d7083559c625886cca7b743949ed566d8ada209ab34c4b12cb14c76207840d263946168c2879aac1b121423a94a521c25f4a936d26d2f7956a60f8863b2c8604540d84d1d84624e5a481c13b12065d7c11c960c993f181431f813b193e245492981f12c8656a4a258d1d057d597e55283a514a12f165e2831f85720c7ab2ec5ff15b953fe0b096fb0aea3bb2953d6270e9548869108b109fcf322c2f38c7a97071e9c5c14c438bce17746214e91822a3a42771c557254d351e2a189b698db0c8c6364d2d9a5a351a62acc551dba3b8c7f34bd7a9fe2f5a63fc75918fd596e3b984af0bf62fda8dfd1bf147159662bc85caacab1d242e5565386a60d6c09b9354ac9b25e41ac564b92f24d541aa5639877e59e2b15c3a515513ce61a9835507023ce29cbc32d272d2d963d48b6498ff1d6c3ae8c7e97031ea45c056258252517ab06c23121c1581631f813b20b624542d3857521e957fe66495faabeb48443cd55eb88fa0cb4a5254378ea250daaebc0fd29e557463a795cf8e0643aa4d3c9a702f21952a6ac70329a957362bd90f4ab9701640a055c582860002ad5d31f0aaa4dfaad4d2a32c85401e1929006ab3b61643cb5595ad9a4bb4a88c71d0a0953763b8840b2a22511ca6e558dac6a05025e2c05300ae06d25a2cb45176205a45e25589ac564dcaac3d79b1605561652a95738f422942ab8c1192ccd204e3d3881292671c1449955679ab2179c69151598cea19dca524bd581a203942af4bc997922f5281ed43922b2157a80acf23202a064c81e555fa88e591c37a5547a1ea19d441d553982be0e4aa97c77108261e6aa51d4a3161954ae58085dd161d04ce23a8132aa4f18bc3c74d578062007c11f45c5803602da143c2870b89351e6ab8d46aa4700c414c551f83ce10e2a8ac32907665b94b838390aa275b94187823eaa1f0ca41d98392a97b5c1ca5e8394aa1343843a554ebac7a4dcc7f654e9aa662e92a71d7b5150d53863a8874a9a2f1d442b8874a9a171d44870938a97af342c68b4bd597aa17845eb54df8822039a761c01f1d855376194839929a759f47a054bd86520dec0af811306a9529609e94a4a5cb0cc497283d4815b006c05691eca9771d1436185d49fd73fac2d354b58a821ed2a59c11503151d5e6648756a95f1ea46ac536d86620fd49b694f6a95b0eccb784b838f522e0aa55cb270bc22c42a1ed43d23f9529609a80329d3318bc74c54a38bba2bfa391c7230e42039a92ac7a724a9525608983949d833b04af850078ace04a4803858ca91f4cd43a5547d88fe549a9dcc57927254b5e08a8140a35715a4add91fca2ff07448bf81f6a1bb17e486e4ce18a061bca323c64b0c8e19346704c9f82764ee47764c758c725c7a637c0e30811317e31c92d68c931c6438d80e687bf0f7c63783df0c92327a1efd1ab07be317c63a52d5a5aa4e02a32c64511c951769a188fca8b30e9c53d54518ada533280ed0e5030e108c80e544d8646262aa22c3fb2aca4f22a1ec1692b1150de2b7939295bb2b743cb5435aec23a42a19c76d1c361d2a9abc0d126ad509e0e78162a84b18fc2d681b500aa4fb2a09c3fb057a0adca6081a307ad4c9e9938438a8233dbc37d540f88025f2c9bf49a7a71e1e6a0d9c9a70365502661381b0a8071c749dd53fd877a477a9fac31d05814f5609d9678a7931d9456e868ca78f54ac4e453b982764ee29e2d7c90f694eee4ec80e701fa4de29dcc7492b394eb69748a20a74f159c95e53978e5a0d629cac7a719cd435607d80b8802f005c86a4c5d802e317291bc017246d48c600b923095bb005c56e50d3802e434a759c0171d65059600b816492f7005c4bd43af802e0eba18dc0170635109600b842488ff005c23f4e1b802e386a9c9c0172ba11c4600b87108387005c0e1442b802e10aa8e6c01723994e3600b93fc8563005c15840c7802e031a02fc01700bd4e2e00b966893cf005c4f352d1802e4b429c3c0172d392ff600b8bfc9a13005c68450a1802e42829c2c0172d654dfe00b969aa6ef005cb4f51cb802e472a9b8c0172acd3c6600b8f18a157005c855483b802e20ea983c017260d04ce00b8132a6ab005cb2a5341802e589299dc0172bad358e00b8d62a66b005cb2549d3802e274a998c017286d4cbe00b955e9dcb005c7725301802e4c02761c0171d854c7600b932ea62b005c9c949d9802e276287ac01721e943de00b90f681cf005c07350e7802e439a019c0170065438600b90e0a6231c241ee936ea5f7102c98f52f1881e25c2974c12914f542f600b87650c0242f2972d67d07254b5e383944aa5ab44a436652bd8cd61d7cae252bb86f65bda95cd35b0c514ace00b80c723bd4abea8c95eaa54f005c3b687df2d394a9638392c6a53f19e4b4c529b8c725bb2949c6412dd94a3e14186f4980f301c4778685278d20f63b8883c9cb7005c3cd84052d3a5acc72d5285824e573a941c11d23110f261ee83c8a4cf1b84932d76f0db5465e01695a8a1df1d0498b966e8e6b15b439a509781fa157283cc0bb1d9e014c41440758c66))) (q (ReplayFast.packedGroup 6 0x1bd21fbc0d3127d0bae175875324c21a6c1fb83b908b659dc0e6845288b749841fb83b90dbe38dc22d97229c6f44a44b3c6b5122d116e17583f712ce0ee4480861307662ffc1a892610d361a74a5e845a92cf4aeca69445b87721b7c19584210ea60cf44b3843b0f1e0f44976845b0c4214442e449679d52259cc0784c3142a40ec80981911f21259e71b8e491c623a4c7318e57021a011407a819123250fde930869b04720bac3a9967907ee050408a8f4107f2114ca5e843e87ef0bacb3c92610d361a5411c82350ea655ac36783f7052a050408a8f4107f2114c9a695c887ef259cb6683f70011498617587530dc21b6c1dc86790ece59e402b958ca2230414b4b4d1db022294a38dc6f50dee026c7b742eb85d61b8436f824f046208d434d871b0696512c68e829901a203942044d1d847208c4be3875325da5b3438c86b328ae48dc288966e8e371c6c17586130dc21a6c11a8231049e1b7c68e890122221bd42b18436a2231c5c35b8e85211d116e97696cd08b6515a175c71b1a3a1d4c1dc843703a249848b2878722261cfc3b391e9083e444496082eb0d361bd2930c71b0ea6498434d97fca4c334741dc84370db6183c33081f308924d7a68ec435020a506468e86e10db61d9cc0292610f0d347611a8d1ca4c310cc08287530c1e1e04330950f0f1e11248bd86fd26261b6c33c948d22521bea68ed3132d991c6e93095c90dc21b7c1278d1d046a1a6cbd0944b0876158cb6687190e2e1c6c20f80cf081157261dc843ea4c352f43a983b924c24594889934f046a4442930d5dd05ca183c930934ca99f092c62a52618ea61c0423251a39e2a28da85cd0b9299e39d4138905ca17341ec9309046a13f0164ac647798f2a1de2847c81314a5114e8848452a1171f5cba48a329fa740545104fcd80ae44ac3a58eb30cea08fa7dec69d2b913a7607691a29d0b3a74742826f04e63a4a742ce8504f641ea1b1d08f1d090d7e7de835f21723f321afc36306be3f4a7decfbd2115427684f909d09863a2283bd075098641dabd0c3b32f41605e1128e6eab93572424a5815a2f645f421b5813805e007c0a058118f4e2942c07d0a904e2423e84784c32125602606880e103ed31e63d38c78b00b5a7c19495a097eb2fd43d68beab00315048eb523b820a48ec0fb57a18ea65e82a5ec6e1046a4d349ac80e5124a475a8b6c27b04f209cc81f4cf5a6b26002325d77f1d7e1f7c8f446478c8e192c8b68cf4a6bf1d9ca5e8f390e8e0cac1a7935eb003199421f472181b21c829afd17d0ece4d7c1b0801f0e42017c75f4721a3d21c84a3857fd8c1e19843c757f5807200dc0005609a4ce5822bf9c0f103c95fae02c805b06b55f968bf8436a0cb175c26384c5215209dc83257dd87663a1c49e535982124d62bedc6370d36512a6b1c3b31ac64f0449e57d1a8d60fbc1ad57cf8ab25f36381934a93370394069913d133552168bd920706a652141ad467b8ea619eabadc7ad191d19ee743832b2cf219ecbad54bdadca0ca41ff94bcaf7b1ad4346467d8f5a2c9233dc7470cf619f4bdad4a506a95ebea11868caf435b9cb6887752c695e6eb7b879aaf331e84599576b8f422aa2583c7a1160d324e3d08c92aed34d4c21f51e981ca47a2bb1c1070abd56861a9835500ae07f2361c6c30729496e2b0849f24b54a1e23595a1250d57ae34e95eaaebf1a6c36d575da27a4d4abadc5970e955d66a5c82352d675acc1ad534f887e10e49f382e5269d5d4e23384c8ae9f1ac4b3a574d88ce128426457478ee23a6261bd267186d5cfebd78b2a85e30bc43cc460d8c1a4212abac099058b025406580d7063a0b124e6c62f0ccd1cbe2bb89cc8b231cbc2c8527d8bba4aba921c099012a0b1a82dc2350e0e0d6482d87472ae9416e11a896d06b20c6c3a39242871b457c46c812708c20e32621d27d119930f63a794be98770e9495745aba0b616ac2468d628bc3310c61d85e118795ce611a896d29720d4c23b848726a90ebe1d7896d046a3c949e1905b091a4d52b97c337051e5cae1ec97ef0845583623d9354a4a71c14a25490ba4a65834116890aae4b1c0ca76571592da08d40b593c30e8e0cb47728152ae2728942ee8a26ae0b08d42418f24ae07015c72256ff844e5412b78d35506a55bbe3388fc8abd757ac1a956ed8c2e172ab70c6172ca95b7606697db08fa42aab6dcacf0f5e2cbab6bc47d26a94ac69588ac6ada7098c00e808497ff45f4b87896697272e4cbf2822517fd47de8fb8b02a75f18ecb2e51598e865954256935482eb05840b1811d02e925169d797d722b22512792cf25084a054c3a3806aa58b03ac962565d8ede5972a5dc73f297553ee3b78adca81f0feca0750c98bf243228d8d1b12bdd3bbe77794faa6834d0448155f58e8657d2481d7db12055816bed9604aae3166cab8498583aa261248ac63f12293fce3b783709f7f0ca47df438387063fca78fc5731e3d08561db8214a37701848dd442b8ea610aab68c32930114286ab290a0a58b010c96256c3838a5bba4e2c75113891eee17b87ba8a6f06fc29b56b581ea60ca16dc53930e1003e16d800e92231c04488552baa562cda445c2dd1115005604980149f9709c47e54165af8e05921d7c96d075d10964b684249a13559468450aba156594ab59c05926055a7eb7d96a302c14d06bed9340ad3b) (q (ReplayFast.packedGroup 6 0x112e94a96a302b90ebe1d7844b1f2618521d7c44b075e185434f863b04b24d6234fc44b0c2a4c4c34f83b90c2e4ee234fd3410d3e4d229dcc0cd07725f742258615075e4c4c9dc84350d3a4f041ac87432caa1f6c02a91e32d154ee63a98131027604dc1a696a527721b7a989c3b9075e18549899358a6bf279c3a55313846a591222dc9950b990ebe22587530c2a116c1d786992c350ebe22d86150d3a116c30a844b2fba0ee41d980cd2682453430b931327820d643a196550fb601541d782bea6274d04abb914d0ea604dc1a689e728fa1b7a7a8c6fd2c35116e30a97dd077203343a9845b06963d428d1cb2f08d62c0a739c5a12d610b8e171948a946b131470b444bafba0ee4066875308960d2c8d1447b87d228d2225d7dd0772033430a931306b216ac196847b0772112c30a93132fba16ac1ac8e730c2e4d7c3a9869908c94d7e3a3815326b139ce225931306b21d0c0668e732ca93e7e7cf8e12a6271854bee83b9019a0d34989939726be11ee492861708f54d7e30a80cd0772112c1a693132d621b7cc059358a6275bbc36f53038ee6050423f958d02261abc2ea51438ee6450c2e552c18f52294a959c75329425644ae6529f8cf23d3a93ac4c71c2547b611886711e9d112e225834b2fba0ee40668753234718547a8c23904621a547a84f3b849628ba5e2ce171c26130c7738001178a064c79d4f518dbe3d3e82793b9006533de24c9499122d326ea48893e825f04340979010978b3d3c2618f5092cf19e47e4444b978a24ac30a8bc50772033422586df19360d649e08749065e259a67ace2104d2388a4b3c77307661bf4414944b0cc218bcbbd843b23d24624a4889670ba9326e30a8bc5089603342fc96b11051112e1d980cd08960d6419783af019a0d64197843b23125a2a225cbc5019a0ecc30a8c9b07721b7c33896b10d421e3433381f3252a112a64dc0cd0c6e468c86e444b889615725e2d7dd077203342ac8615128a185c9cb847b8ea65c9423d848b26aa00cc1ac81132242413c36f494b81c6466a481c02f092916ae0e185aa8c2b0ee437043afa5165a2a15fd1ed0875033610483af252603320d9d799165d033610483af077203340d991df0c7607c41ad8bc52c8506ce10483af0772033464d875303660afcb7241b3841204dc1d78c9b019a0ee43a981b3057f477c31d878f057633d20d9c3b92736477c72a81f1225e58dc9f6976703aa4f9c959868c819b08241d783b91936183c31f813b019a33dcb6e93d52e364b3c33d944b0c2a07b415f89c90365185631f83b90276512c06697eb129657221d7c2091936184c09d86152c861b8448183af2545326e10495fd193649867c985589937326c1dc9274a34b57f42ac4f3d94a2358e3d68a4a99370824afe82090ab2190437087032895093e2a085608413093c64d83b9041208c437042098412093c64d8031003a358c79e85a323470ee4370869928953cf622d824e9937093c1048f3d19353e7e76d826d18a93cf6bee83b90dc2123434e847d294a358a64dc24f07721b84414824f06a25f741dc82090dc208e4bed90e10c2a16a233dd7eb0136113c72b4517ae3e145a2cfd67d071d117e64687ad1935093e127835b0412117c37097c72bd620a222fc20906b604f41a9832d0e8e1d0c3a4912f2dca1d4c43091930c0e16842cf882908924b1c36d908f1cae117c89486b50df60a64b9998092bb9117e3a3874908be1b94a46459da252508c48b424fa3460824127869d0dc21b6c939867b0b3a1122127c209234649848478f9f0dc2093c36f81650dfa08c411c8e371cae117c27e8f3d0ab145feb8787e12d993e7e10491a324c219ec36d86fd258e18dc8d24ebf860605a47cf467bb02a19e43b392730d9e19ec3038d5713363afc38b934f22fe10dc0829312a4c308243a98701046a009437091a5af1215628d1c20923460ca437086df02ca4fe28d1c3292dce1d4c8b2876b0b3e165c3a5912b089219cca8951938ea65214bbf8436a11f3a1c1b0503ba2f2510c21b501385ca4d324bfc27312fd3e4674389529e8323dcbeb90e09d6f1e8452a4ea9b01210f273fc7a72cbd398e3d08bcc9caf4d54bda406f80de16a2724c7a11a191ace74084c11cfd192e2ac920b132e473400145178aba150c8e680d92821082610483ef2fa259fc22dc3b905d720a4370420988b6240430982eb0ea61b8436f824f0dfa20a471b96b30412192c21a944b0a2e0d643a487430d660bb494f93cf1cc51ace82d8eb71265145e84f96b10d66145c37942098ea64f0484f96b10d660824379464b88b61b8436f8e3705d620a437e89010c2639249e7864b0592395c1ac8743253e398e35b86ef2172468a72bc45b0dc20bac414824f0dbe1d4c84f96b10eda24ac667464b85d6116c3708829279e113c36f8e370dfa093c4808613272e5b943a992070f1e145cb5883590e861b3438c85050c42192a724c2eb08b61b8437e86df1202184c48b91a50d6e392485c908e9c93116c3a986e1241e245a325c7d72e31116e17593972dca1d4c1dc886106a644bc1ad96b30f02183c3a48747260620a400c801f0db6116c33081f303d611243248e490c9644a421b96810df53926a469781240e10da22dc2eb07725acc41486db06b64c0c00f886106a61d1c3a48781225e5b943a995dd2b92483c32540098012) (ReplayFast.packedGroup 6 0x48ecab05305ab2a158c14c871f0f3947c68f88f5a935326a407190d699c315b4982459f8b3e0f521c4cf6f071200ca38dc71b01323dbc6708032a62f158c3ce4d3f9a0634fc06f8d22a61f3dbc019845d0de61be438f8298a60b05a430f53038ade1d4c1a68135027a3dbca504075a08a3c4c03a950aa5cf1d643ae87a719294b363b687170cf248fc97352b78dfe43aa94fc6ff2695496e23693a12a194886b3580e6a19b1e9ca5550cba4422cea7e8c499256e1bca7e7c0e504cd390e7e78e4309863f42752c63d2521326e0718c9a9d4704f47f946979d463a9434b4ea3a1963a8c26290cca4771234b6b4ea5898e1304752514f8cf2453ca0a86f8a42f122cb06481995362a645518a971542206454f51e98af2545a8cdc67f07130e2427e517b8ace5ea278cd7c5058519ee41486fd1e320bb2037c3550e8e1d0c3a487530b4e01bc3c6867b05d9434631794d8a11f2cac3d68b3c9fe74384b434fed9f76131471e41dd83ba2b0a693c32b26aa0e246934ea78bbe2a7a34bcea709864342280c68f27ca11b468141258cfe00c49c386970e3a14040924697a73a1e6c9c385630d2d3f5e59d8fc98f5a34e465c8c8d1aaa352c6ad83271e991a5e38e85010d2d3d362b692bc9e4b1dbc98b4d4d8ea648fc9188fed0a061bac9aa94a09a4f1d1c27e935495b3485c6a647db85320022390c5450df513f627e93188d874384ac646978cfe1bea325c46d1a4d17e63d18b388bab1e8c64544338f5255321d7c7a115490b8e53487a314e504062e784d90ba9033606682e32fa20fbca358085010e0ecc9e083590036007c06880cf01a603fc08087490e86057421d841f247e4c3c2ea42e3875e0b8c219864b23be5b943a9961b057617e2325c7530c961a5c06580d90ca11a5e2198329019a0b8c1d787532dca192c11a844b2b8e1b6a325c2e308665b9c09880cd2dca192cab195468c9710cc18796e51e9a10cc1878329019a1ddc17183af0ea65b9c09896e51f9a49c43a283952c9e4594370443385c6033421983af131e18ec2fc82590dc117e68ef9013273510ce21982e30ea6525c2ac444baca608b4119964a88670b8c93093e7211e0b8c1d780cd08960d541a98131026e10cc7b786e1026e1d4c3b495c90e9606848a5847e88670b8c1d793e7019a1b843b4843288970cac3a193e705c60ebc06686e108675124ae4843703ce07b492d42eb953e1eb455242e995b62b642368ae285c7192c1d780cd05c65b94b73830f05d21ddc194875318be08d417596d12b4215ec2ea86c310cd0baead390dc85d3192c1d782e9086e0334171877706520c3cb7396e50ea60bac1ca820b086659d43388fc92b1910ce17196e5019a1ddc1d783290c960bacb83839485d70334b72877706520c3c3a995a10ade4374775912b0d2e08fa174c0cd05c61ddc19496e50c960ebc225843305d60ba486e8c5f046a569a225c2e30c960ebc06685f905d71ddc194830f2dce5b943a9958d2b420e54a5d944285c7192c1d780cd131e0b8c3ed82e30c960ebc066898f211e3c9421b843f03e607ac22582eb2cf20d543a487430e8e1754c0a8ff300be3f5c7f998151aae1c8425b4ff39fe647a2390c1f3131e1c8402f97909e4b0bac1d7835505c6192c06691e522f6263c79292110866464e68e93ed2e313c9684782eb075e0d543a387430e920b8c32580cd22f6263c21c810503d60c6422582e70baa3c947ebc2392ce21b7a792d79125990bae1718057069e423c32583af019a0bac8f68615931e1b7a171c2e3075e0d6c30a82592eb2168c79246158c960ebc06682eb931e1b82171c3af06a61d0c3a4835b0c9603344c7908f05c610fc94a85d50c2a0baa171c3af06a61d1c3a1874906b644bc32580cd0ea60b8c172843306324d3c06786bf247e466cac685d5003e36d2171c3af06b60d4c3a987430e920b8c928908f0e8e192c066898f08724a5408285d50632185417390dd2b1a007c25b9791124a4d622fcc5f92e69192e1d780cd0ea64efc3b491710c965b9c18783290e5a5634ad096892e9e0e52325c3af019a4efc8b88fd72eb2192cbf58fbd2d65192e1d793bf1fae03348b897590c963e4487b85590e061da43a994b704721a543a5832b26aa0e2427e92ec9faf1b6c325c3af019a4efc8b887531fae192c1aa83530e5a08ccab193028c9715649df80cd075e3f5c3839193046602bc16382c905c20c4c3255193819a1da43a491930e8e3f5c8b887532b1a558c19593552ce20d6c38b84fd260a4ee27ebc6cf22e23ce43a4832f065648ec4b8840502ba5ef47eb523ba4765f949a749d193a24a7a9dfd3bf2dca1f6c06693bf061e5b9cb728559075e1ddc194875327aa1d4c2b7813522563f34beb823ea77f1b7cab193bf075e0334258941106b60d541979456a82303349df85592822015c1a786e123db1d4c8f65457a1ea1b82a08c3af06a61854b9286e0a7cf49448eb53bfa7ce4efc36f53e79d0e0d844b686e0a77f03349df83af28220d541a980570e5a4f9aa08c0cd0ee65b829f6d31318594f9e3b9847f2dd94efe2ac86df019a4f9c37093bf069e5bba9f3c9450dc14f5630b958d2b424482361c3290ea65634ad086c2a7735f94ae4523ba4764d3a4a5c94b0b9d4c4e709827318a94b369288d57096d1f6e11a86e08d3f1d4c2b78eeb22564b3230ad7eb0fb5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c33997c726325284414834f0696341436f445f8f524b6cbe08d191aa630ec67f418b8e2e062c8bf93fe87072de45b8856d16e50c6e742834b2171082614c9415272d062e71b86e080df5dec037412584c63f84bb940c18f4e3562037c75300de1c041049527024a0c6c1c180c1090e117c325818b112e31f20c5c7530e02549c7c583271abe34643d6818b1ab634e4236917a8c97530c68f445f890e0e0c060875300de1c041049527024a0c6c22f87530e02549c7c583271a321a143bc8d6b1a86192c47047798f5a062c6ad87791a711a16aea8d54890f1d4c03787010412549c5b28383824a01bc10487530e02549cb0f806f04121d4c38095272f8201bc10487530e02549c5c0838318fe01bc09282090ea61c04a93831b090e3e2c3bf88ef112a1e9c92a95191a7e33ec335891a890f1d4c38095271a310e0e3a9806f0e020824a93867a86371c043a9896d046a19cc1c188290dbe121c23b8f1906364d541488127246e1d54abe82a50dbe5ce41cd8d3684130494037820913ca21945b28b3117661a145e488e516fa2e12472cbb3112e357c0608d31171223446a887ad1ab634e4335824b11ca16c4354489797b6320a342cb65176634c444b839b1212117c06083270d0a356c6a7866b176b087c3de928506b5225e4848b89109e234422f80c11aa22ed4342c6850f5a350a342c0c11aa205a432288e5112e19ac3428fc91ad52ed61938beb1ab634e4125866b0d520dbc2dc88e4971303044568b890cd6209c6418c872d8232325d9c0c11a62349468d8b7718fa343c6708d1496cb330465c4865824a0824b0f806f024a08244f2886524aa3afc5b24b81874a4b6a5b2cc7f0efe23bc68c8bb3170219ac5bc882716c92de62b4856716f12ece63f877f11de22b43d38d2f1766209c6458c852d8232025d9c66b295d279638087530706190c3c74865841219ee3d387a9196d0e0e11a8d00841304943a992b70cf6082455f8b31154e0304698832710ca54ac335918d160a11b457b42098cf61d4c95b812518fe0e0c471820923e639fc4f292af18f127963d38c7a84135a6c10483a513ca1e9c5e849e58f4e2f645f089e517e50826193877f11de225410487a71a7e34bcad742098f4e225469f8d1304123432471c7a7165d0e0e3a992b7192e238c1c18c6318ca31ac4f28c60870731fc3a992b717720e94190969d0705238e5da8bbb176e27945d9438397ea1dfc47783830ad24abc471866b194d0e0e657838319552ee63a992b72d3a32941cd83a506a62ed45dc8bb3043e568a652d69d18fe1d4c95b877f0f4e23bc65895191951325e3d38cba97eb32b4659927d194919ee3a9806f256e08d43398829269e0a4433d84e1019919ee11a882912da19ec1978ee50dbd19ee11a96568a0701ac1a9822d1cad049603781250db10e0e2b695ae841319acb364125ae0a08d410483bf1fae0d4a060c0c119061d7c64b40c18ec21d8c6a0406f8db20304a2183610cf608e4693867b2a0203041a5834f28861d0c1b0879b24220e0c19790f5019a1d4c3a496df0e8e1bf4379812528965c242818ff10c8601bc277843317ea352c9f68a329fe354040f9843f228e464a33dc0c1065e0cb43a387430e921d4c414867b090e1b7a7ebd7c7247620a27ccc6fd28953afe75f92da9a6f1dfc47788951a6e5f6468c4ebf874a5f02752c82909061b7a680d1bd1051030606086d897c7155c88b40c1971603043a98be30e5a604cae886fd2a4e4c125f1c7530dfa00925edc5d919192f265e48beb17c617645ed4ce18cd651925bec5d916f9030606086d882cb10140c240c182ca03041ac8925171710ccabe49258ea61a6ca93490997161eb45c2418b9fe234020b2c0970052006404a80cb01aa254c13181f5222e0efc48793ed121103061ac821f02ca10cc59d8fc906aa0efc1ac80c102ca3af40c5870328961444976418b8ea6190c37e878e82cb1b640608355073624941ac950104623f843a981650e3e5054aca92ed005e13c422e816103161e5467090cb0f4e3a92670d5011fc23384752caf714662afc5538b1f1f3229c2670cc7f0efe23bc45687a716062c7455e93751461059698b96cc81830d641aa83bf019a030410f816519c243347eb4ce187363f5c63f87a70efe23bc3d488c517d2354c6ac8fe9184105961ac875306aa0efc7529501019a030475e8fe107361bf40b2867309065654976874b0b5200bc27897090eaa175c0b0818b19c22cec6a587ad17d632346ad94cf1709352e59d8a7122221eb45f58d391972352c75f8b8499c31dfc47788ad0f4e1ea45c18d371a92338465b4ebd9d7a5052060c6372fa618143a08adc802f08c411c801721c2120c0605443abd2580aa1bc6730db1504609e9436a74f28c49aec7af143d353e6ad93a71a712e265c48d411a9e5b046ad4ef588ce2bc2178c3d905e20f4a682c5fb00df4d74037464b8c963412379c6f90de61c7ca0a49a18f5e1eb4566491f923e24244d0892296273b9c77a800090cb2a9c55f8327154e2bdc59b8b13160a1d843bcc66b0ace51a2178c3d10ef21bea133c26710ca0bc24f3c96d13cd362614c85631b114f5637a86f70cfe14129dfd1890f354ee60c481d50f353e6604f8f98a74300cc23f81130b9d2446488805106fd4d3e3808f190df21bd400f95109f3305a47cc53198ea6) (ReplayFast.packedGroup 6 0x5c3b883291dd615bc10b844b081d0826106867b041a005cb7288f3043a4cac104930308490836104821d002e1dc4194820d00ae0d441ca869f2b41083610486d9043a005c3b88753090e0b52104c20d002e5b9c488891704123334a97863921ad082600b821d2dce333498f841122ce08241bd88272ffd245e00b821d2dce33342ff86de92231a1436c821d002e0ca434a8eea8d0b005cb7396408b2f5b94666421daef60872212c7710ea61b6416ac673213e20a210ec753002e1dc416a821d286e58d210ec6d905aa08740a080593026219210ec753002e0ca416a84251d86165c09e8135043a0d4411686851cad08763a9801706520b542128ec3027a04d42cb96e511e6386c685825b043923ce04c80950196035c9fa468581aa057c7df89b4884b0b542cb86d9027a04d400b877106521d4c34289e7046a5c142128cef2d19165e00b883d0b2e3332456cbe328d5165e00b8637107a54bc2cb90d690cb5f1c87a88288d831d4c9654597802e20f4666801706520b542cb86050d824fe4370420d802e0ca41064827aa5e5d1c3a296e721de1be43c690d68ef343bc9764713af8e19ba360c6050dbd15c620994de88971d4c225447797aa4ca2225c6c12c8d103eb3a879885ab005cb739442841b4f0c36c413b905e156200bc13b002e05dc1958e870ea608347ea9657077e0b5411a840f08950b5600b820d1faa333400b820d1faa0efc743813b0ea60b540bb81310ede0cacb2b8fcd21ee4ebc370420d841a05dc00b8e8702760b54147832b0ea625e4ac88675081f5a1436c4177802e103c0bb871319990b5600b967905aa04ea207c13b0ede005c1958e870ea608347ea83d9077e44bcb3c80572e56045496b85711f99083609d876f002e083416ad57b077d08361958e870ea644bcb3c8057041a11fc72286730e9505fe87293670b9d05de0bb813b002e3a1c43286bf06560efc897967904664b5c9d4417782ee04ec00b8e8710ca1afc3b7832b0ea618bc74c85772cba1d2c2078671137505de00b813b1d0e219419581772e5658e20bbc01702760cac74388650d7e48fc3a986ed29420efc87b840e8277005c1958e8702762eac8a483fb02fe05ec0bb82d5051e4dc49ce876d08ee1b622fdc5430f3905de0bf8753105e005c09d817f0bf605dca609251287105de1958177273a46bc3b68e8703da19bc48b86d88bf704ec2fd817e8eb31e9c529417f8276005c0bf871386560a4c5d5417f8276005c1958bab02fe1c4c00b813b07f610ec5c594c903e60fec743866f0f391bc65a58bd3013e2e7224ec7a719fd05fe00b832b02764f040bf8b8a856b20b474082691d1d05fe1fd9149137a108c1f680e1019e3d2209dc01706563a1c3a9813b056a595c0bf86352d8a0f648a5849d246e48c437895f6856b333400b8e870eb2209c119813b045a48c415a832b0ea64344a1986d88eb30ad400b832b081e0ad400b813b2b7e27143b686d8881f0efc79c440d92224f02178c67925a90ad66668827124a04ea0c5cc2519aa30943bc413b999a062c09d8753105d04ee00b87530316586c207832b2cae05dc743813b056a0f4c20690e70dc104ee00b87530316103c19596571d0e0e046ab8759027604dc4bc92cd224639147b7912b0b920bc2207cccd002e0cac0c596570ea61a6cb0d418b802e1d640c5882700ae103c3a9876d2e5e22b4ac686ad28e122b61958e870ea601ac09a95088317103c00b832b0eb25cac0c59703104f56fc00b4759ac72005a0c5c6d1031511de21284770dbd103e00b83bf225e103c33dc2350db1103e666801706560efcb3c972b225e015c72286df052a1bf47438753004a4b5c1ea840f21cd19be38f871d01cd19b638094be802f5dec00b86d880df409c21d401780de005c31a8f98802f005c59d80172f76246c066806f1caa19b4771806f0ea6613cb0d466d923601bc2fdc0cd0aae153ca0791fb063f1e7438f831882db014c18f40178f5205b4bc18016871b1e9cac343019cb24c445ca416d923603340378e551dc6005e00b86d882d7327c0664017923603343688b7100de246c4a98017019a12fc8bf816b25b619ec2fd87a72b0e05b43d48c2082db52bc3d48d49191627dc4fa824b074a15a43ac86fd1a8a23bc4798895115a209c41188d9071a457c4f2866d0cde011410f816d0f6e09f413f87c5060201da4f2c6fd0ce615a430f838d09e21bca2fdc06f12362dc44a980171a3105ae33980cd13ca05ac11a971510520d3410e8ee4802f033409d93410c7e58142fd801696e301bc5b2c7531ea1246ebbd891b19992796b9c86de923701bc3a9961b12131bf436c48e5a7ca4f845ca406faef601ba22fc4032d5101be36c9443019a117c24094d500de254c43292ff0ce62794414919b04724d54959445f88be2ceca21806f08be033447284af12365eea44bd6992fee0d6222fd443112e2394484806f019a12bc48d87a72b0e332422f491b819a17fc43293250b992426037944311ca596c06648e5912e1b62470c40521cd225ea2180cd00de1dbc44b86d112a62384066876f0ea61bf4339944b0c8615dca50879b065a0cbc9088d4d1dca08e441448e1819a1d4c2b785fb1d9604f409a915926bd225e98f886512da5f2a432d31f080a48fc17990e701991de61818c0e8d0b5c1436f464b850613c497644878ade)) (q (ReplayFast.packedGroup 6 0x20748ab884d100e35245f48569033605a48d5943d049206fc30f93ab08de14d440a436581be57b44df877d0f4e332446a85dd2d36351439588ef18f645ac1b28ad68bbb2dd45b58b7b0bba2ee46038d448a031c1c31c89bf0f1e1cf439c850080eb55fc06f89bf00e91df679295aa841b083420cd29f01bd083620c881b01be1dec34187a70f522e0c6678d190dfe1cac3be90e32f0a5c3c106481baafe106606f898b1036274420c481b941e037c4df881a941f262c06f90c713a318e494887372739262e06f83611316206c20c8a0f0f4e305c3958b529037037c31c881b0f4e23bcaff877f0bae2744af6498b86c2037c03ad0c700ea262c507c6390bae2746a7d969a93171e9c6a28c3f189a23bc2b4889523ee1632280c293274a48ac9fb930681bf1a0c06f442b941e3fca06fc77b0856037a24ec32b05264ea45d997ef005e061a1d0c7a90939037e06f83a12ef6341a1d0c50101be262c1d08c7893172e2c10f8c790646262c3d38d028a03274406fc7ab0ee61e7c06f8b8b043e1decbd387a90f4e1404be08ccf06462f8a280cb8b18ca140246ac32518d914065c5821f0f4e1dec11e95ff174a23542808aa52a0a212c47a877f0e2e3a0c5e845019a463254621850091ab1e9c4c593e50646232c4668c7b1136212c2368b7281bf23543cf80df18d62e0a06fc0df0742286a06fcb8b043e037c5ae8b5e81bf037c5aed5050f4e211c464868f08da2dd206fcb6916c211b43f1868f16ba232cabd889b01be2d8a635cb8b18cb009411e48d58f4e2d6a19bc33711a9209e3cf882698c754bc3b8866f0f2d308633c938a97770c8c8c6477d8efa1e9cbe08c2117763562630c5dd17b93166114809f1e093146bd383ab30210ba6b4782e88b4f169c7f5972d0b4931263a691e891ab1a0446a4c3d89123d0233fc39f2dfd13f633f84fc88f315cc23c4c3ba5e2005a61cd56b002d30a6abc8016984b0714883498980a22622447c88f270128760c78a1c983718c4a1a93cc98271e7cc018da6981f1e7cc014bf58f1a0af45fa81b0980b20f415e961a97eb06d408a938e97e718446fa4beba9ea1e5a5f1c98b2ef635625e8c025247e1e741ee8bd1064a47e44c588411092215444d92e322aa34fa1b2c22722d60d948fc96ff18512f6e1fd8bd38526161a5e8ccb50bba32c25ddc22928992ee62ee856729f92e2eaf6977b17152e96a40833d08da1a3c466884b17492ede72a863b2dea48825d9c07d24561412012c7510e0200925d2d80306912e761138c04932712bc2ff8992971b11b4347445daf9211725c5cb7d17131dec36c48678f4e47da0acc15910cd2e16b5c86668bcf084c2f34b8188960ea25bec5e32bd12de68768a2896e704a43994b71905a0ad47384b659caa439a46cd3eb29ee511c46c45c58b8a20f25a4c1f10c763e724a9d6351df923669b3838e8bc7178ca2a95ec907b07c431d95a92811179e12b80088bc7112c3b985e30f4e2a922f1c5e30bce4b6a3aed5fd2bd1178e37e8b490bc5179e3bd85e30bce2d2c41484830dbe5dec66745e78bc6179cb1189530ab1179e2f18b4b105211842f3883d071a1d7241ec6fd18791d763ae877f107a23bc44a8b650f5a305c46c8c1c96cb306c6094b4b8dfa2d263a7961a93a31e9c61c45e78dfa178c22585e726921e9c61f45e78dfa178c3a7961b089627442f38c5093a3112c2f186fd0e9e586c41484610eba1dfc477889511b252fc62687ad18911cae094872b26ca1dfa2f4c1292b765bca2f1c9530ef61b7c2f1879f0f4e5dec64e45e38ef61b7c2f1844b0eba5dec3d3877b290255bc62c85e913a12b5e5ec96f31691178e2f1843293cf0ef421f483d8eba51eca8e45e38bc6120c41445e38c6e096473f85e28ee746fc1d283ab14e9178e3d3844b0e9e20f433895ff14a2279c42588f50efe178c763900d0ee65d124f3ca6f1516547455249e58e0a0b224e8c79f13a22e3464e88ef02523d5a4e8c79f0efe32741d08c5a938b1e9c2f1c5e315cd26d608e94a092a7138441449258ede589ca50491b91b226645d249178e8e19d433b964c9223586c66748138ef6005c409483d8ef61b7a413c77b002e576456b444b8ef6112a34fcf731c5609b47b046858f4e34a49578d068cf758ac52a459783923aea243c0172bc1112e00b95e10857005caf6442581ca5242209c017199d104600b8cd8875b04c41948753045a25e49c68bdf2c590b1604c90510f1a0b12182ca4d075a2b3a10ec0972675005ebbd801684131544370417b812a032cb1440178822005c104821d1d0e54fca6e817b2a8e1b6210ec209002e104436c83050ee20ca43a99583046a08c437e86732f8e20f410e92372abe1d2c0178131023e0e640918d89082655443209594860b1dc419487530c76586c38086fd07020c1409b8351047e49c43608029072a57c42df94fa860b54bc31d955d268e1c7ca01418b83160c12208c0170b2e1b645b28208881f13a436f42d5a46210aa10ec6fd2f8e4c3a104c01704124bec10e420b8e022742104c20b0412087435b923e84170b5400b83290416082410e82392f8e47b2105c20b05ab082410e820d8cf21c5cbc8420b843a005c19482092dde1dc43a982d50d09082600b8209041a082c8bc9238841b005c1068209081e1cb4925440f802e082410e93b106f24c7a106c209043a) (q (ReplayFast.packedGroup 6 0xe9c5624b69943e285205dd267198901ae1cd806b170602ec3b59167265608b41948b6880d70e6c05d8b8322ce4cac116806b0d062e4c995822d0466459c194874d2226183c23f90d30db61dac3a694330d625a4a5c9ccd1170b0ca43b580cd16d327ac36982508a072c4455e9007146101ae3b5839b16d22e0c066839b01761d34194806b0a0615cc8b381350d061b6ca198cd097071fd4a2a8b6097032954b178a8e8feb1fd43d087ad16552dee5e08b75a50e2f0a5b5cb6b173a2e6a5b5c22504522ea25a0d4e92a66089460040bb81762d045b586d307361dac5b0868313d62d761948b6f16ba0d5c1c08b73abe245e4a1d839301c2057a5b7c3292656459c09b813124e257c25b5c76b07362da63048786968302ec3418b410db65554bc14b6394ba0e9c52b4b61a36a292c56683a71509287e50f83a714312d7e3d88a3e96bb1cb4128c2512cea5254af8425187260e44128895a968302ec66849bf88d64a1c34795c31a6502ee3b58683073602ec19496e5019a0e04b8389eb2be121fe5258a47149e290443f8a4293370ff49a6497fa8aa5612143c76b0e9a0a1c1c7488ba052100435b8b428e433d7413d8e208bcf0ffc0ad838e84eb09d413c8e2684d709ac2f340bba2ca02ec94987f28c9319e432480e70e421b32413ca4308da29122f3d16d24fe3992135c27504d609e473c4335904e179a05dc0bb066a1b4c9f34395ac9e0e522dfc5bf25dd179e51b822714ad0cd61cd80bb0da6266cbb440bb81760b8e20089708177459434186db0c12050c27284ef073627ac10a823d0176007400d805d05c6494491e910b2d02435478d815f2d7a501a171c76b137e57c43a385e70dfe1aec21f40bba2ca1a0c36d860902861394277839b13d612fc10a8421017648f492c8335030a057c21c83fd063203ec33d8683047a00041718041104e38847a28edb2e763c9a19ad23d24b2494488591650d061b6c304814309b21394277839b13d612fc10a876b0e9a0d74016833508720ff4b3a83191d825af407480fb26e619ec11e888b168238847b28f631eb23dac221897e91174c4c70b8c551c26222c7a140bba2ca1a0c36d86090cf60e6c34186db13d62d847b785e7086e459437f80bb0c12050c10a876b16ba0cccaf8821316bd2d7605d81430ac62d7a2f3c76b16ba0ccc2f395f096bb08544df87db01c22d725b0d1650d061b6c304839b042a00b44df963107fa0ffc2b1899b087e4c5433d814316bf1a0c11e82e3104e47c24dfc2612cea3aa228bc019004e032c06b8099137e145a5aec3fd16852d2619a9692842b0cc41fa821529ed17e62fc8b24968758c4ab64ad78c0e4592507c3ff2a3d27d63d68b3493cf1d143a48ec0918b23149f249d18f5e2b4243fc46910fe473a4e1d2df092616a2297d1291bfe14ba4c5cc53188e3102205c33108164e9215dc6830576262c00c8029047e0e6c995898b0ef6556415d839b0f3e40d4200944f086d262e5c082bb0d06314418796e51c8a4fac19484330736262c4e18f39107b477c9cd83ff230e20f24e1c68305762e042198c512dca0c3c11f82112e0e0e6c06696e7065218dc3028eeb170a0e3c1fe83ff21cd262eb72830f047e0844b83839b06521d4c3bd946d1d821dd436c4827845256b240ed2871946401c5b7481b979e2f749438be4902b1dc420592e48def1a0c5c946858f42600a33dd8030f4247da215cbcd08d62f6215dc77b0d060e6c342867b002e4cac119822d0dee033415d85ff2bfa10ac36c42bb8cf60e6c99586850dee033411682330ef6005c34186d90eea187c15d842b8856205215dc63b23be4e6c0f882bb17ea512a40ac775073620548b3441b8652009c06a841b2a71205e3ba881586521d4cb6895a10232540c1c986b70d7a1ac4bc0472b8e022f7c9c046f7904e19ee3bd867b2ab11a163bd841318a119eea2a967a8c3f0fd497245ddaf1a1be438c966e8b8b0fd44e14587813245ba099c13317f913f618895e886cb192400242bb83e218ec3a99527243e0aecbab94a68623112c03ac77300e909263a096f48413468421c407580ea4a7c124407580ea09243bd868304120d94188845f8c821c1c956939d21e602c49f481b1022a13f4789938e86cb01d41b28683049208243bd86e10c82579c0f386d908be4cc21b2c77b13ce08241b2810908060c6227ed2ad0f350c4632095e703ce1b8427e8311266113f6779828d266113ee6c188f11b2111be5a19407052e00ca104c77b0412333a1d0c1132b350d963bd9126841309243bd86830411092603a868302ee0924380934884931dec5c5868302ee0d94124846f043e55fc3d387a90742346440b8cb688df0fecae982ad0b0d09263418177171601d43bd824926920aec9fe424980ea1a0c0bb8b8b0ef609221b2c77b199e0d942eb95fd00e90d963bd8365199d1066018946286ff586498343658d0605dc3cf87a72bf60094342424983e218ec1de96730572477a106d21f2ce5066e5a485c5184d05de11e8b8a80eb066c3cf80750ef605dc33d419b8ee601d2057cc5f1e7101d603a95e881571bfc149837f015e02ac27e8095265e3424bf7931d0cde13ec37b40df864e29d203ac0750ef605dcaf640758832083403a95ed17b6037caf6829b0a0e1dec1b287a70f525f045c18d19199227d465b872b02525a9c87188411092) (ReplayFast.packedGroup 6 0xe9e5238a81074e2b221cac2bb102a2e021c8ca4f15a20e9c54442bba8aa0aecaf042e394622f1457342bb857601f4011935905c60e6c21f42e380fa19948b242bb80fa06cc3a7870308ca4592143c951050d06ce15d827900d62cc403e806b0736222c0d942d58f422fc215dc07d0db609e40358023166109e60359000817302e4538427580d6359203ec27504f201f213ac7a900f902e657b8143208602e47ef8a3280fb01f459487ad04e909e654283ab14950026339800884eb01f459d425d80b600ca03ec07d16c1096e40b8a44847f0e54760415b8792290203ec2e302b61b3c03e415b82b60e6c11e86d5047e056c11e869b0d2a0854a2a825b07fa5054004425b8736444421b423fa7ce10fa0adc15b047e1d348b28f8f0fe5056e11f86d527ce0e6ca2a9165087e35cc0ad8143256a082c119415b847e056c414423fa8aa01f205dcb870176315a119c2750e41082eaa4980282b74594349876b0e9a12342ca847d291d02ee0948d2080fb359c035c27900fa0aec035801714261e84504407d817609e4194806b0ea61a0c1cd851700fa08cc9959167026e056c116820a82b7459c388813702624cac3ba8329002e1d4c6ab8e45047e49c4a81839102b6096c0ad863b0eea3accb2785c729f20bccaf9930884b703341fe8b64846701f428b80bb04f20ca40358683073609748b3932b046608b423f825b2b42264c370425ba65608b4119825a84bb01f428b80bb04f2097413c839b0d060ca479c425d86524e4a12dcff30dc101f628b8775017609e419487530d060e6c33c8ec10e96097412d85652656459c31d8131026e2dbc4bc83ad05aa1c045ef872b0bba01f438c82b313b2274c87481b08acb01ac13c83290a2e1dd41cd87530cf23b0412d84110ea60ca43a5830f0d865b9a28bc06b0d061b62281c13528210e3e1c796b9087102a6324871903da02a4282914f0aca10fa20dd4f10d1d0e4e1fa82c591b21dd49b6427980d65564a2a82bb00d65782130c3310c3e4fac1fa8775288e167a05dc06b057655f2035c06b01ae035401380290ed61a0c1cd80bb06523a1c0bd826104f2263c0af95f1067e0e4c35b8b4e84f30984013801900524cac11f9167028205ec1624261a2e200a40bd832901ae009c3b5841b2be249a4346417b970a5b9a05dc06b01760e6c3b587870c0e182c28b40bb81761a0c03597d50196006488b80d5012a009c04b8503028a09840fd817b143e3b6c13c8e1284c301ac1cd826113d6558a130d16500d6140c06b80d500520e6c30786d304c22d0c20087f48a0701aca2d8503173602ec34197d501ae032c04d8095013223cc81b831d16c625dc7fb83031e0e186c82f4503a8aa1fd205dc90f00d71dac341839b00d6263c3c3860b0c0e02ec194833f0ad24d1c215c0cd2c1d02ee215806b017618bc1cd876b0f0e181c305874d0d061b6c2818817079211ac30e86f710362e04a97934723921f7c39189d901fa031c106c20d02e5206e28188158f4240da37bc06b07361dac3c380bb0c161a0c36d8503206e263c3d08b81268e57d42b4461d8d0640dc11e8b63062e0894181905709ce09ac35b93472c1d140e03580bb0c5e11241cd806b0ed61e1c30586830db6222c10a842b0c0e263c281939b1336477a281d6130bae0cd42818a81250e29ea281c5030f42207458a442b87361dac03587870c16263c34186db08560ca42b49347019a5f7a2b4c76b0e9a1ab435b8ec0885710ac03580bb0c5e1122215c06b07361dac3c3860b0c0e263c37b868307361dac3c3860b0db6181c4c7888b085615a440d8e63250e1e845f04569973e1e845b5442b973a2f621e4d45915850cfe1948b5d22ce0944116932a81770e6c3b5806b0f0e182c34186db01760cfc40a806b01760cfc1cd876b0f0e181c2eb898f0e9a0f24215903728aa08542b48a0f180a477a2b4c56923ee163444991570a0618746264503844e140a30ecc4518b630c430e8b5a885701ac1cd876b0f0e182c2158683107910ae03580bb0792515421545698ad2159c584442b87361dac3c3860b0bae1e8457587a10736263c4df8227151d0f26035839b0ed61e1c303881716065154583433f87361dac3c38607131e0f241cd83290d060cfa1e4c39b0ed61e1c3058683079210ac81b883d8f42499c5c0481794fe0e9c56343c98d0608f41cd876b0f0e181c305898f02860f245b19037062e287c11283031eba205c53f8a81250e4ba240bc3a725610f261cd876b0f0e182c34186db0c0e175c4c7821511160f245b591f7160634bc2c68899119256e434743c98d062c1c3d08b2125e62e7c8af89bf113a328c45d8c36817701ac1cd876b0f0e182c34186db01760f2440ad1672e221dac3c38607102d0f263b587870c0e0ca4341898f067f2dbc79c40bb80d602ecb88806b07361dac3c3860b0d061b6c30385d7131e25fc81b8b69148a2904235891b1132224c46488550f5e1a3c5d1833f0f422e0440a865d17622d141e440bb87361dac3c386070c16263c05d842b0def40dc52087af0dee2dea215c215107902ee1cd876b0f0e181c305898f0d0610ac81b8a450f421ebc05d86f716e910ae3b587870c161a0c36d86070bae263c10a888b174a2dac5d48bd9177a10ac8fb90169117263ca97888a974b1e845cf881a973b1e845ee4b9b94922a0c1d38aca9727)))) (q (q (ReplayFast.packedGroup 6 0x9e06683bf004e1b3c933842a8247269cbb381e90ca9035e17f830714dd035683283fd09823a32013c123004e036406586db1f261572013c0cd077e1e1409180cd1d0e00a41318019004e036406586db187a1572013c0cb01aa07d406b8415004e058400c8141123d0b8e79d8a1a8247048c36d42c1ae1e409c16041c38036240a091c0cd077e1e1417181c3019a0efc091836920b61562091c2e30386048c06683172c0a59fc06683bf10c61a74b1b835911f2272c18d838e85c7070cb028123019a0efc02c834d0ea61e0c7c99338838703341df8785024657bcb3f82e3019a0efc3a986730dfa45fc0e182350f06494c17685ab27860f7c0b982c70d8e5a0c18e83c9019e4daa1efc52b279e0fda176c5a3213d070e091869d019a0c5c8bf8673024659fc17183bf0ea61e0c0e183df2782105c17681f911f242e4bf6801320610bb69e086fd0ce61d4c1ac8749065a0bb43ed95cf2a4e10920e1c75324761224b4680cd038626a42ac43df80b21e0c349958c872b218c3c74123824603341df86fd2c6e4982091c0cd077e1e14091439181a24c32091c829047208c41a583ef05c603341df875302463fbc3c186950d361d2c91b878f072a4f6c0678c6e82470e444148239046210441a583ff05c603341df87530ce61bf43c1874b246e1e3c091841707be1f6c06880e10e2a02cc8728ef71441048e9ed80e1019e038c39280b3082618e423781f911f2191c0918fd2882759bc49f4411a1c216a21cac41700261a5a172c2e522b50b8e1ca82e307230d4441442e3872a03341df839105c63e4c208869b2c6e1562208cf93122e1a843c693c90ab10b8e1ca83ff019a0efc1c887652f5e1d4c414823907de08c434a834b246e1d2c870841103f223e42098c3b21ca01943eb935d05c5104e9058654882320a411c82310ea61a543b2874b21c21a6c91b83ef07fe5ebc06690eb2a02104461d90e522120b8c9ae87d70f5e585a208c82904620ffc3b28d890ef10ffe9e182350e8e054a1cac0cd077e1d943a986930d3a0e541a680592d1a58d44a28f94872b03341df839107290ff615a9058879303341fe43958d3a4f04349967f10c60e4cbd78765019a0e5474c963727723b141ff8411079246cc49943c9819a0c5c1e490b91f3e5fa2208c66315b90ffe1c983950c6e4f221fec3c91f3e4e9a1e4ca41148e293c7268a14872b1a74b3f80cd0ab2416c4a2831711f242e41c743939cce5be48ad4391819a4b721c7ca3f060b1ebc52842799f0638a42618f8084eb508c3cb42618a861a3212dc5430e4905ee31a862682b35e7453840a98e82279a03ed0810a72421a035d1f730061c2c365400980125f1c004806b129d00260ac800900fa0e6c054867110764caa054c00900fa0ca43a981592b8e0e6c1ca827900ae05ec035807d01520564004832904f2140c57f839500ae09841cd898f0ea60e0418b92711c36540cb2786d328d62b8c12d8e850bca2c8a12dcbc70f5e2fb2054c0a900fa0564004832907360c3cb7287532b8e05ee1168f4f00661ac412d40a980fa056400483292dce140c06684af07360c3cb7287532b8e1ddc36097072a2a0e047228f390e8a15dc2f385c529120ff49c780a882b30e6c03e817b00120e548b380570462056441d417b82f60024035839b13e209820bdc00900fa0e6c06689eb0db100260bd800900fa1b3c00b827482f709d4035807d02f609841cd8009065215a4a384275ac1e05ee004807d019a1b44a2a806b2e9601f4a2a806b001203343698d64801301f41cd800926560ca48b3813116e61dc4af6817a84a3175cafe82a482f701f4004839b265605ec34d839b26560ca48b3813116e61dac3b88753122105ee1cd932b0652459c0988b730ed61dc413a400980120e4403e400984a20e6c03e817b072a09e434d83050462005c3a984132a4e40ec1c7839307fa158c004439580fa0e6c995439184a21042182c235265509460bd807d0736094213cc07d06520e6c1aa42518ed60ca48b3825104624caa0bdc07d02f601ac1cd813504c30c14598413586521dac19f9167026a2dcc995417b80fa05ec06680230db105ee1cd807d2dca5154130822d00d605ec7774261819a0ca4035839b1e721234777407d80fa098403590010daa5562130cb8300fa5154011967b2bc101f62b2806b07362e0c130898f0722556403e94550e9e1c1433885950b3e0e54a768237079215e42588f350736263caac806b07221c143a7878f0cc210e42df93bc84c315945c1807d00d609e41c8874f2c3a159413c955900fa0e6ca2a806b07222e0c3828261004a240430981430b2a167ca76823700d60e44aac874f2a4e0e6c2298439087e0ffcbe181892115114eaac81eb08a5167e34e8b8b2bc11656382874f21d509e603586cf04f22cbca2a97988acb1b7c1cd8b830ed61e1c36d807d0e0a1d3c23245178c724a92246c60922c911feb3a964722b511f658987d70982385a1e4d33521a505663a787450cea05621d6cc0f20850e9e11b848b105105663bb933502b200ca1cac7050cee08bc3504391a9c62cc215dc6332549096e3bb8b4883671eb469a415b8e9a525a03ec07d0ef65564a2a967b00fb01f41ca8771057606cc1cd9559131e1e1c81983a70c161b3c12d815b072212841e4975307590f2603e95d103650eb65218b9314f9) (q (ReplayFast.packedGroup 6 0x18407e8f0b006e0234083901f01d20974840853b0926421426292410f86117c440449384ba420429d810920e60b4c0818e7b00c203f4785808d020e407c07484df09261f743e886470717016c01b869d0716355c14d80a513fa141c7b885a10821191e0468e7b006e09ac8dd4493820e407c22fc1bf210d0e2e24988db0a0e271c7b8425d821241cc16981031cf603f47858037011a041c80f80e901a6032c6e884cb089a5c9c89d85af0716170c2de90871f6e14f40df91bb0ffa09ac085912b04b90e2eb9384cb01a6113489d81031cf6041c80f90850b5e042483982d300c203f4785808d01d2033c84386590a7a06fc96195b3031e064c30c817f1ff507b6bb7801680eb002403a953483cf1c1c22f911528a607b40f387390cde0e2a321c02f2e3635a428246278e261c9230fc6d501991876b53884122ae21549cc864b2745164644d8590891b0024553433f876a1dac06685e70da6123419f45e7819a0ee44f5430f80122a6c523830f0746033456445e38a1e43f43648559259e123cb8d948327ad13fe07892c28903172c2e6857b2515106e9d68ada88231a7424743f58252106a098c13121710d96208925e861f291c1cf8a80858b03b432d4297888a142427b95c101450a563d78a8a830f007499040b98c365b0a02ec05d042a02e40c0c74f0db102e605c878f00ba0854484405d87ea53dcbd5861d0302017433c87750662061c9b390e507321d2c3c486b72701061e1fa97ab27d60a540c3934d23f5061ebba82c483030174bba80b927d60a54198904b2f5653dc1fa82150dd21bbc0c3831928961e3c30e843b0e9e039c1f6823d06ca2e2c0c091fb199d061ebba805d29ee0fd410a8187021255120c3c0d3019e061c01785050aaa333a0c0c74f047a1d44821818080bb5dd433c877527d60a5c19897ab29ee0fd410a96111a2e060c02e86e909fe1bbc311871b27f21d2c187823d1716410c0a181819b2e36ac5cf85e680bb1dd4a7b8181090215dc198904b27d60a5c918830f2c221cec33c8d1701720a54bd583f5042a4b940a1878f25221bf411e8b8b2086178c88686bb00021bc430f81f70c4e017487380868c4f1384247461f81fe07cc30882a51dad178e9a6843a8903189405cc0b928aa18bc162c215199d02e63c5878d042a02e4b0d9455199d02e6bd593eb052a4d341fa94f72f5618740c3878b0662412c872801b005e308410a86d929ee5eac1fa861d030e006c21d82c50f160cc482590e5005e30841d99299042a20a475286df0902190c2f181f30171187691e928c8bcf2fbc6048c228bbb17740668a7b2fc6002454a45ddabc600243dc8bbe8b8b45848fe4417882e41f22cfc59f186a03342ee8cc28b570ed4013459f8bba330cb03859f28aa31ca2cfcce70b8a30442d5859f0bce33922e2c5c5272a33a22e2c5dd1986581c30e861f080a0f742e28ce30e0a328419185ab0b3e33945e58e59109e45ac42b834125c6087c14196cd05860c4c389461f92e2581a30ec5dd1986581c1fd939512e233a22f3cbcb0bcb0c0c12597872a3917763d78ce68b8b1a0c2cf86da8b7f089c1538833108a2304aa1873113810bc6380978d2e1e0bc22d5cbcb00120e7c639459f99ce1e8467592670d9e1e9c674422f846e08bc0194595afea01da281c5030e9515a655485658f462a7a281c20f129112c675585b31c8d11de84985b31f750efe1df80cd077911be03380930a664772228c1b503620454b85442b84d23a2a20ec7e10d1909ae1358d2a87ff035c1c743fd83ae256a1f9ce9b1d3e186c72941ab835634b469e43cfa78a12d2158d1992e364b3c158438581c6033c07084e908390da607791d8869b58d4a0690f5069e312219cc3cf06750ad61e7940085471fb443885b90a725fc418a41f9a32e44aa0d5cd2d15b104de09b90b482e71444b05415b8ea6114444b40d78962035c52e4137a1663f1c2d88fc2826304c409b815b04d20ad42da8e3c82b739c42da8e3a826f20b413b82711f51048e0e889708157009c276834d0246412cb7d83510f0a1e0c01386d307721d4c1b48393185230ec22990e70156056c09b838f07e642e209bc13706a21d4c0b981a503564f4c19c415b8ea6114c8738f3d03f242e41c2901907fe04c41838acd0bb22b1a055c317015611da091c78307720da409192030ca9048e1b482a32df60d441a687850f06009c1dc81231e7a1b4c215875308a60e4c85c83fd02b60fce1f984b102620f7a1fec42b21721d4c229813708de04c425883f307fa05ca258c30305fe2b4a237cb110f5a2c2a1fec1ab07fa1e3a229d3432b390ff638093d082470da415187850f060ee431d81230ccd04c61fe85b51f5a255471f4123ac6e04c40d3812288571d4c18b949708ed10963d08b10882321f448243f78f422f92151d1f505450fce2088a6e8547009c369878306d21cb413196fb06a21e141dc83f73026567434681f90e5a1d4c38f932907e60e3c85c838520320ffc0b98299054610463d68a6887e70fcc448929087ff5c0458543f7804e1b4c3c1981306d2567439682632df60d441a681270f0a1b541dc87531d32448c3a58669256e0fcc4b8933d02e636241c790b907be0a8c5358a6314c2159c92d42a39c2a0a8c2da882c87bf2c441e4c7af15910da61dc960e8637148c3c742ed8f5a29420f4c5232695) (ReplayFast.packedGroup 6 0xd406dcdd102e500d60ee8675014a00d44698e7b2106077425f84d52102036c78586490c8d036e0a7907f014a00d44698e7b01b6063c0d3901f03fb146484341e98596039a06dc05103d207f401ad083029e41fc0ee84bf014a3edc27484d509da42148408e7b0b6a00f406d86472d9e3c2c43b887b07c244d43e685071cd649048ea8ffb203e18640e6803481b7053c83f803d03ba12fc0c792c51e16069c0d2901f1ff6036c920414f89c20772008c8710fda128c008814e83bb17040f485eb03ba407c30785af06d241fc05296ad1cf600f412790810bc61b0e3e1887100fa4bf22e0c0a52d5a17020eec0a52d5a170436186c7019a077451046c78d8607a40a146c38bd602947648e7b01e21b1c7fd86c30da21f0c43485590ac23b5484385412106420428396908da30da483f85eb1d9239ec01e85c100ed1b0e1b4907f0bd63b2473d803d031e1b0a363c36920fe17ac7648e7b007a063c0d286c39e161aec05187d30f8e170476c46bb814a141c28495970722473484145c186d202942e045eba10a07a42f594490d751b0632c941b24811aee84281e911f11a5e28392d286d315641b481e90a460164a7796668c1b07f47db43698c1a42040f48dd10232044c08a914d1f6e3fec0e083690b5e39ac8e39135101e1a5c8429121124a17443b48cdd0d7639ec89c901f0a4a3c2c0c980ed0f4a077a35dc7c9098a3b642928f0a8d2f0da40f481c30c2e37443b486418d2658d21b4c1e902263edc306908100b20da4307908486d302942da859f098a0da2306c05903d2374495086412b96045c34b8671209e58d43b38cf30c191a5e2268cf68c8307a402c844d09224a843208ee90d2e07a402c92a10d260164950844d09221c0c6e896350d723f4234bc1e900b24a8422690ab028915ae2d9908687c7478473d41e983d215640f4856b09d2160c1f1467789ae39ea1f1d085097e420c27684d51cf642041f190868ceb13a484245f3aab6421a2b5c1e9014a14fc2af43e3888e16c4355865b203e0f8c7854479af2e17ca1b4c0831cf507a6052856b03d242042a089f908f223dc2b7953083d315ac842858303d2407c1b4907f0982110c2de465b898a191a1b4c50f210607a480f856b210a160c052865b098a0da232dc4470b7b1aac84341e98ad607a42de464b898a16d4323d7ad1db116f6842907f11ee4f642b783ed2d72421c7fd8fb70b6647ac769456b8a0e160c76485a11cf641fc01e856b0b7a42044f7893910de1f342f1ced900ee3c2c079918120e516f6269854126a515ae83f8ec91cf6029480f80f10b7a15ac2e0c24f13dd16f6078856b007a01dc3e187c50fda21ac49c8471210211040088541096a16bc2e188df1f6d15ae01e84bf09a601dc84087c510d624e2277d175203d0e2e0a1813f023216921b4d0ff1cf50d3e84284ef069b0294043411182223eda17fcfdd1ff50a7e26c85c10b7a517212ec4d908aa3ad2074c197234e5ada052c0e91ba2042407e8107020641cc785901f1cf6023401b806104ba422405283b100ee43c482084bf08be0bfc742829f210227bc1c5869d1b1e1f4437090710bc60b3484185330fb90a7e12e9089021241cc0818e7b01fa3c2c05290f1006e03a403b82ff1d0a041c80f845f097e0ec482080cb1ba20fc403486b51b6a421c83f85af0b86170424c86df0db6110422c8fb7210617f42848535069a13d47b88885238e4042052c25d2112040c73d8107203e03f4785810920e603a43e187c50f8e21a43e8829f097e117c17f90850c8e3dc484380a507e241fc35a8db50932110484185090a6a13d2052c4bf1cf6018401b808d13de01f42d080592d6a0da483e9071014a41042b5927b0a0e063c0c9914d28563fea052c4110d3a141c722829b01490bfe26384c520fe0fc4840429f820e407c22f834f210a1f0c43882ff0c96420414f84e120fe10b67699086853f042483980fd1e16040c73d825d21120bfc14f87c91022041c80f85070ab2195c21697f2853f487414f86ef20e1192e12e8e6121110bfe841864b21021354841864b05fe4202325c34f210a1f0c43896cf0c9316c484342ffa1061f143e8825d211203f4785810920e629041f8907f05fe2b9a1a7c34f21061924843434f81d203f47858107203e0974844845f0c8e3dc41a784d311f51926083901f08be03a4084907301fa3c2c0818e7b0c8e3dc43e488110f860184067815105a20b3483e90710c92077c0c781931ff60454a144649821241cc083842d203d191e3e48811032e48ca1a7d08104ba42240818e7b00c203f4785810920e6033c03e87c310e21f1c1b49071069e16bc84382a312b63eda1a7d6cf0dde420a12ec25d210d0bfe181937c84bb042483982d3020639ec03080fd1e1600dc0468107203e03a429e81bf0fba22043e8880b237609747b8819713fa0bfc0ef425d820e407c0df80fd1e1602340818e7b0a7a03a4084907305a61924842825d20fe018484887c709d2192c4f786470196374402b865b1f6e19d42d785bd0b821ff4895810b006611541a793428ceb3744a988fef2252115c898834fa1060d3c9bd829b22ed196e06980cf0b864bda325ced91cf5192612e907f021241cc16981031cf6018407e8f0b006e0234083901f01d2131c92087c3210e14f40df888089270f44838425d821241cc16981031cf6))) (q (ReplayFast.packedGroup 6 0x46617382f320e6046483e4141889e013c27185ba8243186487e411981ea49aa089c0351ee200fc046853900ce195c08781c5032a02dc8428665203e03b475890c32586203414d82cb0ff605c40b7861907860a142e4952320e102de01a8f71021e14e42d896c30c3243f483f80519da6562c95f40438b5e16e4b3e8fb6806f136c97b4035816e42040288037006a0484021863721ba16942b99530808704647db811300a241fc01b90850086392c73d84c70281048605b90810a8204647db805120fe00dc8428043006a195c3e488a70242069c25a85af21ba392c73d84c70bea01440218035016e420425a90dd0896050a0d3c043006a00dc02880b72102115c9ef801f02321832090c0b709aa420208cc0b721023744090802f022e04640c9c5410c590486028907f006e42140528121097e131cb568e7a8243421c0908ffb006e421401a8657014a16cc90a87f7226a22a43e485ef0b060f8c0a0c043006a029476c8f0b2a7a064c1f0412180a200dc021814107da4d849ec81208283421c0e48037210a16cc05b908100a241fc01a8657014a407c0a08e7b007a044436087c910225fcc21095e88283012c47441218286050402b912e822300f492040b780a241fc01b9085006a195c26080b70b0604447db972911460a8c8434111806a02dc028803721ba160c83f8443210a1304b5c85bd203d02de0218035014a02dc0888f0b2a7a04847db81130327317c0a34121816e00d401b908500a241fc26085b5024215442cf4121806e052c24d85cc822302dc01b908500a241fc260849b006a15440888fb70b6a17342cf40b7814a010c1f08f0b093604447db807d016d044601b908500a241fc26080431c9639ec76c87c310e210b205bc0a500860f847858037210a014483f84c1006a195c2da92fd10ee21ec45387cd0bea3b645c591d31cf5014601b9085008601448408ec51e1602dc84191011cf6192432d40b780a2420401b9085220239ec26291011cf6113c28780431d8a3c2c02890811db21f2445380b70b061384b5240b7806e421401a86570c9217ba028c051006e010c01a97270996263cae5859b016e5dc437040b789961504052855c80a311342678119022e37442a088fc806f010c01a8dd100a202dc090803720fe01642d0844d2b964a84b5281170c721c0c29793370ce2413a01bc111014a00d48f08e7b016e3c2c01b80eb011a018402886571ba219942a0901f210e06fc12e90830a6a111428481931ff6025c14b97f3053e221444487c70fb2069c3f2429f8842420c02184f30c32108c0ea907d084e467c839429781d600dc0c98ffb012e14240df8061014a3744407880d10161f1c3e8942f034f43c481c82cb05f2039c1c290728327064c14b41a5834a1ad430a8068834b03342a08dd1034e4b647f7845908ae1ae484d94710e960cac0d241a79ba20a7c91f81a684bb00d402885410242010c6e89129131e170c8648143019a005c12e81a786560ca40d2c013082d048626c80508223029401a80511ba2150426981db08c902de052803500863744a9e83e10e0e1192028c4e900a241fc0218ec51e16168402c8035210e199480f865f1ce64b5c0a0850f1ff65d8484181930c3628a2028c0350cca407c84381bf014a478473d80f100fa13a484080670cae130c01e80770f861f243e388710546204497e8fb72fe616bc08996fb02be0ff4496952f20fa47741f28aea8087048483f80431e16069c80f81a51ff606e401a818f0cae02946e880511cf600f407881e1101e1f1c03b84bf098e27bc84285410aba14a4232405180863c2c02880a511d2010c7858051006a02948409345024241fc2218ec9210a019c0218f0b034e407c0d28ffb0372023c028818f006a029405b8369057250b48209071210e011c1018ed310e61edc469811086d3195c83980f503c2203c43a842c8243010c78581a7203e06947fd81b900a2063c01a80a50a4a13bc09082b3a20239ea090d0810cae374407881e1101e20443e3812120825d541d884c520e642140d0c96908c90486951980d056641cc838807d1f5d010e0d0901f024239ec021907f006a37441b490850b42137c23285230d32123a1b4c18f014a117c2779081098a3b641b487c889df132ca0f445f806e03ac28380a30faa0da6843881120c106860908e7b008641fc0c7803503423fec1b48fb72d7216bcb5d80eb00c2195c33290fd210e4214841865b184a186c84082cb128615044ec4369838219948439085242a1fbc3fd97430c32186c87e90828243010c880907e8087010c07580ed09de39ea021c0350242421422f8fb71d92010c230818f0cae029473d8665203e0da43f4445f824242140218461006a063c32b80a5210e234c73d8665203e06fc0f08369901e20343e387d11db2028c4f7850703fb15049004121831e02940908fb703fa0da47fd85d7008600d432b84c703ba4b1476c850721061f2429f88111d62407c94a96b90eee5db4b5d85d30b9507f60908fb7031e02940d0901f11a607f473d436991a639ea127c45f03c104862b58043031e093c43b87d5085a028c84085070a12420c2e9861906d23fec0e0812086d315040c780a50342421c80f85190cee1572127c18f006a195c89a88111cd61fa47fd81a1203d077676c80eb2635053e2f0898a806b00d429f80a50abe) (q (ReplayFast.packedGroup 6 0x3c4030803f2106421c29a81bf0126029432c82f903d213fa0a0c1412102440408c8ffb03b205b401f908301de440473d80f100c212fc07490870a6a06fc04984ff0fba195c4418fab0a0e15620b6c11b03a6025c01a80a50596039c2a1908905a60b7c16c907320fa41c41e8942b000e478a0a0c5c32e4d046673d80f1006a3dc403080e9007e420c8438535037e024c30d8e391d9a46dc3fc80c910160b2c0ef81138842044617d932920e503deb93908081df03a407b8ffb012e03bc0e982b3007e420c8438535037e00d47b880a500c200e407880770f861f24438886902a2204416581e101ce150484084472d9e191427c40efa10e00d47b88fb7220239ec01c80f100ee1f0c3f682a301dd03de843803f210600d47b8861b1fba0aca077d6b7210216bcb9340e9806a3dc40c781971d8a3c2a06dc0351ee242142c4803f21063edc0868cd31e16026e2848ea08103018426380f12306044203ec0ed01e23c2c021ccd31cf500fe01f8081210d00fe06d8f0b00fa407c01a8f71032e026c83f8045007e044c28380431cf627bc0ee408180fa407c0df80db1e1600d47b8853f01da00fc05284d3010216bc2e182851f6e1fbc07487d10cae05bc2ad40db81b6147c28e8dd10f1d036e03e901f007e044c269973080fb00fc03e8f0b0a7e14540d7407d807e4d4403e85af013a023401f80351ee2029473d80eb01b606547fd80ef0a8a11542e18c5d210e3edc165810d0392471429e8e0f211103be73d85af013641fc01a908113de1b0c2ca40db9cf603ac01a8f71013641fc022803f0cca036c4f781dd09d21aea06dc07d006a3dc404d907f008a00fc66f8507210e028c9c4828480fb026c01f935100fa12fc89489ee80fb00d401f809b1ee201f47fd819526a239ec83f804503ba141c0dc407d811a00fc01a8f71016e3edc08690870392472c1658081210201f42dc80ef2389020601f84f12252020417f40bf862a16e43fb887b25f902de08d89b8813700fc12e8f0b03760a5c29f84df049d00fe01a803f1e1602dc02480bf013641fc28d84d1053d026e06d818f017e11542a2809b1ff6421c0e280351ee2043c01f8f0b210a4afc3f387f902e2186428a850481b700fc78580b70092029406d40bf807e3c2c05b8049014a02fc06dc515016902fe8439085210202dc01a8f7101363fec087818f00a2050205bd08701363fec01f8f0b210a13c40528e7b01b603cc839853f0a2a0da40b69081098a02fc0c797a3016d02fe2d880351ee23b145c5907f0b1211e4769409b807e3c2c6e88515070a188404d818f2c663c8204dc3850c4600fc78590870a2a421404d966b039a397c762901f1cf6146483f409b870a188401a93cd014a00fc7858515210a3dc48e6809b1e423b14a79907f171616242248b7681370e1401f8f0b210e1454842809b09e2068c0be901f037e02fc07b8e7b01e2036a07bc2cb009203dc019829b051a07fc91390710512588408c40bf8cb200d47b88441089e115483f90810b1213042d880be870b00fc78590870a2a14fc84280351ee24014a4985d30a0a068c83f90810882407c2c484c10d5500fe1c2901f007e421a1c2c4f1070a0ec48434385870a0d3626b834c870b00d41c28141828241fa1c2d081210a13b40278fb7006a3dc41c29086809f421401a8f71014a073c041801b009e057c83f93b72fcd0e16b6a91371da500fe27883b1006a3dc401f9085014a03b40df81970cb24bd40f085070282203c83f88751da6420426b8384876339ec07580da870b15142ae436989aa5cc2040c545014a134c89482850fde1f441b4901f01e203b40b78e7b1e16156c024808086d3134c2a2866526a503be07580ef1cf6037483942ff89a6135c06dc0db2105091601a8f71039e074c17f901e81b700d47b88e7b0072029429f824501b6156c25f80770f8621c427080a5210a41fc76985492101094e2c48ada848b39ec05282530cae421401a8f71007241fc263858900ee1f0c3e48871114e3b4c2f790810b5e091217cc0351ee200e429f85412106420426285b1058b5eb403b429f889e163c2e94297899a44a2142c0351ee216bc2e18c4f1f6d069e33281a7203d09760528dd10a365104807866d21f906ee27285af006a3dc412e81bb0b86421c7db81c9202244d43e48ed909ce39ea12ec53f049f143c08988ed203d06ee25f80a50d9106e601a8f711ff6065473d80eb20fe144c842853f035f13a44764121837600d47b881972d6e471c40782c5210d010e01a8f710a2a05bc78587d30faa1f4404680ed238e20440908ffb008626c487d8fb70b5e5ada090c0ed006a3dc40cb81b925c23ac2021d08100ce00d47b880a5210e01f40df80430fba40441658fb703a64732089c53f014a044c73d84eb0ab9044e0899081006a3dc4052807101e204843e187c910e220440d7818f032e3c2c7628f2120fe27bc843807d08860a8c2518fb70b5e074c9b993f3239a0a4c20341af8a7e02940d384e90ab5069e32b824e824303c401a8f71007214fc0528077097e1572089d08103b200d47b88ffb021e06440dc81131cf600e407881a7101e20343e387fb00ee05c409089ee834f076484081131cf603c401a8f711ff606e40c8923282273fec29f8035014a13ac2ad90870cbe044c7858049035e02d20b7c0351ee2141c28a89c71e15) (ReplayFast.packedGroup 6 0xae01f90830056192c842402b800600dc80f40159f6e141c01f9083210214cc001901f006a3dc46e88ec503463fec0e0801520e6440473d803901e600ac842803789be4cfa015c4c50b6a01dc00887c2802b3b1402a89690351000e84381bf007e420c01a8f71011241fc02280030056005425f84eb09a639ec84080f100ee1f1c23740158056000c044907f210e06fc01f9083006a3dc4021801500a23c2c0768509138e02f43e987cf0fa219148e38151012e5adc03090811f6e39ec2a0828503a600da028c02b0112018c84080511d2e27ba031c02b000600fc84190870a6a06fc04980a51ba2030c2e182851f6e44d403180810191014600180351ee2022483f8045210e06fc01f908300fa11bc43a87c700a1005600a802b000600fc841808920fe111401a8f71008a421c29a81bf01b63c2c06e908100fa11bc04b88750f8e220c279846700a301dcb6780511cf5037601f90830a6a00d47b880a51ba2030c2d785c3050a3edc3f785971106195c34b84f281b7111428489c72b8213ca061d2d9003e150404d92a90173150404d92d32c3602d204dc52903b64f4204bc003007e420c8438535037e024c033807d0fb9010e00a803f2106022483f8445210e00d47b88ffb0c363b34400888909ee14242338f0b1fba010a00ac0351ee2022483f8045210e00fc84180971ff6043c0c8861b002a04b204bc02b011241fc84381bf007e420c01a8f711ba2025c32b80bd1e16026c07880f51cf641cc02481a0813700d47b8803f2106421c0df808920fe025c32b80bd1e1600ac04d8fb71d2e02e205ec509113d02e6015865f0cae000c01a8f71011241fc022803f2106421c29a81bf012639ec03084ff23ba063c3e3936700ee4d8c31289ef0afa4b6204dc02b012e197c32b8003006a3dc4044907f008a00fc84190870a6a06fc04980a51ba204348c8809b238a063c78585af0b72420496c801f016a445405940978056000c01f9083011241fc22280351ee201148438535037e024c05285590ac2141c2a0908100ce01f48ee87dd10da1f4423889c713de3a5c785408181e2010a015c003007e420c044907f210e14d40df8093006a3dc48428589010239ec04b8ffb0056186405c80db03a6046c9b38fe5017a130484090f9210a022483f803f210600d47b89087012e3fec05c80930a6a06fc00180811cf6036c015861926ce07648ce9378817b421c842865903b2336cb758666817300fc8418093011241fc8438535037e000c0408e7b006a3dc42c48445097e135c3559080805700fc8418093011241fc8438535037e000c84280811cf600d47b885890cb202e445180bd097e00ac2f740bda10a02e445180351ee200fc8419087011241fc04b8ffb012614d40df8003010239ec2c48659088a029406d80bd0a6e17bc45c84c111064204279854124c502f60e9803f1ba216bc2d893f32102150496c84bb08ae4feca589589051502e601f90830126022483f90870a6a06fc00180811cf61114052887110d222dc76984f30a6e4204283802b283d025e08781910c364afc00ac7eb1d99000e84380a5002a16bc0018e7b0056014479f908080a3421c2d8834e8057135c27590810b624212001c015210e000c26a90810b6219d2001c071002a16bc044803f014a00ac4f7854109761ad40019200805702240388097002a16bc05e80351ee241fc0229087014a01dc3e48811005642042a092d908ae01440d3986f031e069420d40518ab63c7c307402b806a3dc402280bd00ee1f0c165803f210614d405290b105461a8c7db802b00a2150c12d862724cd0146844870f15cd00ae01f908303a65b8c1224015817a00d47b8808920fe011401f908301d23edc00a8e7b00a2025c015908113de0b12015c2cb014a15042e192d9097600ac991907d0d6a0b7c84440979cf641fc84380351ee2421432c8589098e2b849278ada80a300d47b8808920fe011401f9083210e14d425f80770f861f2443888a725fa420426990850cb2501200ac03f2106022483f8445210e00d47b88015097e135c2759081249a421200ac0e91f6e00fc01a8f71002a042c0878ffb03a605bc0c693732c7a057a00ac0e91f6e03bc839910f2082030c05e808920fe421c0df803f210600d47b880a500a241c416b82d9040641f48448015252e265c4088097012a195c76e81e080a303a47db80ef20e60b2c044907f210e00d47b880990172422416f907d03ae239c84080f700a2037484240f7806a3dc40c781970f823c2a05cc03f2106421c29a80351ee2031c4cb81d30cae3fec0c880b881df029416882cd05a641f4838908901324a5a074c08920fe00d47b890872d6e03a473d81211e16334c01a8f71021a00fc8418535097e135c05f908081d344d43e491c7101e02f416580351ee2022483f8045210e06fc052807100ee2d444f784bf0a82158432b811303c9022684381bf006a3dc407481191f6e03dcb5b91c7226a203c3e48089059602f40ef8421220239ec0888b508113421c08c8fb701ee00d47b8810d01de12fc01f90830a6a06fc04991c50ffa03c483980891cf503de2d785b901ed046607784bf01d200fc84190870a6a06fc0498dd1220239ec03081191ff6025c0e9816d210a050430c9367031a05bc27f8657027505be04b80a50596039c2a1908905be0b64249907c82db))))) (q (q (q (ReplayFast.packedGroup 6 0x2a454340b78e061e3a054c0970e062a2c05c87ad283a2a1204bc097150e008ebcf97a700462a3204bca8b0f4e2a3404b979f0eca4e740744097812e1e9c54686d514f61b3cbcf874f015203a40bd979f08020e4c2028403151229ec51c876515025ebc25089b723ea483c5b840a994fa1e9c54680a90daa29ec3678a8914725e7c8ad8709016e2a043af825511a2231c44a88dd2b021eb43948a7f150a0c0c31b825914ad02de98f979e81531b3c5448a392f3e092c53a945501d1025e07487a7151a5e7cab587a7151a1b3cbcf86d514f61a741f794551fc228e45448a7504961a6c53e87650e9e025c05b86070c0229fcba68a80812f29dc53d979f0ab2586c74c8a1915064ee40b48e511ffa131c7ff40898cd6092c35485b506d5008e04b8683011229ec0118a7d1516154405b40898d06246425f8089151202a4545802314fa02dc0c5c63d0341022635184bf0d89008e543802301122a3402e83108113008c1fd8a39150e08548ad8a750e120224028819108d229ec36988e5151102260cd808914fd008e5458a870172008c028808914fe1eb40128a84814b1a8c36d40898eca069c0c54023817228e454380a5034a06a453f8a5708da0224384871715162a243d6818d150a008c53a40a58172029405486da83171d942c1818b01522a220d4c0b90eca2a1c0d28a7f034f062c3698a88834b02e43b28a7714722a1ca2a86090da629d43c38a89064e0e6c3b0824b27ca479c461884d117e0c041b798070b6e2a02052c0b91232029454281a38c6e068630393c88337102c53a8311151a28e40c8846914f6182454587ad150a18dca22419187f6456c384818d117a2a220c6cb9527c2535a0c5c66b2a1a230c45f818d14ee0fec3cc87090816062c53a418da8aa22fc3358a750ec20c9c3de8567150248fc384818b972a28e20bdc4bf0f4e1eb45468a8502eb18040a8c151247d05c62418637276a181402b838a82df509cb7b843a82db1d948c2865518ea199a0a8d1130eca1d3498f81452312047c0178db50b9505162e6968b0d6a3f6a0a0c02900323bc411d413d86ee058209dc41b0d961284bca412d9df603c40758eff0b723b42095d4550779048657b971d1465046e23b826d096104660b4861c82270fe421d411197f62e845c782291759014619a8050821f1cf41ec40f79ae235d46d88d8281eb5becac9817481df1e8463d40ed8f422ce2074c7af14f1037e82195c481bb1814485813d1d4600c411696f081b732543d08c98813706c425580fd013503260048773151a33c455340c3936e066c05fc741176d02f63bd8d0116f902e6bd38a8c816f1eb454240a994fe1b3c54380a92efa2a02054ca7b0eca16bc94383350e2e5dd417840a58f5a2a2a044c08914fe2a2491f8a81014a29dc3af856705362a2c3d7833514f2479c81480de814b456c1fd8097852a29e2044ca7f247e2a0414d8335250e1b4c53d40819ed23dec1368e3280fb1c5490640678f4230ba031c4cf2bdd0156263910520ad01465358a8704462932027c63917150126af48317031608f40ac95592131010e81f904920aa486c7d6403f828a0afa01bce4f1fea09c47fc4035b0b25f24ad2402b84663d7c7be82771c510056993843e8007000c26a8014800700ac73d80150006407c052803720fe00d4263803f210900d600a8003203e029401a803f8a82491201ac03f006e41fc01a8f71210a4edc129403f808600fc8434043808600dc83f802b1cf6000c80f80a5098e4914842403f808600ac73d8003203e374401f8ed9072e3c2a01fc59f007e420c29a8049006e41fc22280351ee200ac73d80390f861f14434886b08e613cc341864d24ce2baa024c015008612d400f803720fe00fc84180a51ba2141c28480b91e15010e2a08014806f005405285410aba374405280150a82000c80f852308c500ae1a680158006407c8408011002a4d44276804e802b374473d801513de00ac290831a8057000c80f8e7b002a420426290850cca1fca00ac0351ee200e4015818f002a00fc8419081088e019c001901f0126374432396cf0ca63c2c43d918f03461f347fd807b2cca043c07987b7025641cc11081a92082014c4b4402b8022000c80f802b0cca198c84380370006407c0e7803f210600d47b8816302ba26549d99363023a3fec1aa861b16f100de001901f005619940088dd1006e000c80f802b014a00440e781f528aa00d4b738665298a198c7b893b3075900ae001901f0022073c05281f6802b000c80f8011039e029400a81f7005600542d78003203e00440e78dd102c600de05480351dda4214001901f039e00fc7b880a503ea058cb3e94f722ca5b9c7fd862b20865c4cb0a81692d3900ae00a8003203e00440e780a5141500562d78003203e00440e7802b137202dc08f81630cca000c80f80a5002a07ea015d0810c92421200ad45502f617ca008c0351ee200447db810d007e420c84084470a66421c18a87ef110613d2008c0351ee23edc086803f210642042998507002a41fc2848f0b002227bc05f9086802300d47b8810d007e420c2998003203e012472f88ff224a063c7fd9085038213042da92bf00221f9a00acfb70a0e420400a8f0b210e0724001901f005639ec88c90850b6a138c01a8f71007e420c2998067014a40448e3936920e6157484885432111) (ReplayFast.packedGroup 6 0x2afc55e87af0f5a2aac55b863704b22b5c52d8a910d9e027c0dc8aba8317062c122cabf04671e9c55e418b804608ec04f818b156e1eb455e418b845a2b04491823303162aba11dcaab0f5e2af2119c227045a2b044918637217a00fc56b8ab3156a2a442b6832301ce4af40fd8ee3157508b63d08abc845304940014221873e027a106c38b0b59029628b80a514da29bc3d0977b14e5029634180a4840f230c45f980683ff089c1a4830d0b2221220fdd6092e422ba43a6892f0ce62b9c3d087af0f5a2bac5618ae10eca1b3c0ba80cd15ca008c04f81fb14be06e454a8c632a5e0edc20080d1050d07ee57387af15861eb45708b4b1442033401187a115d600fc56f85dd17b60094556811915b507de8e18b7c83c31eb457e41df8ce616746248cf683bb51e425f82e883a742e45b884c51cfa10ac73641bb84d6027a0d1c0592a7604fc3209528813f34740d18a45013e06ec52786d314a229043d687a10bb6292c52a8175148d06ee04f85d703761e1c1cd81fb03a629340d18827148a290c0f480230cd6217c46188cb119a226c42587330b0a541c51d9165071d06ee0fd81d3149a068c4138a4503d2008c3aa87670ed21dac5278a47147619ac2b38bba834729440ee8d1c813f294475b8a511a3a027c0fd8a43121e1eb452581a3007e29240f481d3149a2914b1f95a30c761124028409f9a3a07ec0e98a4d013e209c5228593113a212c44c88c903d2008c0dd800914760c8c1a380511e7a0e6c0e98a4d148a290c42f8a4f24e6197c22441bb83f6074c526809f104e29142c98899119207a401193cb28bd027e04f81bb148e403479e41bb83760e6c0fd81e90046077c529875b17161dfc10f92ea83bf06ec1cd81fb148607a40e982ed149607dc01280508377077c0dd8a4683bf027c8068a4b22e24b020ddc09f03a607ec0dd81df0dc21d9c8178f3c83bf06ec2d781d3149a07fc36e81e11f0d06ee0f4817b1f0e077c064409f83d2027c06481df03a629340f4809f019206ec3698a4f0cd607ec5219151148906ee0f4809f037603241cd81fb1486008c0e98a4d121e290423481ff0ece49cc52887a10f5a2954525939d0fbe181c51e8a450286405c72d805083ff07a40648a4303a62934527866b22a2077c522409f83f607a40ff8143013e29443d68025149507de0f4802306924aac0e98a4d0d1e4f9423481f6813f07a40a181d311d628545218023149a28dc0289777013e3c240bd85a1148211a462c41ff871e604452981fb03d2008c0e98a4d03fe2914413945f064a0c8c51e8215147507fe52887ad1496181cafe41fb871e604452981fb146e1c1ca0e8f3c83f76044529957314aa1d940fd939d147907eec088a532ae6295479e81e900460c940e98a4d0452243c31c803f217a2924523856d257a5dec52741f7949e1b4c52041e994a2358c52881e9060a28fc0fac0cd077205f475b41e99026294a0e9ca510eb21b540f48a4f1e7a55cc52a81f7148607d45238765121e2904250975303a629120fbd5d11e7907d652887590daa3cf452887a102ea29520f4ca510f4e1b3c52941e18c0e182443f41df94a2077679e8eb7121e068a0e9c607038b18dc56e4135876a04d20e0c605121506ee004839c83730e7c2f241b19fc20b020d7c0250a0105aea56816a8343038c0d0413d823a04f203ac075075106a60ea82b4800b1c6400241a7811a3a72025c04b11590696b4a9330834303946a3419b80b63ef20b4c12902d25b2c89f417d8c16444a010c0210d1105e631d86011f4905963d68ab682930c0c11191d12a8504ae113868f25560d12073c469044e4cb433f40c3844e231205fd3d70c0e3a4201fd77b007d017e3d792b0807f017c01f89cd0c1618bc36d86fd258d017e01f840f139900fe01f86652e8d00fe01f8971017e1b6201fc10703a200fc4af80c300be0bcc2a38415107207d2061c0bf007e1e5c3a0873f2dfa4fc41f3803f0d1a005c02440bf807e18bc05f86290c4a1d043cd93f125d902fe01f80bf0d1a510a05fc74f0c5e278201fc0c3007e07ac4af93770f3a07cc38f80e6807f030c0b289bd0c5e273401f80bf0d1a48fc3cb8beb0f3a1d04202940f0c4a06140a485550aae00b49f796cd0c86184a05fc62f017e00fc4de812b0e9e033c4f092b8825702fc2ab9266817f0594061940f12e2005c05f812b087902fe0b282e7269900fe01f91fb0f361e741738109017d00fe061816528aa503c2ab810923be00fc34683be807f05e40618165281e155ca2a8795007e05f4372934882fb273431786132efa26ea01fc62f02ca030ca0780fd036205e43118557019a4114084817d28aa26f43a68fa3007e1d2c00e833882f30594061940f0aae273408491df13924d8c96440c382ca51544de862f01ca034c071853f0a9a17ec2a180c32571059631789bd034205e40b2862512be58cc39b879712f61bbc18980fd253905e64af81a102f2066c20189bd28aa06949dd938523be51fc87380cd03e20efc317874d1f4608320d2c62f0492351a0b2c7410afe05943cd41a18c5e5bf439d9632833747ec2fd938482f705ec30486052af90646004965e82f71ea43d38605164d03a601180e916162c5c55b8b2518563d32074c7ad06922c4458e8b3511aa212c39a40b981721bf49a440b98ea2081c2eb85ad0716015c41440238046)) (q (ReplayFast.packedGroup 6 0xc47e7419f93ea2c920bfd27322262ce493987a1166902be06686d50f0e1d0cafe80ae80cf05fc03387870e86049c1aa927322261b2cafe85f882ff049c3c3874100ce49cc8898dbb02fe35743d68d6c82ff049c3c3874100ce49cc6dd87a10f4635620b8ce491a21019e3c38743024e0d54011806724e645940b2c09f02b7092c1cf800301df399c813843680cf056c8b2817100ce03bc094920481df05940ad916501dd05c6afe815b22ca15920b2c7870e82049c8b28dbb0aca056a033d1650f0e1d0c093835500ce056e88991651551047e0948a98821b050ca3c8f9681af3e5c86c812908d6119c516949715e1032e14d874d0a0e0aecaad81f91d5e00cc90e80531e4502ae1118c18811357b486689c50156022447140abad36003c2eb81f70eba05c2044c7a70f3e2cf427e94552bd1009e8fe8ab6802f198412c400f821a009c2a88017001e1d9408680270daa07b404f80cb01560d2c1a8821f01ae0ee41da839b007e05940bf83ff023e067c33593e5118622fc044892915262b245628acb0382092c3b0815b158e1aa423695a30b6a3ee2044d3e5118622fc42683071622256458e8aa515ea1d7c0e08b0308520224ad1419f959e0c1c597417f83da005c00780270daa02ac10f83b9023e05fc9f296da82ff027c055821f002e003c1dc83b507362334412827d049605fc5524165802e003c3c28027019604d626a85cc823f274459a402783da005c086800f07720ed401381650db63a1c00780ab0696005c1da86d50d2a4acc01340cb801e02ac1a580170eca0ee41da87532f364efc08f931f247e1d2c3768b468157005c086800f01ae1e141da803f0cae1dec05585830d7e2454a7f85ab097e154406591f509c213542a7823f13ae59bc09a819f1d0e25cc4b2898712fa3b844c1419f8156003c00b810d0eca1e140e240cb802e043405586bf001e16ac06580d1019e439a09ad0b916e204c42f688a310e25b3c0cf40ab802e1d94007810d01560cbc9df874923fe16ac2768017001e1d94086878501561d2419793bf23fe16ac06b83b90aae13540f48135047f005c00783b9267a1fc48ad423b8b1633d413b82711eb108d658e82338f5e2b2a055c017001e0ed408687850156579491f83590c9e604c0bed12d0b9902ae0078017076a02ac1ac413582620f7a06bc017001e0ed41c987e10da648fc013400f81ae003c99540d781ae04d400b810d02fa58dc34d926681af035c09a8057021a005c0be876520661d4cac686950db61ab43464135821a005c0be80cd0eca44bc09a922f0ca904d6086801702fa035ca3582330375035e1ad800f802e04340be80cd222640cc10f914503d207ec09a831701ae066c0074135802e04340be823524cd043600b810d0f0a04d211cc2e705c904d60f681348467107400b4231954a0e8c56941ef83de09bc1398e3e83df38f413d8fb483935e2ca0c4135821a277408681351f261fca09ac1350462005c36a839303de04340e4832d065e0cacbe88b5f046608d411c823b2ac60e2211dc7f3021908ce135831712da52e41ad92171ce5072600b86d5021a07243078233128a1fca119c0170eca1d4c34e86950e9615cc2ba8864839308c40e48317026a005c36a839303de08cc1ab946b04d62d7a119c0170d2a4acc74397cb12e1072611a8352826b043400b83b5026a07249954135802e04d4369926683df005cacc81ef04660cfc5664135876a27c409a423383de04342eb80170f22553c06683b91872179c3048ab715fa2c8cb9f8a9f161619ac3b083270ace2ed48f342318c3e005a116c24b0f0a000a0f7d599002e1b540668acc8393005c1da86cf06521d943a982310d2a11fc11f4193add200ca0bfc7af152504be5968a2d299e2a82086c01722260ee4ada4073a9ca0ac49db404584d239ba009d10128d64eda007c753097e004c2d583b50b5e18043b480452152043482b834b045a4d0c83a8193266e36d40f485770b8e1a8c85690af00e63f0429e82dd001e50c4851900303de07540bf410d897e16ac3b485af076a1d4c19e803d098e41741a8834b045a3dfc9a1907b03264cdc6da85c70d9e42d485b8fc50a7a0b740e4810d03d204bc039846b129a4712022c5af0ea60cf47348e931d1a0d441a584c11c4e3a3c02285892686064c2e38e951c7e07240974013897e263c00987870ece3fbc032d0a9219d004e4c780650026415c2619059248e09ac0f4422d8d7a3f82009c98f097e004c84e95311fde1b3c6ab4013801212fc066830f03d209cc1168d5707024b640b0907717fe45f420e80131c8642942dc90a6845b12fc11886cf04c63fbc83b40658f02181c4c786570ea612fc7348e891d1a199472e8e95037e08b411c86950d3658dcac680651c4e386444f819708ce2892116c0091aae0e0496c81612c920c3a00ac2bd0029062e191923482db119c0fd4011848a004411d4165931e18041da816c8023027c008822d158100460088ab90492008c0c58233044e2ac455d86d303f64a1c5598abd02ea0592124c3b9019a2af40be81648467004455c8023044e4f94466884b0cfe51545484011957a08cc55f87af0f421eb45558ac1156e1b540ba81fb019a2acc011818b1562176c36794550daa07ec5598abb09425ebc04f876515225e6c1c98221049600443c290928317008c0c58ab90466) (q (ReplayFast.packedGroup 6 0x171c7cf81c703a501563b4802107720e6c8b28071132a044c0c58011032a049c3b48179142e106c02a802282f315ec017801b02f24eda0c5c749023a5f240ea85ca82270f6494183d680e31da401083b9073602bc50b841b00460154008968b0ed200843a6948702260f64890874b0aee439202ac2231e2a0c948fb830302923c0403880551ea903b63b491652df2437c1318265005a00c410b80e101ca057425b85d10aee3f6202cc0b922ca01641318265005a00c407080e502ba12dc2e640b381664a2405a405981721da4053818b00b2073407685cb23ca15ec8b28021032a1732076c1cd22ca00843b483b9036603b40fa85cb0e8a173411d916502ba038407d86db0632096438282298a561a820fac769045107368b280210ed20ee40d980ed039a07d421a85cb0aee0b8c7cf822fa6ce1732114c57b0b9507d68b28021085e072421a83b90ed206ccb2c874d0db61a7434a81ef0b9608bc2bb923d21ca07b20f7c57b254d07360e685cc83db07ec0db82e2839b1da48b280210b9615ec0cad28b01ff462421d40edacfe334c04380cf01fe172c2bb90e503f611f4171405981721da4053802107724594076819500b103b6a9d8143096e15bc4a54059814e02e402c8769039a171c8b2802101da034c3a681ed023a1d2c36d8695105107b68b2874d03d30574071865081db0ee43a681e902ba4a2c07184b701da235a0f4c3b9005e4a6425b92510475034e06780d3250205720ecc01b003e0756b28815c839b02e43b493370af2173a0dbcb1324ea1f5a02cc76900420ee48b2874d2362440c22680d901a6038c02c81b702ba173cb4592090ade4394899823b086a10bc1ea869f0022071c7cf852b0a5a4b1a0e3c47b143506de2bd85cf023a3e9c80d4059830e01649d0418b8172029c0c59105004259fc3b483b90366388c7bc8f77098a07ea0c5c0a700420ee40c58853038a07ea0d9cbf70285062e0c58195810e021406997fa831707ec99b953b1eea388c2638f7881733fbc8b2802107362a6c58787610772008c1258195031606cc2cf80b910a607120d9c3dd15360e4c86f89cb162a0f4c0f440b980420e6c1dc8023014e459454d819524de211c4648b0f049611843458b0d22fe0084b3f859f077206cc05c8e23098a3dda05cc1430b4602e20d9c74d1ef2050c3c1848903450656587916500422a6c12580a7144e0ee4011859f024e04a457c8853038e06dc0ea8ec503b23c3c0cb819520463ffc0e681b283b3437c7f0902703623c5453241c7897257bca4d41b78042029c2cf8a27024e0ee4011812915f2214c58791651536092c3bd81b7038e10c4a1389711f422c540f681d91fd907b68b2874d04ca60249278637072907a61f48010838f00842cf8a27024e0ee4011812915f2214c8b281b7038e3b140eac1c5249e3d4c1c88264836f00842cf8a27024e0ee4011812915f2214c8b2877b27e606cc07081b703aa09944b88fed162a076680887f711521e8c2f841c7824e28d470841b3a79a439496f8dbb0ab105e6a70869313850376b3f946b0b59029e06e80a725261b4c0bc855882ff089c6b340eda47a044a053c0a701ba2cd433e91652bca03b206ec0dd014e1b4c58740dda5260372055c227015503762cf80a700420ee48b28b0f0d9e008c54d8aef01ce2c32056c3230255029e05386a30db63e4c8d2406f9cce01ba053c067014e1b540568a6f00ce1b5401080a722ca0e6c25f80ad14b2003453540ad80420e6c8b280ad03720374aa1966106422a8400887a10b7e2aa41418baa81bb06e442388c91fd22a82056caa52a3a211c4648fe9165d029e0338021073645943a686d5036603740538b2f292e02b41ee8aa5044e1d84191824b06da3ab4b55884e815b2a941138ead0fc6063455e87092a59029e01081b301ba1b5425f8067073605fc00687a1038e00841dc8431085e1124599870123b63c941fd937f014e489475c9025281a02b20e3c7a1038d0726ab2893c838f25c4599417fabfa45940bf41b38daa12fc588806700420e6c8b2874d0e020724006961b0365003612583230ec219ac11389c11186233442688bf104a0db41b786a7300e09f40e382df0e1a0c2400641c98e9a586c0bfc7ad153d03763b480dc82cb409436b41258592013475c40ddaa82133c5fb40af8ade173a033c0210772008a010c17f0f0e1d5439f9273222651248b28021048a033443086d500ce0374092969f24da07d4554821f16664f9446188bf015e2e540e4870907cd0496033911316561eb401040dd80ce0084889916501ba5d6c12287870e860d5443080cd0daa019c10f927322ca05fc3aa911328920494ae491752d722ccc9f288c3117e02bc0f4412581ba09143c3874306aa218402b80cd0daa3914939873f2226494488594072079037612280cd0daa1e1c3a095fd0e860d0c79c40af824a092c7428229300e2c542da81ee80cf1e84010c1650042008c06686d5165d00861228861043e45949398f91019a08fc0bf866b00ce1e1c3a08b272bfa28c40578b030c6e03748b9866714de2bd40ec8020815f08fc593824502fe19ac0f680670b06159c92d80af15e909160b28022847f444cadb41eda8922c420b2c16503da459455241f78a4615620f6c16522264594bb54165a2ca49cc0b2817e838b0d8c35984c7098a42320e0c4b90976) (ReplayFast.packedGroup 6 0x1d9c369916500421d341dc807307365ee419182272c01026600386d310a6029c003800d002600841cd8767044e0154a73882105020bf418483b90e9a459436986cf00e6050cb348e211c62546c716809908b638bc70e814d1c65026601083b90e9a1d9c3698055002601cc0a182270736539c41082810d6a1c9c71a4073813a2fdc3579635027e01cc76385588027015401087670d9e1b4c1dc874d0132004c093809da9ca40342ac401395ce089c039801308d22bd2039c56f29ca18f45fb8feb0d5e5d12009c01300e641340d18e6e80e701cc710409980420e6c57383b9013901563b386cf0da600841dc839b22ca1d3402a8ae7154a25640738af5013202768fb8b03234607fa04cc6792cd215bca7289670c7a3fac0c39635265e0cea02ac6d303f61d9c369802107720e6c3a680550ade02648a181270642045c095813f08c23b1c47b8558813315bc113966907364edc23085cb0d1e12cc47e88cd0642281202ac02107720e6c8b2822700aa1a3c466884b06925414bdb40558d9e130c23584c72d1e1bfc02a851703c1015633c8227047a298c83485bf0d6a4a3a006c0070da600841cd91650b3e019c0068055044e2a6c191834101ce211c57788c90d1e11842358f5315f1015600386cf161900368b280210736001c3678067024e00342308a9b015a2c32006c021014e001c367904d0da651ac1dc953b024e019c2cf839b22ca01540068a9b161a0c8c09584c3098e4b648344055800e019c36782271619003673a8e6f09824b64738400780aa1b54010800700aa0ee41cd9165097e003200dc16102de006cbe1400d80462a6c5878b0d001a2c42043c0230b8a0042003c055000e1da426a8bf680b33d1c1368e1e805b38847a28f312fea5cf2003c05509da00848b280c3132a02cc04383b9014e050c02c80550daa1da43a6970d000e08f411d842f247a1a7c0ae802d0036042cb4080ed0172081404c87ff2a6e3e7a04cce1d04da3cc2003c74d004245943b480c300b20ee405381432e1a2654059808700aa1b541cd8099085e25c4069800723ca027434f80ed01b6008a076cf331eda0f1400840db81da03e406d83e9167103e68fe8849100e0c9412580f929a2324a07ccc7b19222d9c9d58227078a3d6a076c0ed197e1e8465e40d381a60042076c24b114a31a2069c0210772008c01083b90286459436a809905361d343b4970d132a12fc1cd91fd108e208c069822701da03fc81293bf02ba038c88580f881ff000476d88f081f30c4c11583db0cd20f9a04cc43b01324622076c39b1c420a0481282f701fd034e4ca8143025d030e09a8054817338941368f5a816701543b4916509aa1202057d6f921be3f6204cc02d204a098c11d4087814e0154043876909aa172c3a48577045e0f52043c0a700aa1b5402c80210772050c8b28085085e021c26a902523121732043c4ed0475021686f89cb1cce0f4a02cc0550daa12fc053802107720e6c8b2812700b24edc36597b923ee51e4006806680b3015436a84bf014e00841dc839b22ca118402c86cb2f7247dca3c800d0cd61a1c0c688c30e1201ac42688bf26de0c041fd8a1d16ad016602a84cf281501560538021077245943a680b90ed2016409380ed00aa0fbc0428087276e1b2c49b841b2f72092c0e28499266e235c4ba9176810f1a7436d408580aa5d7c038c0fd29e6149c963405580aa01c404280fb057a1b6c414852b258d021602a81270ed2459404280872b624edc29580cf02ba04740bc4087810a03b4010805500e20ee48b286cb08365ee40a58769004246741dc839b22ca1d341258761010e10ec1ee918900460dac2bd811d109e21443a580c3119e19a4a3c86a90d26126c0e2408781f24a2c88e801b016602d415b941c810b00841dc8769015e1b2c8b2805500465edc3b08323049601c41cd808508760f741b6884f018651e438291211d8a1a82042c05500e203e436d8705224208a412c40718042015409383b922ca01c43658a1700465edc0dc91f680e34edca728ece80ab1da401083b90736459402a82f700e2021c05786cb142e008c042828301320044b308847104647dcb3181b9023e0b8a04cc021085e5a2c1e9408780e2008402a842f0ed245944ca808707ae0f543a485cb01a65082043c02100aa459403887690772062c36d876922ca1d3491e925102ba15ec3a586910f1e042420440718042015421780ed0ed20ee48b2874d0db61c141638071010e062c0898829013219cc3a5801b091615dc9df8c9b02b9044e18991650e9a00b40f4409980421da436d870522ca10bc0e483b90e9a20a43398fd12e2e07bc0194087932a0a3c1ea87490e8e04742e5815303b240b2038c0210ed210bc1dc80af23ee01c45e9868480e31b6c38282c700e2021c10c91c0810f00843b486db2242054c3829165085e07241dc874d1fa25c5c0c9407180421b6c1dc9165003a006c19d81df0b99015602a89e50db501563b480210772459402a828300e202bc042ca170046088c04288472a3a5eda042c835054e47da038c02122ca06543a6916500420ee43b480ed00aa01c404c802d003600bc96886730db501c6093818b00e200b400d802f0af605e414c8085142e106c07290b9096e1d2c5b88673098a1304a3c901b302d01c64ca928b277e05748c480e1019e07ec0089741010e)))) (q (q (ReplayFast.packedGroup 6 0x8400385af006a004c006809f07721d34b6f82651cce0214ab880d101c260241b28189201e556c0088137038e384c13b8eda806b1d3435e809c805b007c880809f000e16bcb938130803f001c2d7916502dd006e0108971085e001c2d791650eca5e6c04f868d0fc21d341dc939d003647d4098401b86e21ad401a4013803e008400d83b9008202fc31b8013001a027c00391650e9a3be4333878f086a07ac016901c8083007c010801b0c6e004c00385af22ca003404f83b90e9a390477c86670f1e10c421a802d0b4e1d043a48573296a0f542e486db0aba150c447402d8c6e03742d794ff0d9e3fbc2ae80e504ca5d7c098401f83e25cd400dd5fd0026003404f800700420ee48b2801b0d9e123c0a1802303f6007c020802d153101062ed8f8d2d1e3bd2016caed01ce2bfa00fc02328f25ee4113928701ce2bb200dc013000e16bc7f780210772004c00680070736459400d86cb004607ec5798aa316020c8c23385db28bd006e01083b90286004c006809f000e4594429801f03f600b425084612aee006c2648263049628947bb8e811e1a10444168197086a4082016c01310a6003404f800722ca07ec250801b049607149ab8264803f214c006809f000e459407e8ec5016a007413181fb09420714125801b952e5d4c54c4013a3ea00841dc80130daa006cbea89712d5e238200dc013000e16bc8b280210eca1b4c1dc874d003656749ce88d680370084009809f000e16bc8b287652f361b4c1c98131085e25c2009c04b003e004c31b863b0da6003404f80070b5e00848b28557003610bc95d8e6703fa04c200dc00d03fa10ec8b28021204e0ee40a184bf09c219ec21d800d013e001c2d7916508421a7c04081cb00aa4fcc0b1801b1f3e48f4000802d05360104126805880ab51dc08d85b90b623cb2025c01f002618bc31b863b0da6001c2d7802122ca1d3402582631396085c8cb87830e95012e0109165000e10d41dc8143013e08ec36a80ad0045007e0098663001a004c00f843b0c5e04243c686d30a9e08ac88593d4803f008410f83b9002618ec3c6839b07ba10bc0a080230a9e155c0389307002247e4192884110aa0f1c1418c0b00a9004e33386d503e607c401084350862459400385af00261b4c25f8657001a027c1dc839b0ef6012c01180a5003e47d406182471fc202141c9826504c65be400880e5003a085c05a81b100a251dc8fc8847104609fc13e80f30b2a02bc3e493cd114e0264bdc86cb28f201ac2fb85890319030e8b280210772001c04f85af002610d40528131089208f200fc031003e1064131911b0261029601083b90096008c0f884350da6027c00385af22ca1d3424d809d014a007c20c8ced223608ecbdc86cb28f21d8c1258227040e4f92052c6d3000e16bc052404b83e2008421a9165000e16bc00986d3013e0ee4025953b030e23ac13180b3aa6204c2052c54f0979027613280e52db1003601083b900464a6c0064013a84e199a006c0210772004c052800d00ab1b5411e400d814a1b4c0099293013a4a7c36a805522ca0084813842f0772001c04f80510b5e0e6c91e8163001a3d9c83190471f620d9cbdc40999ece41bcc014055814a1b5436980132526027494f916500420ee4003809f00a20e6c04c800d801a5ee402a400d801a54142ec884715fe298ca908b008133027c003802107720e6c8b280c30446285c7bf82691ef21b540428098814b004c949809d253e027c00385af00420ee48b288f9014a02cc06580d31ece5ee4365841b0942092c83481c1208d034e1118a171efe09dc1348e312da63de2065c6cf00a2030e7b3905d142e0c0c8fb40b380264f9a052d3e7000e16bc01083b922ee08f436784b922ca3f841f7809f0336032a009c0c3013a1c1c224801301660aec949929f013e00848b2874d014a1b3c11b869d1fc2034c21a842f05720ab4c0081fb0d3a07149058173214206240f640d3800e16bc010809f07723fbc065c8f903f6603c718813b1d55029606186db2ef64a7c04e929300261c1c22480b30186001c2d7802107721064a8d82bb0e9a1e0c81297d511f20a6c065955b01ae04340528b028187004c01083b90f061b54bea85530a964e1c00385af00260aec94f802107721b5481284d522ca058404e9293000e16bc01083b92ab619ec88f40b380420ee48ce83ef228e1b540924013a3ea004a056d4792f7202cca6686ca80271c1c15d9293013a4a7c00385af0042459400986cf0f061b5447c80ad01725c3c81382c28173027c00385af2ab6244a056c09f000e16bc01091652f3625c4bd78393085e04c2009c09f000e16bc01083b922ca1d3400987652f364e744b8977b0d1a10bc1c9871d006a04c2009c09f000e16bc01083b922ca004c056822703563e5c04088f90fc21b4c9138262802716bca3c97b9044e02cca6686cb0da623e400940b38b5e15b48768382815b001c2d7955b1ed1029e3a6876508a5027694f802107724a4c0a140998446089c5cc8b9127c63052039d63300a1019e75381fa80ab2a844438aa28027556c836400d964a2c9c0dc8a68800f027c033800d000e004c36786d3165e1eb43d08b2302ea2cca009d1650042001c3b3800d0d9e1b4c05383b907361d3402a801300e6026420d97b90646052404e81dd08d6029605281e0813b029c003800d0132) (q (ReplayFast.packedGroup 6 0x23c0488cd700ba26b2025c74f00d601c44f4804b001e268c02087a9033227dc036961b13b601544b540718082012c01f806b0f5227da037d51d14a101ae3d3804080b301043d389b28083010402c892680cf003cb0740598f5e255a02ac08f01260234455404d86e6456a025c9630f42255a020c0410096001c30580cd009a010402580070c16033402a8023000e182c06685d70e9a0664a9389072952250202ac0410096001c3038934809b0664b1b404b809a0cf40cc8059133a0154025896f0082023c049808d0f1e549c31b89ed1156277a02ac08d01221d4c3c487510e9e26944ef89ff00aa20dc1554059809625bc020808d0122009438089df00aa216c02c89af035e0a4c03395270ea6043c6c589a50306051c0948d9a80cf273c4b7808f012602344f69399116a20249d589a5093a10343348673043e27fc236850c80b3012c020808f011a02441e1883107960f344d283dd064e1d4c4d5952707664cacb7394b3086e47941568ede80ab012c4b78041011e024c046880711664eac9cc89a513da1d4ca93404b8082022c04780930096015402c89a5004a58744ef8739140e019c4d7883110b61e844598a11273200fc4f64067a4561c04149837e80b30154020863b0ea658ca02ac991133a01045a589ff011a0244112805523be0e6c50383030b7e0aa44d2883302d624ac46089df171a273a02ad0130097012c026c9a5001e28443d08a068097010402589af009a587439e93a4809b012c4d7804127360e6c8fd82f7011a02444ce89910446055c19083d305c24d32025c091011e01049cd839b19ae26441138b4b13fd0106020894712ba012c007804c8097001c2eb808f12820664025902b126a17f4304893b03f615b43229219115e22d4450885d22d220c43738921042a24349a5891d12621b3c073894c8097008c049808f273222c444680070bae27cc3a6808d0252241c417850b12610106020804a809b1e8c4b1404b928e1eb450687a313ed0106047808d001e251c02589a5009a26bc418885b100e01044b793ab03325d944ef4041801e269402689af106221644468835011a024431a804113fe0aac4ce81e7273e273a020c00f0e9e0102026c00f2ad255ec4f1804d140625ba026c9a5011e02340cc976513be04a440293aa8097012c007902a8097003c0cc874d297e241c0258631258d012e02581291269012e3b2808f011a0674401885510624e744904041833252fa013c02323fa0042010c0270045006600c8020806b48a416440298622495200fc031003d008601497c70041007e38086810522007a016c341151500863c682412485007e37a918b0df1006e1a0802280271dbc2bb94550e5e48fc9ce879b132a075ca7593dd02ba1bac3c589b4801b367c3c74007806a004c006954b00420ee40119165000e027c00680130036010400f916500420ee4003809f001a004c00d922d005901068b280210772001c04f800d0026006c4fa802d80462c94591801f8b5e532c466884b0cfe206200dc035003e004c016804100363f9409c80212236001c2d7949f0ae6003421a91650c7e03d404f80b317aa099200fc013001a5de400d80411fca04e401083b923b62ff400f812727b200b48b280070b5e18fc009839b00de112419b805101d256f200fc0130daa007a020c01b00821a649a44041a2ca008402087e12e1e1e0c02586d308ea272c1318265042e039468b8fd88097459402087e1001a5c3c967826304be1ac407293c729221bea020c013001a5de401091010f061184016801b22ca001c2d7863f01ea004c006809f07720e6c3a6806302624d2421a842f0d32476ca128863027255c423a8133287e3424039802300221f8cade402d805a006c34d9348805b00841dc823d003618fc224401b80420ee400d802d233a0fbc02691470daa3ae4880820c805b006c01083b90e9a00b402d87830d3a08f4120820f04221d2c2cc9632805b00841dc801b043e004c0068c1b013e001c2d79165004600b436986d51fc223ac81287830b5a16a40b0878d0082556c02580550b52575c26a80590abe50e4bb180cf026e4974709827118a9016688f85a901c614c489e925d1c223b9c80a8e1718aa04b42da90b10d4a3f8a02ac7450a86104a020c0210772008c009939d002256f4192899f0cd6067a016c013003f00342ac401b80420ee460d8013001a027c00385af22ca006c00f955b005a5bec03f80412a960152016cc1b0b5e556c2d685a90f1a1d14ac986a100aa3ecc83680410b6a00b4835405582fe008a020ce771f6641b483385b5098e41ac26a81fa805b1374050401f8036004c01083b91836001c2d7839b22ca007c217803500821b54242802d024e168c09f8117022a0f54224805101d2359a016d10122ca0084006801f005a10d404f8041090a5f0c00383b91836006c01a86d50026008c0258f9f02ce16bcaad846100b222bc0338055108e23248a98b190d162c6a033c013000e4594aa98a9e80b3008c42288c100aa2a843458aa280ab008c33f95bc809728b45148a2f28a2286a020c03522ca0084006801f005a440400d83b91836001c2d795ef0026027c00385af22ca02e4aad81fb00ce177c59284a10496425201ac00d00265de2016d027240e1b3c36992ce803f440400d80210772306c009800d003e00b43c1977922ca) (ReplayFast.packedGroup 6 0x528c27d409380ae1d3c3a68753004a008c04f801b1b86089cba540778f161d443a997b12ce501d603a87510ea6050c3a680770113219c8214077a3ea35c203ac7510ea6050c02b84bf0f161d343c4802500ea195c27080891b2a00346d180f1007a01dc1e087c9084210bc40881e5037a3682044c75100361d4c60740758ea21d34012801b0ea6050c0278611054a304a039c78b0ea21d4cb3e83a080d707c41288bf280af1d4c3a7874d00ea0092027c74f0e9a013c02b405d90f601ca02bc0330e76015ca0b4059834a2e2a02bc0330e9e1d34bc740538e9e1d34027c4e90dc1012e012809f2426024a019c74d030100b6351815a8053182c933402180ba006e00995e880331a3424f8006802f3c440358f031e2d004e009802908662584a2a877b001e0ef4014801304b210cc027874f087210fc189822b0031004ea2a8017273a00a4009977b0179004ebbd92e7001e314400b879b07ba00b401497c70036004c3a7803303f21df4007977b043e55fc00787a714a2008446a884b108623d46a29567013a3f9a019c029003619ccbbd802d0e9e005c00e8f93001e1dec36f97450095006e01680292ef65f1c3bd80890036122487080570dbe13a47a9401b805219cc00b874f002601640148673005a3e4c00780170e060244044977b04ce087c8cd801327725f1c3be857b0066014c00d877b077a0324001838d1e7a3c74171401b8ef6003c2eb80c9003502260148673002e1d3c00793910e9500b600b80290e9e004c0078b7d005a515437e86730de643bc22e912b1b12565202cc00f253207e404c963a805b4e7400bc02d00521db405e8ebd2d9a1e543b8876f0ef6005a016c3fb00b100a65c480892bf219742008311005202a42a8802c815312bc2ff85cd264a3b8a014c0290cb90226acf8b88805b003c04494e31716087c0078d4511de1e9c8b58020805310040144013a8aa0c44009803f24a900860168a8a80271d3c05680130d3652fa009c0ad015200fc3bd80130c22185c2bb957b28aa1dbc3a7800f0d2a140c0804013801e02a40a1803f0ef6004c0578c511f0e0ef404994c7004102be054803f015d004e01f877b00260a92057c00f0f5255fc5158afc815b1d3c5be8633016d02a605497cd16f902a6a92863104b2003c34d869d26925d446b4401b801e006c6a2402191de45ac3d48020814b019c04f40a18eca1a3432a871301fa488a04ec06722b902668bb92990b01024eaf487a700121e7c049875701121dfa049c7a7055e2cf2048c74f12a5010602084fe811f0104924408580821eca039c0410fc9019e0398023010a0e940128067011b0334003860b001e1fd2033c067011d022e2bc84ad26150216042848d0f4e0642042c08f001e0024042808b193a08c4003860b0ba9022e048808e810b0024047800f011a002403980850bba001c30587a10f5a022a046c7af0f4231c2039c3ab00e50216049808d0f220214bcf4093897e0246066808d00121e84118408d80120234047cc5100e6008a046c00f1551022e011800f191d01ce0398009010a0e6c04686cf011617743a6839f1546023c819898f15322a6c25097532b9e2a5a047c00905d50236042926701170e6c0429113073e002430582ea810b0e7c0048aa9073e00241d74073873e1232038c0c70d1901b60368b21001e01c40548c4a80e3001c590806d16321b3ca2a8b1b14922a741c98221045901be3b2874d131e4c7c300923f06f60512036cb1d0f5e01c4045806d15f62c84007809f168201cc235868f119a212c0118b2114ce5474a2a8a9c80db022c3418b21001e01c4037823d168201cc3a684bf198e30cc18b806d08d6415c042882f091d01be0458071164201cc0078c4d1a26332c60e846b29b62334425945500de3212045cb1d013e01c4590800f00462bec565808b00120e7c54e408b80e611ac113868f1196226c00385d713322c843d6914128ce2c5c5148011024e18ec96394132c8502161fa8b6c8103181c0034071963a08cc003860700e101fe3c2800680e701cc58e401b8f5223bc8b5801a80e701cc3d3802480e71ebc56f8acb000e182c038c7ad162d01b6ac78b97181901ae78887bb0542414a00cc405001e58cc18980190cde0f9c39f879680b31dbc02c4017801e005a00dc02318ce006a02cc771001e1d9400bc3bd002d00b646a802c802f1db43b286d90eca009403584370eda1dc421c942701de1d9402c800f00e2005c036808906bd01c6082831e80db07c400b82590c6e47cc0a197b91f0d01ae3b280250f5201643b6877101de01ac96d800304965efa035c76d0eca2cdc3d480c080bb1d940124059801e25c40644055801e0eea012d5571652009402e805516621bf43a784872ba21e3c09090790c6e037a012c05d14660164008805516621bf43a78487004603240129527160a046458f405d80aa2cc402e8b3a80b301545988b3b00b201765a597ba80b3576c56a95e100aa2cc459d848717b61d3c37e878f00b2048483c80df0c6e5eea02ccb3b00aa2cc4ae897ba80ab577c59f977b090e008c02a8aa706462cdc04f80c929a10156aef8b3f2bb62b54243802300125dd402e8b3700220c94a688a52809705ec0aa404180821eac025806b008227ec3cf8a0d001e268c02a822714a10156035804100b2012c4fd83110f3e283400789a30012))) (q (ReplayFast.packedGroup 6 0x444c00f809500f5007e346805f0052150c88980070eca003c3cd86670f1a55d400f855700f1007e932802900be199c31c91130eca1e6c99e8c0b0dde18ec01f898505061e34003801f2aea18dc1ee805d0736003c36786d50d2a1a740fd971f012206dc4ba80a100de021c5118a2502765d4c513405f8052150c00f800f0246198c08396af27925f54367862680bb474c00f40298cbe0964014401f803e042400f823900ba001c18e405d803e197c02f80d900b9017e305804f0ab90176023860b03b61a3407180c6803f017c02e8587003e4f2202bc76522b61ab435b80572f25007e02f82f500da017c01f87852ede007c8b181ba80db182c429405f80da1e3431c863b0c6e0b0c72f807500ee001c03e9447001e025c04f823b00be47da03ec00f028501ee3b2800f01fa1e6c346854300f315c41dd40778da61f7c84b40758cbe01b6027806d00e7182c07e82610ab901b62c393c880d72bfca688b00808b071485c8b7101aa4194260804480bb1e341644055a226001c02a400d801a114a02dc00d079d0166006961c80af00344a84053801a483a027c00d2229012e00687b4809300342324047801a1e3a01ec00d0e9500ee006882e8037006caf640398c66004e0098234806b11ac0fd402180424e72009c039004a004c01a4039963a1e8403640358f3e2c82019cafd1456008a006c00d09da5eca006d7b309d2003439b97b30a9e150c3cb8878801b5ecc01a874f0e9a00346e584d500e61b62006c0392f6612fc01d8035001a00cc02d84e1007a0124025804f008e1f0c0298dc125f236f2029c4bf001a014c6e7826d00ed011e0068871235a011c0068dc11b7a36fc13890da809712fc02b87c310e246b402584bf001a011e0238de71b9e3794221826d00d5011e13b97a5008e374c7698dd8809300d4bd9803b007200cc02d84e1007a12fc0068049042646e4027843f00ae1f0c4388c1f1be237bc7698df680af00349208db900a636da027c1072601012617784e1097e00343c482c300921f0c02784bf248200343c5874f0e9a1e243a980531b72074402c815880a709dcb644049801a1e2416184e110e2012c0248ddd1bbe3b4c6f0404b9b92371c7698dcc809321c403084bf001a080c0248de71bca110c79780850b5e16d40858dad070e6152024c4bf0e9e1d343a9827701e60b3414e80790f9620fc1858421009100ce351803280731d343a780390d461b6201cd7b309aa36042708d7f006a35d46c1800d1af200e46bb804b04d220aa01cd7b3006a35d401d800d0e9e1d343c487530072154402b8d7b131a0b0c0bb8158807300ec3a6874f0db25ecc01a8d751b061cec01c80f7130246a2023c00d1bce5e946ea403b80a600d4006805b2f6600ec6e08d751b9237146e580f300c213841688dc7008e3732027c00d24ae3702023c1cb0a720174769403baf66016c019800d0e6e1cec039803b1af235f46c084e11afe011c1348d770d6e361c6c285cb03961e4c01c865705b5011e01d97b309c235fc019805b1b0200346bc80730d46011c6bb97a5103e21ec025ced31b09011e6c08d7d0e6e1cec35b87991b0e36142e587930b622f9201dd7b3097e016c01986a3001a00ec0238de71bfa09dc07982d100f21f0c8d697a51baa1adc704804b1c0d011ebd984e1007600cc02d97b300e600340238dfb1bca0b4413b80f31c06072c0274047807612fc351800d0ea6110c03a807b04da373c35b8ded0a76129443d87cd248236e48f78047131236744ea85b11bd501ee01d84bf0d46003403b87c310e246b4252806b0a76373c35b8dec80ef12fc03d4075888600ec25f86a30e6e1d343a8827701e6294403c87c310e246b476984a70f4201ac6ec86b70f3231845fc4073897e1a8c0068d831bd23814270803b04ee03cc700807908861f0c43891ad094a14ec70686b71bae01ae100949c80b71d3c3a684d50dc1013e2628539011d012e0e5853d011d011e00680f301d6363201ec04b1afe011c6ba4035806a5ecc26a806b2f6612fc02d874f0e9a1d443a984e9204a1b64351803d077a1b5c1ae814b1b4a013c2548da8809f12a4bfc8e0a807b1d3c02d87530ea205943a6874f00b61b6435187532f6612fc0398da31b2600f41de800d1b3a0d741be804f1b3101ce3a6874f00b61b643a990252faa5ecc274800d0e760f0403991890876073c7cd815e80e71d343a8873b235236cc6d782a50b123b8ca40406baf66016c6c084e91b0601ac6b889d50b623612035c74f0ea21d4c0b2405b80ae01ac6f7803580b600343a787510f121d4c11e84192706125c292803480d700343a787390e6e1d3402b8de31af600f437086d909aa12fc3518df100d6000c366827125f23f2c3e18533235a37cc86d86ef1bb501ae0068de301e649e48f78df8809f09c4167919525f1003600697b2809700f401d8dc680731d3c3a687510ea6053c5e48c03044e2f5c69d400d8f161d343a887890ea6015c01c804b028601f421a80890019012e01c804b0e9a510a025c057009e1d343a8843500d500e63c587510ea601d401c919d08a100e603a8077031e015c25f804f05ee1cdc39e874d0ea6024c1e083bd084210bc04c8db71aea37140de804b2d7e091c01c839900e6365a04cc07500ee013c0c784bf0e9e1d343a88753004a008c04f80511716089c11184e90162) (q (ReplayFast.packedGroup 6 0x159c2d7804d014a006402081430012008c003801f26a200947c18045007e000451782150bd22a8a007c01b001a16bc02680a5003201040a18009000e2c04007801f007e00947c1400f808200846b0400d8082008400681710036007400680410012008c04f8b01000208540168a98801b006c0278021001a109458a400d8036003402680410042006400386010416006c0038601009a029400c80410286002401185d726a238a4000821501de000c136827105c63df4062980100890036528801b0042001c00686012569003601083f68013006c00486cf165e006c006804d0082006400491f70286294403386cf0da6008c11380351ebe2f9c7c0400d80822c0c004c01b00121b4c00040098036003400486d30042006401180070bae010410a87a1169a2f745d7803506460294b12400d80360024367802105a9002600d86d30002006c36780210032008c02680410012089c00680150176003c0948b7e801f01046b7400d8036008c00482270d9e01043d68aff0036008c113821500ce1b3c3698019009a010400681111912003c2478c77028605b47c0400d8036019c01182270d9e1b4c00385d7009a0c8c937946128be21240b6889b0b1a159c0068ba7008e33f2006c01b0046089c4c7801301564a9467c40098036001403386cf0da60064026804102863d7c11e8be707de012435a96c6800b00640268041002a00ca000c0010036001c33280192eb9000600d80210032008c0268041000e10840028657131e005432f8143014a3d2c9a88f891c5206fc030800906ba00347c180490a723b14000801702ce4dcc7948011034e16e489f83eb1629005e00d8019009a01040a180a5002a001c9a88e291d8a5fd40008f4b01e23e240df898f0cae108479b8c2d16b2078c794880d0fa2028c283914d008500367c4912925b23e1401784570f7e3cac01840098036001c0029351009a029400c8041028600544c78009009200942a0876700b5002600d80050082001c32f802100124d5c247971f083e0964b9b40098036001402680a5002a00640208143000e4d444c79727001e00a4004923d0056027a004c01b009a029400c80410286005400783610a1e001c7c4898f2e4e3e0c29c8ec51e9606fc9a88e290cbe195c99d935b059630b401b40058042482c104801b0ab200140fb85210a1e1494905802100124a9400b91d7001a1b3c349893e801b10f400c804103865f840c285630019005e00d80190ab2001429092a50ed60024287852503ee482c072854304364d6c9f3802100320134020800d0d3a1a4c00b8091185a00ea006c0210032013402081c32fc25a841218c2d002e00ea002c00d087e040c2b0855901064f9c1d380050db5003600d8559087e4f9cc008707258e482c2ac80210032144401c8209007a0024006403b80962d4a014c19b23a60122010c01b0016001c274956328aa006c3b2879b080a0084005807103425da200cc01b00760064014403b805207c4aa4802903e2423a014c051007600a401d843f26b2014600d804f89d2001a011c023009b023400d40338f5a00ca025c7a116a9010600d80070c12013404097cf0db5003600683f30082012a026c0810da6001c3f9863d254a4f9c3c2843f0fe600ecbae404ba18a402c30d90c0809301147c040478072013a022ce2900823e0a00ac015003e006a00ac045019a0054044800b0cf50056093801b03e2590c31d807f087e011c07d8014808b020400d4043ae3e057a020c4c303f500fe25081fa807b18640c440138c5e004a012c5412665006e00d8024806f018402040318c4a004a014c0590ab1007e3058006803b180c003400f8e0e18e4023400da17e42ec30d9008801700fc005800d0c02181c007946f2246050c34685430eca1e6c32f86650c1658dc04d81a90dc600f2005c00b001a007432f866500e606d2005c00d0eca00743cd96af0cca002c2948048801706b4005821c803b003434686010c0e182c00f800f0f0a01a400e81fb014a4d44029909d04f247dcb1f8303142d007600687850c0e182c00f91010062066c00e84912ba2125200ec00d0f0a1a34305801d005100c6880868d001e00c4121802980a649dc0dd400d80aa0034889803700525ef4031402992e2444c1bc800d006e4aec0148007003e440418b809f02620f2402e4037a63e48fc1bd83f10b9900368898007001e0eec0269113001e001c1dd8765001a00dc0258274806f003404f801f000e0c5c889800f077654bc8fa8029073600fc00987650daa1b4c053874906420ccc1ba813d06e60cc4a0093df1b120144011801107fe00dc035816900850036006809f003e001c18b9113001e0eeca9791f5005201140fd86d30aae153c02b805f03f6153c2ab952f28ea04c41e4400da226003c00383bb001a013698f923f02a20dec045817c801b444c007800707761d94032800d0da6012e3ef86b5009a012a006c065003e001c889800f07760e6c3b297af2b3a003436a845706624f7c2a8805100462cbc0088ead0fc5019604f801f000e0c5c889800f077654bc8fa8029008a07ec36985570a9e015c02e947500bf1c7c500405d862e04c4588405788fe095ca394045a226003c00383bb097e01141bc837500ae20a436d4029a3a6007c003800f047a0c5c36a81fb0d3a45dc367933707fe019200fc029000e) (ReplayFast.packedGroup 2 0x1800700022c9c3d88004800f002c00d400180022682002c00115a5000eb0780018036001c3c28019009a0104000800523ed000604f801b001a003c2b3804d014a002401080190046001c2eb80010b1a22744258027042a03bc00182e32de615a2000c01b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38271 : (runProg 6 (evenMask 217) (s38271,get4 s38271 0) p38271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h104 h111 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38271 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,(R Z7329 u111 111),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4699 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1586,Z5200,Z1586,Z1586⟩,⟨Z2274,Z6614,Z2274,Z2274⟩⟩,⟨⟨(R Z189 u76 76),Z3661,Z7590,(R Z189 u76 76)⟩,⟨(R Z996 u52 52),(R (R Z4790 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1750,(R Z5478 u120 120),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6811,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3931,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1194,(R (R Z4863 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u117 Z1909 117),Z5736,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6948,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z641,(R Z4144 u84 84),Z641,Z641⟩,⟨Z1378,Z5037,Z1378,Z1378⟩,⟨Z2131,Z6002,Z2131,Z2131⟩,⟨(R u116 Z3105 116),Z7129,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3509,Z7416,(R u65 Z25 65)⟩,⟨Z866,(R (R Z4739 u12 12) u76 76),Z866,Z866⟩,⟨Z1606,(R Z5295 u120 120),Z1606,Z1606⟩,⟨Z2330,Z6734,Z2330,Z2330⟩⟩,⟨⟨Z268,Z3719,Z7693,Z268⟩,⟨Z1082,(R (R Z4807 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1773,Z5523,Z1773,Z1773⟩,⟨Z2611,Z6847,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3995 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z4882 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u104 Z1961 104),Z5778,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2868,Z7018,Z2868,Z2868⟩⟩,⟨⟨Z679,Z4292,Z679,Z679⟩,⟨Z1398,(R Z5073 u84 84),Z1398,Z1398⟩,⟨Z2177,Z6134,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7179,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z7491,(R u1 Z41 1)⟩,⟨(R Z914 u84 84),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1659,Z5380,Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6754,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3763,Z7748,(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),(R (R Z4825 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1820,(R Z5584 u120 120),Z1820,Z1820⟩,⟨Z2652,Z6892,Z2652,Z2652⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4019 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4904 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5809,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2956 121),(R Z7065 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4515,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5117 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2223,Z6358,Z2223,Z2223⟩,⟨Z3328,Z7240,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3609,Z7523,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4773 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨Z2493,Z6786,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z4842 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5673,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6921,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4046 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1347,Z4956,Z1347,Z1347⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5851 u120 120),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u57 Z3033 57),Z7086,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4603,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1557,(R (R Z5162 u84 84) u120 120),Z1557,Z1557⟩,⟨Z2248,(R Z6482 u111 111),Z2248,Z2248⟩,⟨Z3386,(R Z7275 u111 111),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z7354,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R Z4724 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1591,Z5216,Z1591,Z1591⟩,⟨Z2282,Z6650,Z2282,Z2282⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3670,Z7596,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1046 u53 53),(R (R Z4794 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6829,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z3976 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1201,(R (R Z4868 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1931,Z5754,Z1931,Z1931⟩,⟨Z2825,Z6955,Z2825,Z2825⟩⟩,⟨⟨Z649,(R Z4166 u84 84),Z649,Z649⟩,⟨Z1385,Z5049,Z1385,Z1385⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R Z7134 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3519,Z7445,(R u65 Z29 65)⟩,⟨Z882,(R (R Z4743 u12 12) u76 76),Z882,Z882⟩,⟨(R u64 Z1615 64),Z5313,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6738,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨Z288,Z3732,Z7705,Z288⟩,⟨(R Z1099 u54 54),(R (R Z4812 u12 12) u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1790,(R Z5539 u120 120),Z1790,Z1790⟩,⟨(R Z2637 u52 52),Z6859,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z459,(R (R Z4000 u12 12) u76 76),Z459,Z459⟩,⟨(R u121 Z1265 121),(R (R Z4887 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z1966 104),(R Z5787 u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z7043,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨Z693,(R Z4360 u120 120),Z693,Z693⟩,⟨Z1407,(R (R Z5085 u84 84) u120 120),Z1407,Z1407⟩,⟨Z2186,(R Z6158 u111 111),Z2186,Z2186⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7202,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z7501,(R u65 Z62 65)⟩,⟨Z922,(R (R (R Z4760 u12 12) u76 76) u84 84),Z922,Z922⟩,⟨(R u1 Z1674 1),Z5390,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2406,Z6760,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z317 7),Z3780,(R Z7763 u111 111),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R (R Z4829 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5622 u120 120),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2658,Z6897,Z2658,Z2658⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4024 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4918 u84 84) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2022 71),(R Z5820 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z7070,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4535,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5125 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨Z3355,Z7249,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,Z7548,(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R (R Z4777 u12 12) u76 76),Z971,Z971⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨Z2507,Z6795,Z2507,Z2507⟩⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z4847 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5678,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u117 Z2755 117),Z6925,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z609,Z4099,Z609,Z609⟩,⟨Z1359,Z4965,Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z5862,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z7092 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z788,(R Z4639 u120 120),Z788,Z788⟩,⟨Z1566,(R (R Z5175 u84 84) u120 120),Z1566,Z1566⟩,⟨Z2256,Z6518,Z2256,Z2256⟩,⟨Z3413,Z7295,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,Z7373,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4731,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1597,Z5249,Z1597,Z1597⟩,⟨(R Z2291 u76 76),Z6715,(R Z2291 u76 76),(R Z2291 u76 76)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3679,(R Z7609 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4799 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1760,(R Z5496 u120 120),Z1760,Z1760⟩,⟨(R u116 Z2587 116),Z6833,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3982 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R (R (R Z4873 u12 12) u76 76) u120 120),Z1210,Z1210⟩,⟨(R u104 Z1952 104),Z5760,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2842,Z6972,Z2842,Z2842⟩⟩,⟨⟨Z653,(R Z4183 u84 84),Z653,Z653⟩,⟨Z1389,(R Z5059 u84 84),Z1389,Z1389⟩,⟨(R (R Z2161 u46 46) u58 58),Z6086,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3211,Z7154,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,Z7457,(R u65 Z33 65)⟩,⟨Z899,(R (R (R Z4748 u12 12) u76 76) u120 120),Z899,Z899⟩,⟨Z1638,(R Z5337 u120 120),Z1638,Z1638⟩,⟨(R u126 Z2380 126),Z6744,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z293,Z3738,Z7714,Z293⟩,⟨Z1106,(R (R Z4816 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1805,(R Z5548 u120 120),Z1805,Z1805⟩,⟨(R u116 Z2643 116),Z6884,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z472,(R (R Z4007 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 Z1274 121),(R (R Z4892 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1977,Z5794,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4447,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1419 u12 12),(R Z5102 u84 84),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2194,Z6206,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7211,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,Z7508,(R u65 Z66 65)⟩,⟨Z940,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z940,Z940⟩,⟨(R u65 Z1694 65),(R Z5400 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,Z6766,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z321 71),Z3786,Z7778,(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z4833 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1848,Z5637,Z1848,Z1848⟩,⟨(R u116 Z2695 116),Z6902,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4030 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1328,Z4931,Z1328,Z1328⟩,⟨(R u104 Z2067 104),(R Z5835 u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7075,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4548,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,(R (R Z5145 u84 84) u120 120),Z1487,Z1487⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨Z3373,Z7258,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7568,Z141⟩,⟨Z976,(R (R Z4782 u12 12) u76 76),Z976,Z976⟩,⟨Z1734,Z5442,Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z6799,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3861,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z4853 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨(R u117 Z2764 117),Z6933,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,⟨Z1366,Z5012,Z1366,Z1366⟩,⟨(R u121 Z2115 121),Z5958,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),Z7097,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z800,Z4648,Z800,Z800⟩,⟨Z1577,(R Z5182 u84 84),Z1577,Z1577⟩,⟨(R Z2265 u12 12),Z6542,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3425,Z7300,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7400,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z4735 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1602,Z5279,Z1602,Z1602⟩,⟨Z2295,Z6720,Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3712,Z7633,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R Z4803 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1764,Z5502,Z1764,Z1764⟩,⟨(R u116 Z2598 116),Z6841,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3988 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4877 u12 12) u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1956,(R Z5771 u120 120),Z1956,Z1956⟩,⟨(R u117 Z2863 117),Z6988,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z674 u46 46),Z4215,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1393,(R Z5066 u84 84),Z1393,Z1393⟩,⟨Z2167,Z6118,Z2167,Z2167⟩,⟨(R (R Z3259 u125 125) u128 128),Z7173,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3534,Z7468,(R u1 Z37 1)⟩,⟨Z910,(R (R (R Z4752 u12 12) u76 76) u84 84),Z910,Z910⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5370 u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z6749,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z297,Z3752,Z7737,Z297⟩,⟨Z1114,(R (R Z4820 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1815,Z5570,Z1815,Z1815⟩,⟨(R u116 Z2647 116),Z6888,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z484,(R (R Z4014 u12 12) u76 76),Z484,Z484⟩,⟨(R u121 Z1280 121),(R (R Z4897 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1995 7),Z5800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z7059,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4471,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,(R Z5107 u84 84),Z1433,Z1433⟩,⟨Z2207,Z6306,Z2207,Z2207⟩,⟨Z3321,Z7219,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,Z7515,(R u65 Z70 65)⟩,⟨Z956,(R (R Z4769 u12 12) u76 76),Z956,Z956⟩,⟨(R u65 Z1701 65),(R Z5415 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6779,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z326 71),Z3823,(R Z7812 u111 111),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z4838 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u116 Z1852 116),Z5652,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6913,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨Z535,(R (R (R Z4040 u12 12) u76 76) u120 120),Z535,Z535⟩,⟨(R Z1339 u94 94),Z4946,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5844 u120 120),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u57 Z3020 57),Z7082,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z758,Z4571,Z758,Z758⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5154 u84 84) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2243,(R Z6438 u111 111),Z2243,Z2243⟩,⟨Z3380,Z7268,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,Z3649,Z7582,Z164⟩,⟨Z984,(R (R Z4786 u12 12) u76 76),Z984,Z984⟩,⟨Z1743,(R Z5461 u120 120),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6807,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1183,(R (R Z4859 u12 12) u76 76),Z1183,Z1183⟩,⟨(R Z1897 u53 53),Z5719,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6938,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z629,(R Z4130 u84 84),Z629,Z629⟩,⟨Z1372,Z5021,Z1372,Z1372⟩,⟨(R u121 Z2123 121),Z5986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3069,Z7103,Z3069,Z3069⟩⟩,⟨⟨(R Z807 u76 76),(R Z4664 u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1582,(R Z5192 u84 84),Z1582,Z1582⟩,⟨Z2269,Z6566,Z2269,Z2269⟩,⟨Z3441,Z7309,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7345,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4703,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1588,Z5201,Z1588,Z1588⟩,⟨Z2276,(R Z6618 u111 111),Z2276,Z2276⟩⟩,⟨⟨(R Z190 u84 84),Z3663,Z7591,(R Z190 u84 84)⟩,⟨Z1023,(R (R Z4791 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1752,Z5479,Z1752,Z1752⟩,⟨Z2560,Z6812,Z2560,Z2560⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3955,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1195,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1195,Z1195⟩,⟨(R u117 Z1914 117),(R Z5744 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2815 126),Z6949,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z644,(R Z4148 u84 84),Z644,Z644⟩,⟨Z1379,(R Z5039 u120 120),Z1379,Z1379⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R u116 Z3106 116),Z7130,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3512,Z7419,(R u65 Z26 65)⟩,⟨Z875,(R (R Z4740 u12 12) u76 76),Z875,Z875⟩,⟨Z1611,Z5301,Z1611,Z1611⟩,⟨Z2339,Z6735,Z2339,Z2339⟩⟩,⟨⟨Z269,Z3725,Z7697,Z269⟩,⟨Z1088,(R (R Z4808 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1787,Z5531,Z1787,Z1787⟩,⟨Z2613,Z6848,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3996 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z4883 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z1962 104),(R Z5780 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2869,(R Z7031 u111 111),Z2869,Z2869⟩⟩,⟨⟨Z680,(R Z4303 u120 120),Z680,Z680⟩,⟨Z1399,(R Z5075 u84 84),Z1399,Z1399⟩,⟨Z2180,Z6138,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7185 u111 111),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,Z7494,(R u1 Z42 1)⟩,⟨Z915,(R (R (R Z4757 u12 12) u76 76) u84 84),Z915,Z915⟩,⟨(R u1 Z1663 1),Z5383,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,Z6755,Z2396,Z2396⟩⟩,⟨⟨(R u7 Z312 7),Z3775,Z7750,(R u7 Z312 7)⟩,⟨(R Z1124 u94 94),(R (R Z4826 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1822,Z5589,Z1822,Z1822⟩,⟨Z2655,Z6893,Z2655,Z2655⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4020 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4905 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5814 u120 120),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2957 121),Z7067,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4523,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,(R Z5118 u84 84),Z1447,Z1447⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,Z7535,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4774 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1713,Z5421,Z1713,Z1713⟩,⟨(R u104 Z2495 104),Z6789,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z4843 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1857 104),Z5674,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u117 Z2746 117),Z6922,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4047 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1349,Z4957,Z1349,Z1349⟩,⟨(R (R u104 Z2082 104) u120 120),Z5852,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u57 Z3034 57),Z7087,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z782,Z4615,Z782,Z782⟩,⟨Z1560,(R Z5163 u84 84),Z1560,Z1560⟩,⟨Z2250,Z6494,Z2250,Z2250⟩,⟨Z3388,(R Z7291 u111 111),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,Z7355,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4726 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,Z5229,Z1592,Z1592⟩,⟨Z2285,(R Z6690 u111 111),Z2285,Z2285⟩⟩,⟨⟨Z194,Z3674,Z7601,Z194⟩,⟨(R Z1049 u53 53),(R (R (R Z4796 u12 12) u76 76) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1757,(R Z5491 u120 120),Z1757,Z1757⟩,⟨(R (R Z2584 u52 52) u58 58),Z6830,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z387,(R (R (R Z3978 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨Z1203,(R (R Z4869 u12 12) u76 76),Z1203,Z1203⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5755,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2830,Z6961,Z2830,Z2830⟩⟩,⟨⟨Z650,(R Z4168 u84 84),Z650,Z650⟩,⟨Z1386,(R Z5054 u120 120),Z1386,Z1386⟩,⟨(R (R Z2157 u46 46) u58 58),Z6054,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7145,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z7446,(R u65 Z30 65)⟩,⟨Z887,(R (R Z4744 u12 12) u76 76),Z887,Z887⟩,⟨Z1623,Z5320,Z1623,Z1623⟩,⟨(R Z2346 u125 125),Z6739,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z289,Z3733,Z7708,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4813 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1791,Z5542,Z1791,Z1791⟩,⟨(R Z2638 u52 52),Z6865,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4002 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1268 121),(R (R Z4888 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z7046,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z696,Z4363,Z696,Z696⟩,⟨Z1409,(R Z5087 u84 84),Z1409,Z1409⟩,⟨Z2187,Z6166,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7203,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,Z7502,(R u65 Z63 65)⟩,⟨Z926,(R (R (R Z4761 u12 12) u76 76) u84 84),Z926,Z926⟩,⟨(R u1 Z1675 1),Z5391,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2407,(R Z6761 u111 111),Z2407,Z2407⟩⟩,⟨⟨(R u71 Z318 71),Z3782,Z7769,(R u71 Z318 71)⟩,⟨Z1129,(R (R Z4830 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u104 Z1845 104),(R Z5629 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2659,(R Z6898 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z493,(R (R Z4026 u12 12) u76 76),Z493,Z493⟩,⟨Z1316,(R Z4919 u84 84),Z1316,Z1316⟩,⟨(R u104 Z2057 104),Z5821,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7072,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4543 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5129 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2236 u111 111),Z6386,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3357,Z7250,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,(R Z7549 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,(R (R Z4778 u12 12) u76 76),Z972,Z972⟩,⟨Z1726,Z5426,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6796,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3854,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z4848 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z1862 104),Z5679,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u117 Z2757 117),Z6926,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z615,(R Z4111 u120 120),Z615,Z615⟩,⟨Z1362,(R Z4976 u120 120),Z1362,Z1362⟩,⟨(R u57 Z2093 57),(R Z5866 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),Z7094,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z794,(R Z4640 u120 120),Z794,Z794⟩,⟨Z1568,(R Z5176 u84 84),Z1568,Z1568⟩,⟨Z2259,(R Z6522 u111 111),Z2259,Z2259⟩,⟨Z3415,Z7297,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,Z7379,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1598,Z5270,Z1598,Z1598⟩,⟨(R Z2292 u76 76),Z6716,(R Z2292 u76 76),(R Z2292 u76 76)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3707,Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4800 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1761,Z5498,Z1761,Z1761⟩,⟨(R u116 Z2589 116),Z6835,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3983 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R (R Z4874 u12 12) u76 76),Z1222,Z1222⟩,⟨(R u104 Z1953 104),(R Z5765 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2850,Z6976,Z2850,Z2850⟩⟩,⟨⟨Z654,(R Z4187 u84 84),Z654,Z654⟩,⟨Z1390,(R Z5060 u84 84),Z1390,Z1390⟩,⟨(R (R Z2162 u46 46) u58 58),Z6102,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3231,(R Z7155 u111 111),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,Z7461,(R u65 Z34 65)⟩,⟨Z907,(R (R Z4749 u12 12) u76 76),Z907,Z907⟩,⟨Z1640,Z5344,Z1640,Z1640⟩,⟨(R u126 Z2382 126),(R Z6745 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z294,Z3739,(R Z7715 u111 111),Z294⟩,⟨Z1108,(R (R Z4817 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1808,Z5551,Z1808,Z1808⟩,⟨(R u116 Z2644 116),Z6885,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z473,(R (R Z4010 u12 12) u76 76),Z473,Z473⟩,⟨(R u121 Z1276 121),(R (R Z4893 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1990 7),Z5795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z7055,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4459 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1421,(R Z5104 u84 84),Z1421,Z1421⟩,⟨Z2196,Z6218,Z2196,Z2196⟩,⟨Z3317,(R Z7212 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,Z7512,(R u65 Z67 65)⟩,⟨Z942,(R (R (R Z4766 u12 12) u76 76) u84 84),Z942,Z942⟩,⟨(R u65 Z1695 65),Z5401,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2426,Z6769,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z322 71),Z3787,(R Z7779 u111 111),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1849 104),(R Z5644 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u116 Z2700 116),Z6903,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4032 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1336 u94 94),(R Z4934 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u104 Z2069 104),(R Z5840 u120 120),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7078,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4552,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5146 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2240 u111 111),Z6418,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3375,Z7261,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3644,Z7578,Z160⟩,⟨Z978,(R (R Z4783 u12 12) u76 76),Z978,Z978⟩,⟨Z1735,Z5445,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6800,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3862,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z4854 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1893,Z5691,Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),Z6934,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z625,(R Z4124 u84 84),Z625,Z625⟩,⟨Z1368,Z5013,Z1368,Z1368⟩,⟨(R u121 Z2117 121),Z5962,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7098,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z804,Z4655,Z804,Z804⟩,⟨Z1578,(R (R Z5184 u84 84) u120 120),Z1578,Z1578⟩,⟨(R Z2266 u12 12),Z6546,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3427,Z7303,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7404,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z4736 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1603,Z5285,Z1603,Z1603⟩,⟨Z2310,Z6724,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3713,Z7639,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z4804 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1765,(R Z5506 u120 120),Z1765,Z1765⟩,⟨(R u116 Z2599 116),Z6842,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3990 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),(R (R Z4878 u12 12) u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1957,Z5772,Z1957,Z1957⟩,⟨(R u117 Z2864 117),Z6994,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4244 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1394,(R (R Z5070 u84 84) u120 120),Z1394,Z1394⟩,⟨Z2171,Z6122,Z2171,Z2171⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7174,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,Z7470,(R u1 Z38 1)⟩,⟨(R Z911 u84 84),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5373,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2390 126),Z6750,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z298,Z3754,Z7742,Z298⟩,⟨Z1115,(R (R Z4821 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1816,(R Z5574 u120 120),Z1816,Z1816⟩,⟨(R u116 Z2648 116),Z6889,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z485,(R (R Z4015 u12 12) u76 76),Z485,Z485⟩,⟨Z1282,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1282,Z1282⟩,⟨(R u7 Z1996 7),Z5805,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z7060,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4478,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5110 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2210,Z6322,Z2210,Z2210⟩,⟨Z3322,Z7220,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7516,(R u65 Z71 65)⟩,⟨Z958,(R (R Z4770 u12 12) u76 76),Z958,Z958⟩,⟨(R u65 Z1703 65),(R Z5416 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2464 64),Z6780,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3824,(R Z7827 u111 111),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z4839 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1853,Z5665,Z1853,Z1853⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6918,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨Z538,(R (R Z4042 u12 12) u76 76),Z538,Z538⟩,⟨(R Z1340 u94 94),(R Z4949 u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2078 104),Z5845,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3021 57),Z7083,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z773,(R Z4579 u120 120),Z773,Z773⟩,⟨(R Z1499 u125 125),(R Z5155 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2244,Z6454,Z2244,Z2244⟩,⟨Z3382,(R Z7269 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3651,Z7584,(R Z165 u12 12)⟩,⟨Z987,(R (R Z4787 u12 12) u76 76),Z987,Z987⟩,⟨Z1744,(R Z5470 u120 120),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6808,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R (R Z4860 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u117 Z1900 117),(R Z5722 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6939,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z631,(R Z4131 u84 84),Z631,Z631⟩,⟨Z1373,(R Z5026 u120 120),Z1373,Z1373⟩,⟨(R u121 Z2125 121),Z5990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z7104 u111 111),Z3071,Z3071⟩⟩,⟨⟨(R Z809 u76 76),(R Z4683 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1583,Z5193,Z1583,Z1583⟩,⟨Z2270,Z6570,Z2270,Z2270⟩,⟨Z3443,Z7322,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,Z7346,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4707,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1589,(R Z5205 u120 120),Z1589,Z1589⟩,⟨Z2279,Z6638,Z2279,Z2279⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3665,Z7593,(R (R Z191 u76 76) u84 84)⟩,⟨Z1025,(R (R Z4792 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1753,(R Z5485 u120 120),Z1753,Z1753⟩,⟨Z2570,Z6814,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3974 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R (R Z4866 u12 12) u76 76),Z1197,Z1197⟩,⟨Z1919,(R Z5750 u120 120),Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z6951,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z646,(R Z4154 u84 84),Z646,Z646⟩,⟨Z1381,Z5040,Z1381,Z1381⟩,⟨Z2140,(R Z6018 u111 111),Z2140,Z2140⟩,⟨(R u116 Z3117 116),Z7131,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3515,Z7427,(R u65 Z27 65)⟩,⟨Z877,(R (R Z4741 u12 12) u76 76),Z877,Z877⟩,⟨Z1612,(R Z5310 u120 120),Z1612,Z1612⟩,⟨(R (R Z2342 u111 111) u125 125),Z6736,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩⟩,⟨⟨Z270,Z3727,Z7698,Z270⟩,⟨(R Z1097 u30 30),(R (R (R Z4810 u12 12) u76 76) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1788,Z5534,Z1788,Z1788⟩,⟨Z2632,Z6849,Z2632,Z2632⟩⟩,⟨⟨Z436,(R (R Z3998 u12 12) u76 76),Z436,Z436⟩,⟨(R u57 Z1242 57),(R (R Z4884 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z1963 104),Z5781,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2876 u120 120),Z7037,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z683,Z4307,Z683,Z683⟩,⟨Z1403,(R Z5080 u84 84),Z1403,Z1403⟩,⟨Z2183,Z6142,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7195,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7495,(R u1 Z44 1)⟩,⟨(R Z916 u84 84),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u1 Z1666 1),(R Z5387 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z6756,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z315 7),Z3776,(R Z7751 u111 111),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R Z4827 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1827,Z5597,Z1827,Z1827⟩,⟨Z2656,Z6894,Z2656,Z2656⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4022 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1312 u58 58),(R Z4908 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u71 Z2016 71),(R Z5815 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z7068,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4527,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1461,(R Z5119 u84 84),Z1461,Z1461⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,Z7539,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4775 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1714,Z5422,Z1714,Z1714⟩,⟨(R u104 Z2498 104),Z6793,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z4844 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u116 Z1858 116),Z5675,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u117 Z2748 117),Z6923,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z545,(R Z4052 u84 84),Z545,Z545⟩,⟨Z1352,Z4959,Z1352,Z1352⟩,⟨Z2083,(R Z5860 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3045 121),Z7088,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4619,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1562,(R Z5164 u84 84),Z1562,Z1562⟩,⟨Z2253,Z6502,Z2253,Z2253⟩,⟨Z3390,Z7293,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3470,Z7358,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4727 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,Z5239,Z1594,Z1594⟩,⟨Z2289,Z6698,Z2289,Z2289⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3675,Z7605,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4797 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1758,Z5492,Z1758,Z1758⟩,⟨(R (R Z2585 u54 54) u58 58),Z6831,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,(R (R Z4870 u12 12) u76 76),Z1205,Z1205⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5758 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2831,Z6964,Z2831,Z2831⟩⟩,⟨⟨Z651,(R (R Z4178 u84 84) u120 120),Z651,Z651⟩,⟨Z1387,(R Z5055 u120 120),Z1387,Z1387⟩,⟨(R (R Z2159 u46 46) u58 58),Z6058,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7148,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,Z7449,(R u65 Z31 65)⟩,⟨Z895,(R (R Z4745 u12 12) u76 76),Z895,Z895⟩,⟨(R u64 Z1626 64),Z5321,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6740,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨Z290,Z3735,(R Z7709 u111 111),Z290⟩,⟨Z1103,(R (R Z4814 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1793,Z5543,Z1793,Z1793⟩,⟨(R u116 Z2640 116),(R Z6866 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4003 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1270 121),(R (R Z4889 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1969,Z5790,Z1969,Z1969⟩,⟨(R u57 Z2941 57),Z7049,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4411 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1412,(R Z5096 u84 84),Z1412,Z1412⟩,⟨Z2188,Z6190,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7204,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7505,(R u65 Z64 65)⟩,⟨Z928,(R (R (R Z4762 u12 12) u76 76) u84 84),Z928,Z928⟩,⟨(R u65 Z1689 65),(R Z5394 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z6764,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z319 71),Z3783,Z7772,(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z4831 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1846,(R Z5635 u120 120),Z1846,Z1846⟩,⟨Z2665,Z6900,Z2665,Z2665⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4027 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1317,(R Z4920 u84 84),Z1317,Z1317⟩,⟨(R u104 Z2058 104),Z5827,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7073,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4544 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5135 u84 84) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2237 u111 111),(R Z6390 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3359,Z7253,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,(R Z7561 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R (R Z4779 u12 12) u76 76),Z973,Z973⟩,⟨Z1729,(R Z5428 u120 120),Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6797,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3858,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z4849 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5680,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u117 Z2758 117),Z6928,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z618,(R Z4112 u120 120),Z618,Z618⟩,⟨Z1363,Z4983,Z1363,Z1363⟩,⟨(R u57 Z2095 57),(R Z5867 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),Z7095,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z798,Z4643,Z798,Z798⟩,⟨Z1574,(R (R Z5180 u84 84) u120 120),Z1574,Z1574⟩,⟨Z2263,Z6530,Z2263,Z2263⟩,⟨Z3422,Z7298,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7392 u111 111),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1600,Z5271,Z1600,Z1600⟩,⟨(R Z2293 u76 76),Z6717,(R Z2293 u76 76),(R Z2293 u76 76)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3708,(R Z7615 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z4801 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1762,(R Z5500 u120 120),Z1762,Z1762⟩,⟨(R u116 Z2590 116),(R Z6836 u111 111),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3986 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R (R Z4875 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z1954 104),Z5766,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2851 u53 53),Z6978,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z657,Z4203,Z657,Z657⟩,⟨Z1391,(R Z5061 u84 84),Z1391,Z1391⟩,⟨Z2164,Z6110,Z2164,Z2164⟩,⟨Z3255,(R Z7160 u111 111),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z7464,Z35⟩,⟨Z908,(R (R Z4750 u12 12) u76 76),Z908,Z908⟩,⟨Z1649,Z5354,Z1649,Z1649⟩,⟨(R u126 Z2384 126),Z6747,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z295,Z3741,(R Z7727 u111 111),Z295⟩,⟨Z1109,(R (R Z4818 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1813,(R Z5556 u120 120),Z1813,Z1813⟩,⟨(R u116 Z2645 116),Z6886,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z476,(R (R Z4011 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1277 121),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7056,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4460 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1424,(R Z5105 u84 84),Z1424,Z1424⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,⟨Z3318,Z7216,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7513,(R u65 Z68 65)⟩,⟨Z943,(R (R (R Z4767 u12 12) u76 76) u84 84),Z943,Z943⟩,⟨(R u65 Z1698 65),Z5406,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2427,Z6770,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z324 71),Z3789,(R Z7791 u111 111),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z4836 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5650 u120 120),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u116 Z2706 116),Z6905,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z519,(R (R (R Z4038 u12 12) u76 76) u120 120),Z519,Z519⟩,⟨(R Z1337 u94 94),Z4936,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u104 Z2071 104),Z5841,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3018,(R Z7079 u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z745 71),Z4554,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5148 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2241 u111 111),Z6422,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3376,(R Z7262 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3645,Z7580,(R Z162 u12 12)⟩,⟨Z981,(R (R Z4784 u12 12) u76 76),Z981,Z981⟩,⟨Z1740,Z5453,Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6802,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3864,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R (R (R Z4856 u12 12) u76 76) u120 120),Z1177,Z1177⟩,⟨(R Z1894 u53 53),Z5692,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6936,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z626,(R Z4126 u84 84),Z626,Z626⟩,⟨Z1369,(R Z5018 u120 120),Z1369,Z1369⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7099,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4661 u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1580,(R (R Z5190 u84 84) u120 120),Z1580,Z1580⟩,⟨(R Z2267 u12 12),Z6554,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3428,Z7307,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7412,(R u65 Z22 65)⟩,⟨Z859,(R (R Z4737 u12 12) u76 76),Z859,Z859⟩,⟨Z1604,(R Z5289 u120 120),Z1604,Z1604⟩,⟨(R (R Z2318 u46 46) u61 61),Z6732,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z247,Z3715,Z7689,Z247⟩,⟨Z1077,(R (R Z4805 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1770,(R Z5507 u120 120),Z1770,Z1770⟩,⟨(R u116 Z2602 116),Z6844,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3991 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4880 u12 12) u76 76) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1959,Z5773,Z1959,Z1959⟩,⟨(R u117 Z2865 117),Z6997,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4247,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1395,(R Z5071 u84 84),Z1395,Z1395⟩,⟨Z2173,Z6126,Z2173,Z2173⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7175,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7483 u111 111),(R u1 Z39 1)⟩,⟨(R Z912 u84 84),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1657 u128 128),Z5375,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 Z2391 126),Z6751,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3756,Z7744,(R u7 Z305 7)⟩,⟨Z1118,(R (R (R Z4823 u12 12) u76 76) u120 120),Z1118,Z1118⟩,⟨Z1817,(R Z5578 u120 120),Z1817,Z1817⟩,⟨(R u116 Z2649 116),Z6890,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z486,(R (R Z4016 u12 12) u76 76),Z486,Z486⟩,⟨Z1288,(R (R (R Z4902 u12 12) u76 76) u120 120),Z1288,Z1288⟩,⟨(R u7 Z1997 7),Z5806,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7061,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4482,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5112 u84 84) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨Z3323,Z7223,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z7518,Z87⟩,⟨Z961,(R (R Z4771 u12 12) u76 76),Z961,Z961⟩,⟨(R u65 Z1704 65),Z5417,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2473 64),Z6782,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3828,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z4840 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u116 Z1854 116),Z5671,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6919,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4043 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1341,Z4952,Z1341,Z1341⟩,⟨(R (R u104 Z2079 104) u120 120),Z5846,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u57 Z3022 57),Z7084,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z774,(R Z4580 u120 120),Z774,Z774⟩,⟨Z1553,(R Z5156 u84 84),Z1553,Z1553⟩,⟨Z2245,Z6462,Z2245,Z2245⟩,⟨Z3384,Z7272,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3653,Z7588,(R Z166 u12 12)⟩,⟨(R Z992 u52 52),(R (R Z4788 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1746,Z5471,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6809,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3881,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1189,(R (R Z4861 u12 12) u76 76),Z1189,Z1189⟩,⟨(R u117 Z1903 117),Z5732,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6942,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z632,(R Z4136 u84 84),Z632,Z632⟩,⟨Z1375,Z5027,Z1375,Z1375⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3090 64),Z7118,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4684 u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1584,Z5194,Z1584,Z1584⟩,⟨Z2271,Z6574,Z2271,Z2271⟩,⟨Z3445,Z7324,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R Z7350 u111 111),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R Z4723 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1590,Z5207,Z1590,Z1590⟩,⟨Z2280,(R Z6642 u111 111),Z2280,Z2280⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3668,(R Z7594 u111 111),(R (R Z192 u76 76) u84 84)⟩,⟨Z1044,(R (R Z4793 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1754,Z5486,Z1754,Z1754⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6818,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z3975 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1200,(R (R Z4867 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1924,(R Z5751 u120 120),Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6953,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z647,(R Z4160 u84 84),Z647,Z647⟩,⟨Z1384,Z5046,Z1384,Z1384⟩,⟨Z2145,Z6026,Z2145,Z2145⟩,⟨(R Z3120 u128 128),Z7133,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z7437,(R u65 Z28 65)⟩,⟨Z879,(R (R Z4742 u12 12) u76 76),Z879,Z879⟩,⟨Z1614,(R Z5311 u120 120),Z1614,Z1614⟩,⟨(R (R Z2344 u111 111) u125 125),Z6737,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩⟩,⟨⟨Z287,Z3729,(R Z7702 u111 111),Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4811 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R Z2635 u52 52),Z6852,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z440,(R (R Z3999 u12 12) u76 76),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z1965 104),(R Z5786 u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u64 Z2887 64),Z7039,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z689,(R Z4358 u120 120),Z689,Z689⟩,⟨Z1405,(R Z5081 u84 84),Z1405,Z1405⟩,⟨Z2185,Z6154,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7198,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3568,Z7497,(R u1 Z45 1)⟩,⟨Z917,(R (R (R Z4759 u12 12) u76 76) u84 84),Z917,Z917⟩,⟨(R u1 Z1672 1),Z5388,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,Z6757,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z316 7),Z3778,Z7755,(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R (R Z4828 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1833,Z5609,Z1833,Z1833⟩,⟨Z2657,Z6895,Z2657,Z2657⟩⟩,⟨⟨Z491,(R (R Z4023 u12 12) u76 76),Z491,Z491⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4915 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2019 71),Z5817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7069,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4531,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5121 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2230,Z6370,Z2230,Z2230⟩,⟨Z3353,(R Z7245 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R Z7543 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R Z4776 u12 12) u76 76),Z969,Z969⟩,⟨Z1723,Z5424,Z1723,Z1723⟩,⟨(R (R Z2503 u111 111) u128 128),Z6794,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z3840,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4846 u12 12) u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1859,(R Z5677 u120 120),Z1859,Z1859⟩,⟨(R u117 Z2749 117),Z6924,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,⟨Z1358,(R Z4963 u120 120),Z1358,Z1358⟩,⟨(R u57 Z2086 57),(R Z5861 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7091,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z787,Z4631,Z787,Z787⟩,⟨Z1564,(R Z5172 u84 84),Z1564,Z1564⟩,⟨Z2254,Z6506,Z2254,Z2254⟩,⟨Z3412,Z7294,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R Z7367 u111 111),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4728 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,Z5245,Z1595,Z1595⟩,⟨(R Z2290 u76 76),Z6713,(R Z2290 u76 76),(R Z2290 u76 76)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,Z7608,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R (R Z4798 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1759,Z5493,Z1759,Z1759⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6832,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1207,(R (R Z4871 u12 12) u76 76),Z1207,Z1207⟩,⟨(R u104 Z1951 104),Z5759,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2832,Z6967,Z2832,Z2832⟩⟩,⟨⟨Z652,(R (R Z4180 u84 84) u120 120),Z652,Z652⟩,⟨Z1388,(R Z5058 u84 84),Z1388,Z1388⟩,⟨(R Z2160 u58 58),Z6074,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7149 u111 111),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z7454,(R u65 Z32 65)⟩,⟨Z897,(R (R Z4746 u12 12) u76 76),Z897,Z897⟩,⟨Z1637,(R Z5324 u120 120),Z1637,Z1637⟩,⟨(R u126 Z2377 126),Z6741,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z292,Z3737,Z7711,Z292⟩,⟨Z1105,(R (R Z4815 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨(R u116 Z2642 116),(R Z6878 u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4004 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1271 121),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1975,(R Z5793 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z7050 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4415,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1415 u12 12),(R Z5101 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7208,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z7506,(R u65 Z65 65)⟩,⟨Z938,(R (R (R Z4763 u12 12) u76 76) u84 84),Z938,Z938⟩,⟨(R u65 Z1692 65),Z5397,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,Z6765,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z320 71),Z3784,(R Z7773 u111 111),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z4832 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u116 Z1847 116),Z5636,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2694 116),Z6901,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4028 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,Z4921,Z1322,Z1322⟩,⟨(R u104 Z2061 104),Z5830,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7074,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4547,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1485,(R Z5137 u84 84),Z1485,Z1485⟩,⟨(R Z2238 u111 111),Z6406,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3372,Z7257,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3641,Z7563,(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,(R (R (R Z4781 u12 12) u76 76) u120 120),Z975,Z975⟩,⟨Z1732,Z5431,Z1732,Z1732⟩,⟨(R u57 Z2522 57),Z6798,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z4850 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u116 Z1864 116),Z5682,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u117 Z2761 117),Z6932,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z620,Z4115,Z620,Z620⟩,⟨Z1365,Z5001,Z1365,Z1365⟩,⟨(R u121 Z2112 121),(R Z5872 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3056 121),Z7096,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z799,Z4644,Z799,Z799⟩,⟨Z1576,(R Z5181 u84 84),Z1576,Z1576⟩,⟨(R Z2264 u12 12),Z6538,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3424,Z7299,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7398,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z4734 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1601,(R Z5274 u120 120),Z1601,Z1601⟩,⟨(R Z2294 u76 76),Z6719,(R Z2294 u76 76),(R Z2294 u76 76)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3710,(R Z7627 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z4802 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1763,Z5501,Z1763,Z1763⟩,⟨Z2596,Z6840,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3987 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4876 u12 12) u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1955,Z5768,Z1955,Z1955⟩,⟨(R u117 Z2862 117),Z6982,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z663,Z4211,Z663,Z663⟩,⟨Z1392,(R Z5065 u84 84),Z1392,Z1392⟩,⟨Z2166,Z6114,Z2166,Z2166⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7167 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3533,(R Z7465 u111 111),(R u1 Z36 1)⟩,⟨Z909,(R (R (R Z4751 u12 12) u76 76) u84 84),Z909,Z909⟩,⟨(R (R Z1654 u94 94) u128 128),Z5362,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2386 126),Z6748,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z296,Z3750,Z7729,Z296⟩,⟨Z1112,(R (R Z4819 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1814,(R Z5569 u120 120),Z1814,Z1814⟩,⟨(R u116 Z2646 116),Z6887,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z483,(R (R Z4012 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1279 121),(R (R Z4896 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1993 7),(R Z5799 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z7058,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨Z1427,(R Z5106 u84 84),Z1427,Z1427⟩,⟨Z2204,Z6294,Z2204,Z2204⟩,⟨Z3319,Z7217,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7514,(R u65 Z69 65)⟩,⟨Z954,(R (R Z4768 u12 12) u76 76),Z954,Z954⟩,⟨(R u65 Z1700 65),Z5407,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6775,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z3822,(R Z7800 u111 111),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z4837 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1851 104),(R Z5651 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R u116 Z2713 116) u120 120),Z6906,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z531,(R (R (R Z4039 u12 12) u76 76) u120 120),Z531,Z531⟩,⟨Z1338,Z4938,Z1338,Z1338⟩,⟨(R u104 Z2074 104),Z5842,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3019 57),Z7081,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4567,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5150 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨Z3378,Z7265,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3647,Z7581,(R Z163 u12 12)⟩,⟨Z982,(R (R Z4785 u12 12) u76 76),Z982,Z982⟩,⟨Z1741,Z5458,Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z6803 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z4857 u12 12) u76 76),Z1182,Z1182⟩,⟨(R Z1895 u53 53),Z5707,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6937,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z628,(R Z4128 u84 84),Z628,Z628⟩,⟨Z1370,Z5019,Z1370,Z1370⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7100,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4663 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1581,(R (R Z5191 u84 84) u120 120),Z1581,Z1581⟩,⟨(R Z2268 u12 12),(R Z6558 u111 111),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3430,Z7308,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7413,(R u65 Z23 65)⟩,⟨Z864,(R (R Z4738 u12 12) u76 76),Z864,Z864⟩,⟨Z1605,Z5292,Z1605,Z1605⟩,⟨(R (R Z2320 u46 46) u61 61),Z6733,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z267,Z3716,Z7690,Z267⟩,⟨Z1079,(R (R Z4806 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1771,Z5509,Z1771,Z1771⟩,⟨Z2605,(R Z6845 u111 111),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3992 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4881 u12 12) u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨(R u117 Z2866 117),Z7009,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4248,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1396,(R Z5072 u84 84),Z1396,Z1396⟩,⟨Z2175,Z6130,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7177,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,Z7490,(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5379 u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6753,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3757,(R Z7745 u111 111),(R u7 Z306 7)⟩,⟨Z1121,(R (R Z4824 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨Z2651,Z6891,Z2651,Z2651⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4018 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1290,(R (R Z4903 u12 12) u76 76),Z1290,Z1290⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5808 u120 120),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2955 121),Z7064,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4507,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5115 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2219,Z6354,Z2219,Z2219⟩,⟨Z3326,Z7227,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3606,(R Z7519 u111 111),Z88⟩,⟨(R Z964 u84 84),(R (R Z4772 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1706,Z5419,Z1706,Z1706⟩,⟨(R u104 Z2491 104),Z6783,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u71 Z329 71),Z3830,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z4841 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1855 104),Z5672,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6920,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4044 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1346,Z4953,Z1346,Z1346⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5850 u120 120),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u57 Z3032 57),Z7085,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z779 u12 12),Z4583,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1554,(R Z5158 u84 84),Z1554,Z1554⟩,⟨Z2247,Z6466,Z2247,Z2247⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3658,Z7589,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z994 u52 52),(R (R Z4789 u12 12) u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6810,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3895 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1193,(R (R Z4862 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u117 Z1905 117),(R Z5735 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6943 u111 111),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z635,(R Z4142 u84 84),Z635,Z635⟩,⟨Z1376,Z5036,Z1376,Z1376⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7124,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z811,Z4687,Z811,Z811⟩,⟨Z1585,Z5195,Z1585,Z1585⟩,⟨Z2273,Z6602,Z2273,Z2273⟩,⟨Z3446,Z7328,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38271 ok38271)
