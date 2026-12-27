import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s20537 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008923975550238806) (lf 155653) (lf 155653)) (node (lf 2080959) (lf 138002668585034) (lf 2080959) (lf 2080959)) (lf 61029808136231) (lf 3359063)) (node (node (lf 1245335) (lf 1117015865373229114) (lf 1245335) (lf 1245335)) (node (lf 100344827939107644646129676) (lf 87963749056524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1144046262788374758) (lf 11543969836)) (node (node (lf 1315075282931302404) (lf 1117024664016519264) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 119311441649815) (lf 90164919828506) (lf 119311441649815) (lf 119311441649815)) (lf 2056315) (lf 16644669516)) (node (node (lf 11216124826914795126800) (lf 138002668584986) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832738461) (lf 891817184522125354) (lf 14832738461) (lf 14832738461)) (lf 3260687) (lf 136355549216880))) (node (node (node (lf 188423) (lf 8043618180232095678508) (lf 188423) (lf 188423)) (node (lf 1613893) (lf 7010438362724686807048) (lf 1613893) (lf 1613893)) (lf 59930564976683) (lf 3514795)) (node (node (lf 972865490711134356) (lf 1117009269511323724) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7449862223) (lf 1071961172301299724) (lf 7449862223) (lf 7449862223)) (lf 132507057660081) (lf 16644276252)) (node (node (lf 92919941079177) (lf 16845283402) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311441764505) (lf 999913472794427418) (lf 119311441764505) (lf 119311441764505)) (lf 2105565) (lf 128657893703776)) (node (node (lf 417831) (lf 1130512369261789222) (lf 417831) (lf 417831)) (node (lf 139653010940122) (lf 7969849220534656024624) (lf 139653010940122) (lf 139653010940122)) (lf 3178785) (lf 1008905283047260188))) (node (node (node (lf 9887797121270329483268) (lf 1117021361991925804) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15436792007) (lf 7674593206973476683784) (lf 15436792007) (lf 15436792007)) (lf 7584194661) (lf 3342703)) (node (node (lf 33537051025421) (lf 8486511196778003169364) (lf 33537051025421) (lf 33537051025421)) (node (lf 6107603027) (lf 999880487445282836) (lf 6107603027) (lf 6107603027)) (lf 2023651) (lf 125355869110316)) (node (node (lf 10994736881380184383522) (lf 1130525561388253192) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1794139) (lf 855774093314965540) (lf 1794139) (lf 1794139)) (lf 140204310388959) (lf 17047683198)) (node (node (lf 34638576050203) (lf 16844931114) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 891817186803892286) (lf 141302345375905) (lf 141302345375905)) (lf 3309867) (lf 8486457122796149047324))) (node (node (node (lf 5436088337) (lf 136354744139876) (lf 5436088337) (lf 5436088337)) (node (lf 58829979639883) (lf 8191246156226359771144) (lf 58829979639883) (lf 58829979639883)) (lf 8855504637150434525356) (lf 3416479)) (node (node (lf 4228112407) (lf 1117015867520712794) (lf 4228112407) (lf 4228112407)) (node (lf 9003002018649834406084) (lf 792716002755739670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800663) (lf 112162668904506)) (node (node (lf 1062952877965025444) (lf 855765300913094676) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241869853) (lf 7969849215037097885734) (lf 6241869853) (lf 6241869853)) (lf 3318163) (lf 136353670168660)) (node (node (lf 12685107381) (lf 1130512370872401982) (lf 12685107381) (lf 12685107381)) (node (lf 57731139264581) (lf 8781650087062056714310) (lf 57731139264581) (lf 57731139264581)) (lf 3211591) (lf 98967590600748)))) (node (node (node (node (lf 548883) (lf 1008926174573494362) (lf 548883) (lf 548883)) (node (lf 4228259873) (lf 999913474338046032) (lf 4228259873) (lf 4228259873)) (lf 1108016365720846534) (lf 3359067)) (node (node (lf 1753239) (lf 8855473085556978401338) (lf 1753239) (lf 1753239)) (node (lf 129757137731789) (lf 90164919828492) (lf 129757137731789) (lf 129757137731789)) (lf 139654017663206) (lf 15033630816)) (node (node (lf 125905692598437) (lf 1117021365750022244) (lf 125905692598437) (lf 125905692598437)) (node (lf 122609976533143) (lf 4966400026) (lf 122609976533143) (lf 122609976533143)) (lf 1007675) (lf 126458199326806)) (node (node (lf 16107577512) (lf 1130500274231050272) (lf 16107577512) (lf 16107577512)) (node (lf 69825498701915) (lf 104460584468522) (lf 69825498701915) (lf 69825498701915)) (lf 3195157) (lf 954855490448949276))) (node (node (node (lf 1188959098322862084) (lf 8412634126500250615852) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369609413) (lf 855758700152045576) (lf 15369609413) (lf 15369609413)) (lf 109412288176133265261609034) (lf 3506533)) (node (node (lf 32437673631771) (lf 9371927886321861476428) (lf 32437673631771) (lf 32437673631771)) (node (lf 12396644407632502292496) (lf 118753161986060) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1085498367919390896) (lf 14362673238)) (node (node (lf 96768366002340) (lf 1130491476527284232) (lf 96768366002340) (lf 96768366002340)) (node (lf 14564384921) (lf 87965896622112) (lf 14564384921) (lf 14564384921)) (lf 1941725) (lf 131956697071716)) (node (node (lf 974911) (lf 137999849963558) (lf 974911) (lf 974911)) (node (lf 53332690018385) (lf 891809488209231920) (lf 53332690018385) (lf 53332690018385)) (lf 3195173) (lf 8633913981795782049820))) (node (node (node (lf 647185) (lf 963882482523619404) (lf 647185) (lf 647185)) (node (lf 14564335815) (lf 855758700152176648) (lf 14564335815) (lf 14564335815)) (lf 7315693613) (lf 3359091)) (node (node (lf 103914654638229) (lf 1117019165652992084) (lf 103914654638229) (lf 103914654638229)) (node (lf 6107586627) (lf 8781505944386189901844) (lf 6107586627) (lf 6107586627)) (lf 2056371) (lf 16644407340)) (node (node (lf 33538393350187) (lf 137999446966284) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232909840411) (lf 855774094120435748) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099733975230) (lf 1053928084913078300)) (node (node (lf 94905178115550791936065562) (lf 138004682096682) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9445746397716005126304) (lf 1071961172301398078) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309873) (lf 1117010365801742364))) (node (node (node (lf 5570256915) (lf 9371864826031473524794) (lf 5570256915) (lf 5570256915)) (node (lf 12175328519692063703115) (lf 999873890375778312) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 69826572574823) (lf 3539325)) (node (node (lf 10625756950164884652048) (lf 8855473103149164445786) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1761367) (lf 8191210135125922136086) (lf 1761367) (lf 1761367)) (lf 974935) (lf 123157785346106)) (node (node (lf 3288719403) (lf 1130507970141470742) (lf 3288719403) (lf 3288719403)) (node (lf 6241820749) (lf 882796791396335654) (lf 6241820749) (lf 6241820749)) (lf 3227913) (lf 1144031963297857622)) (node (node (lf 12685058205) (lf 1130517868430622782) (lf 12685058205) (lf 12685058205)) (node (lf 107598678076773038304280612) (lf 999917870841004106) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195211) (lf 123157383282784)))) (node (node (node (node (lf 1409359877) (lf 136354475606112) (lf 1409359877) (lf 1409359877)) (node (lf 1441185969645944864) (lf 138004682096744) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1108016365720617126) (lf 3490139)) (node (node (lf 88520954929289) (lf 1117021362931449914) (lf 88520954929289) (lf 88520954929289)) (node (lf 5436465223) (lf 122052099260428) (lf 5436465223) (lf 5436465223)) (lf 62129856716849) (lf 17046896766)) (node (node (lf 125356406538405) (lf 1117024664419172454) (lf 125356406538405) (lf 125356406538405)) (node (lf 9076770979996205891734) (lf 891817184522125338) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056379) (lf 126458467762266)) (node (node (lf 12550840499) (lf 137999447310368) (lf 12550840499) (lf 12550840499)) (node (lf 105785658228184424664121374) (lf 1071965570347876394) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227927) (lf 1080956280015552540))) (node (node (node (lf 145136608681990) (lf 1117009267363840044) (lf 145136608681990) (lf 145136608681990)) (node (lf 56630151012419) (lf 720650712136286216) (lf 56630151012419) (lf 56630151012419)) (lf 137454927315179) (lf 3359083)) (node (node (lf 10404224882845128286226) (lf 1117018065604477004) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12396716473473078755344) (lf 81366679240724) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 974947) (lf 2031784)) (node (node (lf 32438747504683) (lf 891787500862357512) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711885013) (lf 7969849211738563002400) (lf 16711885013) (lf 16711885013)) (lf 2089087) (lf 131956831289446)) (node (node (lf 4228276263) (lf 138000520839210) (lf 4228276263) (lf 4228276263)) (node (lf 12986944728738600517712) (lf 96764003172400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559) (lf 8265060165114212745244))) (node (node (node (lf 9961593105864873607174) (lf 1008922876843917396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 14564237449) (lf 792708306174345224) (lf 14564237449) (lf 14564237449)) (lf 15906726093) (lf 3506547)) (node (node (lf 120958896832669) (lf 1117012568717344854) (lf 120958896832669) (lf 120958896832669)) (node (lf 119861130461395) (lf 738672807227195414) (lf 119861130461395) (lf 119861130461395)) (lf 9224480056518695862450) (lf 14362771542)) (node (node (lf 33538124898317) (lf 104461859536908) (lf 33538124898317) (lf 33538124898317)) (node (lf 1126021967399051474) (lf 855775192826593318) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 17249018097) (lf 131952670867568)) (node (node (lf 137451705688242) (lf 96764875587632) (lf 137451705688242) (lf 137451705688242)) (node (lf 7181475939) (lf 999903577860980798) (lf 7181475939) (lf 7181475939)) (lf 3506491) (lf 8855446047466539712540))) (node (node (node (lf 99516339658901) (lf 1117010367815008314) (lf 99516339658901) (lf 99516339658901)) (node (lf 51132727140427) (lf 855765297221763084) (lf 51132727140427) (lf 51132727140427)) (lf 69826438324303) (lf 3441023)) (node (node (lf 15033704600) (lf 1117021365078933594) (lf 15033704600) (lf 15033704600)) (node (lf 48934106488855) (lf 936831191234461718) (lf 48934106488855) (lf 48934106488855)) (lf 17114783975) (lf 131953878499386)) (node (node (lf 3154468903) (lf 137999446966298) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 972868784883318822) (lf 14832853205) (lf 14832853205)) (lf 3178765) (lf 1026943870544150624)) (node (node (lf 8523341883) (lf 1071961172771455038) (lf 8523341883) (lf 8523341883)) (lf 1099008066820260004) (lf 3178833) (lf 139650057699454)))) (node (node (node (node (lf 2483134469) (lf 837768498280611884) (lf 2483134469) (lf 2483134469)) (node (lf 5570617411) (lf 74771756843016) (lf 5570617411) (lf 5570617411)) (lf 197919610052708) (lf 3408225)) (node (node (lf 119307817394325) (lf 8265096220299510841420) (lf 119307817394325) (lf 119307817394325)) (node (lf 6375989323) (lf 104458571202572) (lf 6375989323) (lf 6375989323)) (lf 13577312605488510795824) (lf 119857237147676)) (node (node (lf 15436415143) (lf 1144050660901109872) (lf 15436415143) (lf 15436415143)) (node (lf 1549291054346977364) (lf 104460584468506) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2056429) (lf 16644784218)) (node (node (lf 1098977826827436180) (lf 1130507971080994852) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862871) (lf 6979928106) (lf 140202833862871) (lf 140202833862871)) (lf 3244315) (lf 8633850931400998748188))) (node (node (node (lf 42333143932933) (lf 8855464070661142249516) (lf 42333143932933) (lf 42333143932933)) (node (lf 12027736546106338197510) (lf 6494001586253917896712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584194667) (lf 3506539)) (node (node (lf 1286173) (lf 1144050658485190732) (lf 1286173) (lf 1286173)) (node (lf 16175079633) (lf 7010483405318030360596) (lf 16175079633) (lf 16175079633)) (lf 111830139851395718072385586) (lf 112161729380396)) (node (node (lf 58827831861283) (lf 134699301814280) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101272217) (lf 936836688792600608) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902529118) (lf 16644915306)) (node (node (lf 34638710399003) (lf 138001997414442) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179297) (lf 882809987549134910) (lf 123710025179297) (lf 123710025179297)) (lf 3162411) (lf 1117004868243521564))) (node (node (node (lf 5435957261) (lf 136353804615766) (lf 5435957261) (lf 5435957261)) (node (lf 118760544960648) (lf 855758702970912776) (lf 118760544960648) (lf 118760544960648)) (lf 16175177901) (lf 3187075)) (node (node (lf 4228128799) (lf 1117021364810498134) (lf 4228128799) (lf 4228128799)) (node (lf 102762974726248130400632900) (lf 8781397859094644441110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007269) (lf 15704948842)) (node (node (lf 90673421238059478307602444) (lf 8254996492) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1810525) (lf 7010555472807673069606) (lf 1810525) (lf 1810525)) (lf 3187075) (lf 116560313385044)) (node (node (lf 4094124061) (lf 1130525564072607792) (lf 4094124061) (lf 4094124061)) (node (lf 15772459235) (lf 8191291225207982391364) (lf 15772459235) (lf 15772459235)) (lf 3522881) (lf 1117019161894895644))) (node (node (node (lf 116558702772373) (lf 8634058113476532584506) (lf 116558702772373) (lf 116558702772373)) (node (lf 51132458688525) (lf 2818785292) (lf 51132458688525) (lf 51132458688525)) (lf 132507192090855) (lf 12482723847)) (node (node (lf 2886000675) (lf 1144050659424714842) (lf 2886000675) (lf 2886000675)) (node (lf 103367511432038939215151174) (lf 855771894291628058) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140754200477940) (lf 123158993305676)) (node (node (lf 7449468967) (lf 104461456883738) (lf 7449468967) (lf 7449468967)) (node (lf 15101305037) (lf 999890383721447462) (lf 15101305037) (lf 15101305037)) (lf 3293453) (lf 1144037460855996512)) (node (node (lf 69823216705567) (lf 1130525565549002822) (lf 69823216705567) (lf 69823216705567)) (lf 65428391796839) (lf 3391829) (lf 1008922876038611028))))) (node (node (node (node (node (lf 286725) (lf 1035945573314510934) (lf 286725) (lf 286725)) (node (lf 17047216314) (lf 122053643190346) (lf 17047216314) (lf 17047216314)) (lf 108203214782563297027211302) (lf 3424599)) (node (node (lf 14362542231) (lf 9371954898024021098554) (lf 14362542231) (lf 14362542231)) (node (lf 1062970472298815684) (lf 855771894291628044) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 131957436268774) (lf 1474712)) (node (node (lf 10773348923200854310916) (lf 1144050659827368032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 122609976631495) (lf 855775192826560538) (lf 122609976631495) (lf 122609976631495)) (lf 1040507) (lf 139651667968076)) (node (node (lf 132503030833321) (lf 138003608223770) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826911) (lf 104458571202602) (lf 1826911) (lf 1826911)) (lf 3293455) (lf 139654620971134))) (node (node (node (lf 319495) (lf 8633913990591875072044) (lf 319495) (lf 319495)) (node (lf 46734412128323) (lf 7305586267904576503816) (lf 46734412128323) (lf 46734412128323)) (lf 61030076801099) (lf 3375461)) (node (node (lf 972861642219094152) (lf 9371900864724097204300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1712209) (lf 107757106135052) (lf 1712209) (lf 1712209)) (lf 141303419117745) (lf 139648446742556)) (node (node (lf 97318121824393) (lf 138003608412254) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101272279) (lf 1071978764487606298) (lf 15101272279) (lf 15101272279)) (lf 2105533) (lf 131956428636256)) (node (node (lf 417815) (lf 91267317448742) (lf 417815) (lf 417815)) (node (lf 139653010940118) (lf 8191210149419573297200) (lf 139653010940118) (lf 139653010940118)) (lf 3211553) (lf 136351522717724))) (node (node (node (lf 9887797121271134814221) (lf 1117024660526858284) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 14027382981) (lf 7969741112153366380552) (lf 14027382981) (lf 14027382981)) (lf 7584194637) (lf 3375473)) (node (node (lf 51129237069837) (lf 8855446078252865290324) (lf 51129237069837) (lf 51129237069837)) (node (lf 5704933443) (lf 792714903244111892) (lf 5704933443) (lf 5704933443)) (lf 2023635) (lf 126455380754476)) (node (node (lf 10994736881380318601250) (lf 1130534357481406472) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 52233044189259) (lf 90164919877668) (lf 52233044189259) (lf 52233044189259)) (lf 140203773386943) (lf 774704908015599644)) (node (node (lf 32439015923739) (lf 138002668585002) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191888) (lf 8781541996272953114686) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457325) (lf 8855392004271011168284))) (node (node (node (lf 5436219409) (lf 8043699252721969889338) (lf 5436219409) (lf 5436219409)) (node (lf 58829979607107) (lf 8781541966586139164680) (lf 58829979607107) (lf 58829979607107)) (lf 1957999) (lf 3441021)) (node (node (lf 6375858207) (lf 9371954915616207143002) (lf 6375858207) (lf 6375858207)) (node (lf 9003002018649834406036) (lf 7305766419586253045782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1040503) (lf 117660227125306)) (node (node (lf 129754184655012) (lf 137998775828502) (lf 129754184655012) (lf 129754184655012)) (node (lf 6510321749) (lf 8191210143922015158310) (lf 6510321749) (lf 6510321749)) (lf 3482023) (lf 981902376712224854)) (node (node (lf 12685107373) (lf 104461456982078) (lf 12685107373) (lf 12685107373)) (node (lf 59930430971973) (lf 972891874627551306) (lf 59930430971973) (lf 59930430971973)) (lf 3227975) (lf 112162267005004)))) (node (node (node (node (lf 548899) (lf 1080983768611553370) (lf 548899) (lf 548899)) (node (lf 499761) (lf 1130525566220091472) (lf 499761) (lf 499761)) (lf 1108016365720846502) (lf 3391835)) (node (node (lf 88520954929301) (lf 1117019163908161594) (lf 88520954929301) (lf 88520954929301)) (node (lf 129757137707204) (lf 91264431472652) (lf 129757137707204) (lf 129757137707204)) (lf 1974385) (lf 15436284006)) (node (node (lf 125906229469349) (lf 1117024664284954724) (lf 125906229469349) (lf 125906229469349)) (node (lf 135804116066455) (lf 122052099260442) (lf 135804116066455) (lf 135804116066455)) (lf 2089211) (lf 16644751446)) (node (node (lf 131953275011240) (lf 855771897982861344) (lf 131953275011240) (lf 131953275011240)) (node (lf 69825498701911) (lf 1071961172301299754) (lf 69825498701911) (lf 69825498701911)) (lf 3227925) (lf 963862689703706652))) (node (node (node (lf 1188959098322862084) (lf 8633995055385167888428) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369674949) (lf 891787497707880456) (lf 15369674949) (lf 15369674949)) (lf 109412288176133265261609002) (lf 3539301)) (node (node (lf 50031738724379) (lf 1117015866581188684) (lf 50031738724379) (lf 50031738724379)) (node (lf 12396716465226540220432) (lf 122052099522572) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 9445818464107209818288) (lf 14631108698)) (node (node (lf 92919873962120) (lf 1130494775062216712) (lf 92919873962120) (lf 92919873962120)) (node (lf 136903762043033) (lf 792721500313878560) (lf 136903762043033) (lf 136903762043033)) (lf 1941693) (lf 16644866148)) (node (node (lf 319511) (lf 1130525563401519142) (lf 319511) (lf 319511)) (node (lf 53332690018337) (lf 936845484885622832) (lf 53332690018337) (lf 53332690018337)) (lf 3227941) (lf 1116994972638724124))) (node (node (node (lf 385055) (lf 1026932877306921036) (lf 385055) (lf 385055)) (node (lf 14027382921) (lf 891787497708011528) (lf 14027382921) (lf 14027382921)) (lf 7315497005) (lf 3391859)) (node (node (lf 121506840682645) (lf 1117021364676280404) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430150867) (lf 82468338352150) (lf 14430150867) (lf 14430150867)) (lf 1859795) (lf 139649520484396)) (node (node (lf 26941055131661) (lf 16844668940) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033349713947) (lf 7969849213937586257956) (lf 50033349713947) (lf 50033349713947)) (lf 17249067257) (lf 1080949682677350428)) (node (node (lf 1126004373065261234) (lf 855780694075883568) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9445746397715736690848) (lf 936853183077679166) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359035) (lf 1117012564825030684))) (node (node (node (lf 1220629) (lf 1117009268303364154) (lf 1220629) (lf 1220629)) (node (lf 12175328519692063694914) (lf 74773770616840) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 69826438324327) (lf 3359103)) (node (node (lf 123705863938201) (lf 1117019166055645274) (lf 123705863938201) (lf 123705863938201)) (node (lf 48934106587159) (lf 855766399552307222) (lf 48934106587159) (lf 48934106587159)) (lf 17114800375) (lf 125356808634426)) (node (node (lf 3288719399) (lf 137998776221718) (lf 3288719399) (lf 3288719399)) (node (lf 6241820701) (lf 891803990651093030) (lf 6241820701) (lf 6241820701)) (lf 3260681) (lf 1008926173499752538)) (node (node (lf 12684992669) (lf 1130522266477199422) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076771388835266596) (lf 1071978764487606346) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342667) (lf 125356406538340)))) (node (node (node (node (lf 2483101701) (lf 1144037461929738336) (lf 2483101701) (lf 2483101701)) (node (lf 4765294659) (lf 747672307484426248) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 3244383)) (node (node (lf 119307817394327) (lf 9371999934020294885434) (lf 119307817394327) (lf 119307817394327)) (node (lf 6376005711) (lf 855780690384781324) (lf 6376005711) (lf 6376005711)) (lf 62129454063665) (lf 11275567132)) (node (node (lf 125356406571173) (lf 1144050660230021222) (lf 125356406571173) (lf 125356406571173)) (node (lf 9076798001593970114710) (lf 104458571202586) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 893021) (lf 1053962166686400519)) (node (node (lf 103915996881045) (lf 1130517866417356832) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658223678075989245982) (lf 114354578604074) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277079) (lf 136350717411356))) (node (node (node (lf 11342651529) (lf 1117010366875484204) (lf 11342651529) (lf 11342651529)) (node (lf 56630687883331) (lf 7010501413119470108680) (lf 56630687883331) (lf 56630687883331)) (lf 137454793089250) (lf 3391851)) (node (node (lf 10404368998033204142098) (lf 1117019165116121164) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15101206733) (lf 855765297221812244) (lf 15101206733) (lf 15101206733)) (lf 974931) (lf 17047027838)) (node (node (lf 32438613270563) (lf 891787501265010696) (lf 32438613270563) (lf 32438613270563)) (node (lf 14564368537) (lf 8191210140623480274976) (lf 14564368537) (lf 14564368537)) (lf 69826975227999) (lf 16644882534)) (node (node (lf 3422871575) (lf 104461456883754) (lf 3422871575) (lf 3422871575)) (node (lf 12986944728738600517664) (lf 1071953475720003632) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227943) (lf 8412634117704157593628))) (node (node (node (lf 1140957193) (lf 136353670398036) (lf 1140957193) (lf 1140957193)) (node (lf 14564335753) (lf 7305766411889671651336) (lf 14564335753) (lf 14564335753)) (lf 15906726061) (lf 3539315)) (node (node (lf 120958896808084) (lf 1117015867252277334) (lf 120958896808084) (lf 120958896808084)) (node (lf 1744981) (lf 747680006481952790) (lf 1744981) (lf 1744981)) (lf 958565) (lf 14631207002)) (node (node (lf 59926403964941) (lf 138001460477964) (lf 59926403964941) (lf 59926403964941)) (node (lf 137453853442267) (lf 891803990382428198) (lf 137453853442267) (lf 137453853442267)) (lf 17249018081) (lf 16644374680)) (node (node (lf 1548349) (lf 96765278240816) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 8781650082664010203198) (lf 7181492323) (lf 7181492323)) (lf 3522875) (lf 1117015863359963164))) (node (node (node (lf 117108525703317) (lf 9371909862027747311674) (lf 117108525703317) (lf 117108525703317)) (node (lf 59928820162635) (lf 81368826675212) (lf 59928820162635) (lf 59928820162635)) (lf 110621361578709332567834670) (lf 3473791)) (node (node (lf 123156108116120) (lf 9371999951612480929882) (lf 123156108116120) (lf 123156108116120)) (node (lf 52232641470535) (lf 82470352011286) (lf 52232641470535) (lf 52232641470535)) (lf 17114783959) (lf 16644522042)) (node (node (lf 4228243499) (lf 137999849668634) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 999890383050194982) (lf 14832853197) (lf 14832853197)) (lf 3195149) (lf 1035951069798908000)) (node (node (lf 1040447) (lf 1130534361105285182) (lf 1040447) (lf 1040447)) (lf 1099004218327990436) (lf 3211601) (lf 1080966176425508922)))) (node (node (node (node (lf 4630618117) (lf 981883686356729900) (lf 4630618117) (lf 4630618117)) (node (lf 5570650179) (lf 6124985639985762959368) (lf 5570650179) (lf 5570650179)) (lf 1925227) (lf 3440993)) (node (node (lf 119307280490633) (lf 8412670172889455689804) (lf 119307280490633) (lf 119307280490633)) (node (lf 7449731147) (lf 972881979022753804) (lf 7449731147) (lf 7449731147)) (lf 132507192107185) (lf 123155772080156)) (node (node (lf 15436415143) (lf 16845283354) (lf 15436415143) (lf 15436415143)) (node (lf 123709622509781) (lf 1071961172301299738) (lf 123709622509781) (lf 123709622509781)) (lf 2056413) (lf 139652607492186)) (node (node (lf 9002857884217955877012) (lf 137999849701414) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202699612375) (lf 999917870841004074) (lf 140202699612375) (lf 140202699612375)) (lf 3277083) (lf 1116987276057215004))) (node (node (node (lf 42334217805837) (lf 1117018063456993324) (lf 42334217805837) (lf 42334217805837)) (node (lf 12027736550504854511622) (lf 7010510420318724866056) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7315742821) (lf 3162479)) (node (node (lf 18143888236565) (lf 1117010369559838804) (lf 18143888236565) (lf 18143888236565)) (node (lf 131956429430988) (lf 720657309206052884) (lf 131956429430988) (lf 131956429430988)) (lf 2056437) (lf 117659287601196)) (node (node (lf 10994520702001000833058) (lf 74775045685256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 136904298930329) (lf 972865486348435488) (lf 136904298930329) (lf 136904298930329)) (lf 14093884496544902529086) (lf 139653681234026)) (node (node (lf 33539064487979) (lf 7852343338) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025113761) (lf 891817184790626366) (lf 123710025113761) (lf 123710025113761)) (lf 3195179) (lf 9371864809538799108124))) (node (node (node (lf 2214731785) (lf 1008926175378800730) (lf 2214731785) (lf 2214731785)) (node (lf 118761216065672) (lf 8781505937789120135176) (lf 118761216065672) (lf 118761216065672)) (lf 15906676941) (lf 3219847)) (node (node (lf 2080595991) (lf 1117024663345430614) (lf 2080595991) (lf 2080595991)) (node (lf 102762974726248130400632852) (lf 855766396733571094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007253) (lf 16107602032)) (node (node (lf 103915728511141) (lf 16844931084) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510321755) (lf 792724798848761894) (lf 6510321755) (lf 6510321755)) (lf 3195139) (lf 16644472984)) (node (node (lf 499757) (lf 138000521297968) (lf 499757) (lf 499757)) (node (lf 15772475619) (lf 108858631077958) (lf 15772475619) (lf 15772475619)) (lf 3547567) (lf 1117021360918183964))) (node (node (node (lf 116560313417877) (lf 8855419042361449857082) (lf 116560313417877) (lf 116560313417877)) (node (lf 44535388872717) (lf 96760244682764) (lf 44535388872717) (lf 44535388872717)) (lf 140203907735787) (lf 2031623)) (node (node (lf 3422904355) (lf 1117018066946654304) (lf 3422904355) (lf 3422904355)) (node (lf 103367511432038939215151126) (lf 87965896540186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315284696) (lf 125358016593996)) (node (node (lf 7449600047) (lf 138001460477978) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 8781650069469870669862) (lf 15101304989) (lf 15101304989)) (lf 3162383) (lf 136354743910500)) (node (node (lf 1564858) (lf 138001997692998) (lf 1564858) (lf 1564858)) (lf 61029942616135) (lf 3424597) (lf 1080980470076670036))))) (node (node (node (node (node (lf 548869) (lf 1080981569588297814) (lf 548869) (lf 548869)) (node (lf 516145) (lf 138003608223818) (lf 516145) (lf 516145)) (lf 131407143526599) (lf 3490135)) (node (node (lf 14362542231) (lf 1117018064396517434) (lf 14362542231) (lf 14362542231)) (node (lf 120960239378628) (lf 87965896540172) (lf 120960239378628) (lf 120960239378628)) (lf 139654084813034) (lf 12483493946)) (node (node (lf 1315106069256880132) (lf 1117019166726733924) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 118211661586583) (lf 91264431472666) (lf 118211661586583) (lf 118211661586583)) (lf 1007723) (lf 128657088397396)) (node (node (lf 11879678120) (lf 138004682096666) (lf 11879678120) (lf 11879678120)) (node (lf 53332690034775) (lf 972881979022753834) (lf 53332690034775) (lf 53332690034775)) (lf 3326223) (lf 774711505353801756))) (node (node (node (lf 581639) (lf 1116994973712465964) (lf 581639) (lf 581639)) (node (lf 55531042086981) (lf 675614715862499336) (lf 55531042086981) (lf 55531042086981)) (lf 61030076604459) (lf 3424613)) (node (node (lf 972865490711134344) (lf 1117010369022967884) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 53331750412365) (lf 108856617779212) (lf 53331750412365) (lf 53331750412365)) (lf 1153054011731837136) (lf 11544100908)) (node (node (lf 97318121808009) (lf 137997836189704) (lf 97318121808009) (lf 97318121808009)) (node (lf 136904298930391) (lf 738678304785334304) (lf 136904298930391) (lf 136904298930391)) (lf 2007277) (lf 16644833376)) (node (node (lf 516135) (lf 134701315080230) (lf 516135) (lf 516135)) (node (lf 139652943790294) (lf 855780693203468336) (lf 139652943790294) (lf 139652943790294)) (lf 3277089) (lf 8043618171436002656284))) (node (node (node (lf 253969) (lf 1144050656337707052) (lf 253969) (lf 253969)) (node (lf 14564253893) (lf 8191102041038283653128) (lf 14564253893) (lf 14564253893)) (lf 7584194605) (lf 3457393)) (node (node (lf 18143888187405) (lf 1117015867118059604) (lf 18143888187405) (lf 18143888187405)) (node (lf 5704933395) (lf 855765298027413524) (lf 5704933395) (lf 5704933395)) (lf 2023603) (lf 128654404042796)) (node (node (lf 1417261) (lf 137998775795724) (lf 1417261) (lf 1417261)) (node (lf 51133398212635) (lf 7010555471708161441828) (lf 51133398212635) (lf 51133398212635)) (lf 9445881521099734106334) (lf 1026906487148806172)) (node (node (lf 94905178124558541550665770) (lf 138003205521450) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8302034753247350751392) (lf 936853181467017278) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522861) (lf 1117009266290098204))) (node (node (node (lf 1812111379) (lf 8486421110491804434490) (lf 1812111379) (lf 1812111379)) (node (lf 12175256455500821782594) (lf 936823494653067272) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 62129856929895) (lf 3473789)) (node (node (lf 1318945) (lf 1117018066544001114) (lf 1318945) (lf 1318945)) (node (lf 9002984002601856041108) (lf 855766397539041302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798679) (lf 119859250413626)) (node (node (lf 129754989985965) (lf 1130494776001740822) (lf 129754989985965) (lf 129754989985965)) (node (lf 6510321741) (lf 855775195645329446) (lf 6510321741) (lf 6510321741)) (lf 3178761) (lf 1008923974476496982)) (node (node (lf 12685107357) (lf 104461859635262) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 999913472794427466) (lf 57731139018789) (lf 57731139018789)) (lf 3260743) (lf 116560313516116)))) (node (node (node (node (lf 9518817198302440767492) (lf 1035951070872649824) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 499745) (lf 1130534362313244752) (lf 499745) (lf 499745)) (lf 1071983720075411622) (lf 3440987)) (node (node (lf 84122774184073) (lf 9371981919621785370682) (lf 84122774184073) (lf 84122774184073)) (node (lf 1062970472298815684) (lf 104457765732364) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129856913489) (lf 15704719466)) (node (node (lf 125906229502117) (lf 1144050660095803492) (lf 125906229502117) (lf 125906229502117)) (node (lf 9076798002144061571270) (lf 855780690384781338) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056427) (lf 123159932829786)) (node (node (lf 1466419) (lf 1130507970812559392) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 107757106135082) (lf 69825364451415) (lf 69825364451415)) (lf 3293461) (lf 1008898685977493532))) (node (node (node (lf 1188959098322862084) (lf 8855355984270085161004) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125358554316997) (lf 74771756957704) (lf 125358554316997) (lf 125358554316997)) (lf 109412288167125515646877738) (lf 3424615)) (node (node (lf 32437673615379) (lf 8634103159368411021388) (lf 32437673615379) (lf 32437673615379)) (node (lf 101553901350691461298487312) (lf 999913472794427404) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1153054011731607728) (lf 15704850538)) (node (node (lf 96768366002312) (lf 137997836435464) (lf 96768366002312) (lf 96768366002312)) (node (lf 15101272277) (lf 7969786161343779700768) (lf 15101272277) (lf 15101272277)) (lf 1810621) (lf 139653278580836)) (node (node (lf 974887) (lf 137999850209318) (lf 974887) (lf 974887)) (node (lf 53332689952801) (lf 972874282441457712) (lf 53332689952801) (lf 53332689952801)) (lf 3309861) (lf 9371783744745506291740))) (node (node (node (lf 647199) (lf 1080976072835465292) (lf 647199) (lf 647199)) (node (lf 14564253833) (lf 74771757088776) (lf 14564253833) (lf 14564253833)) (lf 16175177963) (lf 3424627)) (node (node (lf 103364831715476) (lf 1117024663211212884) (lf 103364831715476) (lf 103364831715476)) (node (lf 14698586323) (lf 7010483406417541988374) (lf 14698586323) (lf 14698586323)) (lf 1859763) (lf 12483723322)) (node (node (lf 59926672416811) (lf 138000520839180) (lf 59926672416811) (lf 59926672416811)) (node (lf 104576584825608357357961290) (lf 855774096133701668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249067249) (lf 136349912072220)) (node (node (lf 137451705696443) (lf 1130507971886301232) (lf 137451705696443) (lf 137451705696443)) (node (lf 9445746396616225063072) (lf 8191327250706466537534) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3391803) (lf 8412724189696705167388))) (node (node (node (lf 1243008891726479364) (lf 9371900854828492554298) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1679437) (lf 1071931485487448072) (lf 1679437) (lf 1679437)) (lf 61030076833871) (lf 3383707)) (node (node (lf 10805805208) (lf 9371981937213971415130) (lf 10805805208) (lf 10805805208)) (node (lf 52232775721031) (lf 8781505945485701529622) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791) (lf 126456320278586)) (node (node (lf 4228259887) (lf 1130517865746268182) (lf 4228259887) (lf 4228259887)) (node (lf 6241755165) (lf 8191246172719034187814) (lf 6241755165) (lf 6241755165)) (lf 3293449) (lf 136354072821850)) (node (node (lf 1564735) (lf 1130525565012131902) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304034852) (lf 130849266532426) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457357) (lf 126455918166118)))) (node (node (node (node (lf 4630585349) (lf 136355549347952) (lf 4630585349) (lf 4630585349)) (node (lf 5570601027) (lf 855758700151930888) (lf 5570601027) (lf 5570601027)) (lf 62129454243941) (lf 3277151)) (node (node (lf 119307280507017) (lf 1117024661466382394) (lf 119307280507017) (lf 119307280507017)) (node (lf 7449747535) (lf 96761989693452) (lf 7449747535) (lf 7449747535)) (lf 13577312605488510992464) (lf 94568469331996)) (node (node (lf 10847144907794593103878) (lf 1117024664687607914) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1777753) (lf 972881979022753818) (lf 1777753) (lf 1777753)) (lf 14020074998952721350716) (lf 128657491050586)) (node (node (lf 1098981675319574692) (lf 1130525562998865952) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025195735) (lf 118753161986090) (lf 123710025195735) (lf 123710025195735)) (lf 3162395) (lf 1144006674798854172))) (node (node (node (lf 11275534473) (lf 1117015864433705004) (lf 11275534473) (lf 11275534473)) (node (lf 56630687948871) (lf 738665110645800968) (lf 56630687948871) (lf 56630687948871)) (lf 137454927306978) (lf 3441003)) (node (node (lf 10404369013426501156891) (lf 1117021364139409484) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16174948557) (lf 81368826724372) (lf 16174948557) (lf 16174948557)) (lf 811091) (lf 12081004588)) (node (node (lf 58827831877675) (lf 1130512367248523272) (lf 58827831877675) (lf 58827831877675)) (node (lf 136903762026649) (lf 855771897110446112) (lf 136903762026649) (lf 136903762026649)) (lf 69826975227967) (lf 139653412798566)) (node (node (lf 4228177943) (lf 138001460477994) (lf 4228177943) (lf 4228177943)) (node (lf 12986944728738600452128) (lf 8781650074967428808752) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309863) (lf 8486421093999130017820))) (node (node (node (lf 2214731789) (lf 1026938374865059926) (lf 2214731789) (lf 2214731789)) (node (lf 118761216065732) (lf 855758700957646856) (lf 118761216065732) (lf 118761216065732)) (lf 16175177957) (lf 3252619)) (node (node (lf 990895282853224596) (lf 1117018066275565654) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 51133264076821) (lf 7969741119849947774998) (lf 51133264076821) (lf 51133264076821)) (lf 958549) (lf 15033860192)) (node (node (lf 26941055082509) (lf 138001997414412) (lf 26941055082509) (lf 26941055082509)) (node (lf 137453719216338) (lf 91264431505446) (lf 137453719216338) (lf 137453719216338)) (lf 17248952545) (lf 918828892184739884)) (node (node (lf 499771) (lf 138000521052208) (lf 499771) (lf 499771)) (node (lf 6913024067) (lf 1071961172301643838) (lf 6913024067) (lf 6913024067)) (lf 3350935) (lf 1117018062383251484))) (node (node (node (lf 117110136316053) (lf 8265123232001670463546) (lf 117110136316053) (lf 117110136316053)) (node (lf 44535388921869) (lf 82468338319372) (lf 44535388921869) (lf 44535388921869)) (lf 110621361578709332567638062) (lf 3506559)) (node (node (lf 2617548835) (lf 1117024663613866074) (lf 2617548835) (lf 2617548835)) (node (lf 65427317907527) (lf 999881587628425238) (lf 65427317907527) (lf 65427317907527)) (lf 16577781975) (lf 139650460008506)) (node (node (lf 7449468971) (lf 16844668954) (lf 7449468971) (lf 7449468971)) (node (lf 14832853149) (lf 91266445033510) (lf 14832853149) (lf 14832853149)) (lf 3244301) (lf 1080987066072694880)) (node (node (lf 8523341883) (lf 138001997447238) (lf 8523341883) (lf 8523341883)) (lf 1099008066820014244) (lf 3342673) (lf 1144016571208810554)))) (node (node (node (node (lf 2483200005) (lf 7527109346167288709164) (lf 2483200005) (lf 2483200005)) (node (lf 6644392003) (lf 666607516607741960) (lf 6644392003) (lf 6644392003)) (lf 61030211084363) (lf 3473761)) (node (node (lf 119307817394313) (lf 8486457149184428113996) (lf 119307817394313) (lf 119307817394313)) (node (lf 6375989319) (lf 999903577189629964) (lf 6375989319) (lf 6375989319)) (lf 141303419363505) (lf 128653330300956)) (node (node (lf 1884327) (lf 16845283370) (lf 1884327) (lf 1884327)) (node (lf 14564384981) (lf 114354578604058) (lf 14564384981) (lf 14564384981)) (lf 2056381) (lf 125359358771296)) (node (node (lf 1098981675319459988) (lf 1130500274633703462) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123160269373654) (lf 7305766433879904206896) (lf 123160269373654) (lf 123160269373654)) (lf 3326235) (lf 837768497206870044))) (node (node (node (lf 9887652997286160605188) (lf 1117019162968637484) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 98531217821735768159698950) (lf 7305658325498614562824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315742797) (lf 3244399)) (node (node (lf 18143888236557) (lf 1117012568583127124) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728595) (lf 747678906970325012) (lf 1728595) (lf 1728595)) (lf 2007251) (lf 119858310889516)) (node (node (lf 10994736874783114616866) (lf 137997836697608) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 16711884953) (lf 999887084515311648) (lf 16711884953) (lf 16711884953)) (lf 14093884496544902398014) (lf 16644964464)) (node (node (lf 33539064422427) (lf 16442277930) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890896033) (lf 7969885257028256448574) (lf 123709890896033) (lf 123709890896033)) (lf 3244331) (lf 8265096193911231774748))) (node (node (node (lf 3288473609) (lf 136354475704416) (lf 3288473609) (lf 3288473609)) (node (lf 118761216049288) (lf 7305793433487435923464) (lf 118761216049288) (lf 118761216049288)) (lf 15906676909) (lf 3375485)) (node (node (lf 4228112411) (lf 1144050659156279382) (lf 4228112411) (lf 4228112411)) (node (lf 102762974726246480931749908) (lf 82468338483222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007221) (lf 2031796)) (node (node (lf 130304007577765) (lf 138002668584972) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241869909) (lf 7305766428382346068006) (lf 6241869909) (lf 6241869909)) (lf 3252619) (lf 136351925338170)) (node (node (lf 499741) (lf 1130534360165761072) (lf 499741) (lf 499741)) (node (lf 128658297356515) (lf 1071965570347909190) (lf 128658297356515) (lf 128658297356515)) (lf 3457347) (lf 1117024659453116444))) (node (node (node (lf 1237015) (lf 1117012566838296634) (lf 1237015) (lf 1237015)) (node (lf 100344827939109294114947140) (lf 104457765601292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203907735783) (lf 10470227996)) (node (node (lf 6644129827) (lf 1117019166458298464) (lf 6644129827) (lf 6644129827)) (node (lf 122610110881991) (lf 90162772344858) (lf 122610110881991) (lf 122610110881991)) (lf 136905708437720) (lf 126457528238156)) (node (node (lf 1450033) (lf 138001997414426) (lf 1450033) (lf 1450033)) (node (lf 14832804045) (lf 855780690384781354) (lf 14832804045) (lf 14832804045)) (lf 3211535) (lf 136354878128230)) (node (node (lf 17047216314) (lf 1130534361642156102) (lf 17047216314) (lf 17047216314)) (lf 61029942616103) (lf 3473749) (lf 136353670299732))))) (node (node (node (node (node (lf 286739) (lf 1144031964371599446) (lf 286739) (lf 286739)) (node (lf 516129) (lf 138004682096714) (lf 516129) (lf 516129)) (lf 131407143297191) (lf 3178841)) (node (node (lf 14362542231) (lf 8634112156672061128762) (lf 14362542231) (lf 14362542231)) (node (lf 129756332400836) (lf 855774093314916364) (lf 129756332400836) (lf 129756332400836)) (lf 139654084813030) (lf 14630977626)) (node (node (lf 99517413531813) (lf 8855491123045232099428) (lf 99517413531813) (lf 99517413531813)) (node (lf 135804653068487) (lf 104457765732378) (lf 135804653068487) (lf 135804653068487)) (lf 1007707) (lf 16644735060)) (node (node (lf 16107577516) (lf 137999447048224) (lf 16107577516) (lf 16107577516)) (node (lf 53332690034767) (lf 999903577189629994) (lf 53332690034767) (lf 53332690034767)) (lf 3178773) (lf 98967322066972))) (node (node (node (lf 1122313) (lf 9371783753541599313964) (lf 1122313) (lf 1122313)) (node (lf 14295867589) (lf 747672307484540936) (lf 14295867589) (lf 14295867589)) (lf 58830516477995) (lf 3457381)) (node (node (lf 972865490711117960) (lf 1117012568046256204) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 62128917192781) (lf 114354578604044) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011731837104) (lf 12483625018)) (node (node (lf 792726454291169416) (lf 137997836304392) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16711885015) (lf 747685504040091680) (lf 16711885015) (lf 16711885015)) (lf 2007261) (lf 128658162139236)) (node (node (lf 516119) (lf 91267720101926) (lf 516119) (lf 516119)) (node (lf 1843297) (lf 882802288954474544) (lf 1843297) (lf 1843297)) (lf 3178789) (lf 8412553052910864777244))) (node (node (node (lf 385041) (lf 136351925567546) (lf 385041) (lf 385041)) (node (lf 13356277897) (lf 8781397851398063046664) (lf 13356277897) (lf 13356277897)) (lf 7315693645) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 1117018066141347924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6107619411) (lf 855765300040679444) (lf 6107619411) (lf 6107619411)) (lf 2056419) (lf 131952938975276)) (node (node (lf 26941055131685) (lf 16844537868) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909905995) (lf 7305766427282834440228) (lf 52232909905995) (lf 52232909905995)) (lf 9445881521099734106302) (lf 1035913686403563548)) (node (node (lf 94905178124558541550665754) (lf 138003608223786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397716005191840) (lf 104460584566846) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178801) (lf 9371900838335818137628))) (node (node (node (lf 1812127763) (lf 1117004870256787514) (lf 1812127763) (lf 1812127763)) (node (lf 12175328513094859710530) (lf 972852292208902152) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 69826572574827) (lf 3506557)) (node (node (lf 6509830173) (lf 8634112174264247173210) (lf 6509830173) (lf 6509830173)) (node (lf 9003002018649834291348) (lf 7969849206241004863510) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 974951) (lf 1008908577555300359)) (node (node (lf 129754989961380) (lf 137998775959574) (lf 129754989961380) (lf 129754989961380)) (node (lf 6510321693) (lf 8781505954281794551846) (lf 6510321693) (lf 6510321693)) (lf 3211529) (lf 136353804386390)) (node (node (lf 12685058221) (lf 138001460576318) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280644) (lf 1071971067906097226) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511) (lf 117659825143894)))) (node (node (node (node (lf 872488965) (lf 1080987067146436704) (lf 872488965) (lf 872488965)) (node (lf 401441) (lf 1130534363252768862) (lf 401441) (lf 401441)) (lf 1108012517094375590) (lf 3473755)) (node (node (lf 119307280507029) (lf 8855491099955487916090) (lf 119307280507029) (lf 119307280507029)) (node (lf 5436465227) (lf 4966400012) (lf 5436465227) (lf 5436465227)) (lf 62129856913457) (lf 2031768)) (node (node (lf 98967590600869) (lf 1117021365884239974) (lf 98967590600869) (lf 98967590600869)) (node (lf 9076798002144061571222) (lf 96761989693466) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056411) (lf 125358956118106)) (node (node (lf 483379) (lf 1130512368859136032) (lf 483379) (lf 483379)) (node (lf 105784551419033653416149022) (lf 108856617779242) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162391) (lf 1053934682251280412))) (node (node (node (lf 145136138895364) (lf 1117004869317263404) (lf 145136138895364) (lf 145136138895364)) (node (lf 1630279) (lf 6125039683181291503624) (lf 1630279) (lf 1630279)) (lf 1126030764565946594) (lf 3309929)) (node (node (lf 50031738740763) (lf 8855464088253328293964) (lf 50031738740763) (lf 50031738740763)) (node (lf 12396716473473078771728) (lf 675621312932266004) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1153054011597390000) (lf 16107503728)) (node (node (lf 96768365985928) (lf 1130507969201946632) (lf 96768365985928) (lf 96768365985928)) (node (lf 123709622493337) (lf 855771895097180192) (lf 123709622493337) (lf 123709622493337)) (lf 9445858999802391134396) (lf 128658296356966)) (node (node (lf 974871) (lf 1130534359494672422) (lf 974871) (lf 974871)) (node (lf 53332287299617) (lf 999895880608333872) (lf 53332287299617) (lf 53332287299617)) (lf 3162407) (lf 7822338307344378200092))) (node (node (node (lf 647215) (lf 981901279079645268) (lf 647215) (lf 647215)) (node (lf 14027366537) (lf 7010555456314998652936) (lf 14027366537) (lf 14027366537)) (lf 15906726117) (lf 3473779)) (node (node (lf 120957017759892) (lf 1144050659022061652) (lf 120957017759892) (lf 120957017759892)) (node (lf 14698602707) (lf 720658408717680662) (lf 14698602707) (lf 14698602707)) (lf 1728691) (lf 13691682892)) (node (node (lf 24741897609229) (lf 104461456883724) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961242) (lf 8781505953182282924068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249067233) (lf 1144000077460652060)) (node (node (lf 137451571470514) (lf 1130512369932877872) (lf 137451571470514) (lf 137451571470514)) (node (lf 6913040483) (lf 8781623061066245931070) (lf 6913040483) (lf 6913040483)) (lf 3473723) (lf 8486511165991677591580))) (node (node (node (lf 10182981046450943836164) (lf 8043744288718243676218) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 44535388921925) (lf 81366679191564) (lf 44535388921925) (lf 44535388921925)) (lf 61030076833839) (lf 3408255)) (node (node (lf 15033704604) (lf 8855491117547673960538) (lf 15033704604) (lf 15033704604)) (node (lf 52232775720983) (lf 882787995303313430) (lf 52232775720983) (lf 52232775720983)) (lf 16712130775) (lf 128655343566906)) (node (node (lf 7449485359) (lf 1130534358420930582) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 936839987327483942) (lf 15101305051) (lf 15101305051)) (lf 3326217) (lf 1144034162321113178)) (node (node (lf 516155) (lf 138001460822078) (lf 516155) (lf 516155)) (node (lf 1099008066820260036) (lf 1071978764487688286) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490125) (lf 131953476305008)))) (node (node (node (node (lf 1409392645) (lf 1144046258022760560) (lf 1409392645) (lf 1409392645)) (node (lf 5033746499) (lf 891787497707765768) (lf 5033746499) (lf 5033746499)) (lf 197919610052710) (lf 3318163)) (node (node (lf 88520954912905) (lf 1144050657277231162) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302214727) (lf 882809985133166604) (lf 5302214727) (lf 5302214727)) (lf 13577312605488510992432) (lf 102265050841116)) (node (node (lf 1376423) (lf 1144050660498456682) (lf 1376423) (lf 1376423)) (node (lf 53332287348821) (lf 999903577189629978) (lf 53332287348821) (lf 53332287348821)) (lf 2105595) (lf 131956025983066)) (node (node (lf 1098981675319574676) (lf 1130534359092019232) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 140202833862875) (lf 122052099522602) (lf 140202833862875) (lf 140202833862875)) (lf 3195163) (lf 810742501396021276))) (node (node (node (lf 42334217707533) (lf 8634103141776224976940) (lf 42334217707533) (lf 42334217707533)) (node (lf 12027664488512300269574) (lf 747672307753074696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1941613) (lf 3457387)) (node (node (lf 10404369013426501148690) (lf 1117024662674341964) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 132506252353741) (lf 720657307058569236) (lf 132506252353741) (lf 132506252353741)) (lf 679987) (lf 102266124582956)) (node (node (lf 58827831894059) (lf 74774643032072) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711950553) (lf 8781505950983259668512) (lf 16711950553) (lf 16711950553)) (lf 69826438225983) (lf 131957099724906)) (node (node (lf 1531963) (lf 138001863180330) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 882809985535868990) (lf 123710025179345) (lf 123710025179345)) (lf 3326247) (lf 8855355975473992138780))) (node (node (node (lf 3288473613) (lf 1035945574119817302) (lf 3288473613) (lf 3288473613)) (node (lf 114362498449544) (lf 7969849198544423469064) (lf 114362498449544) (lf 114362498449544)) (lf 16175177933) (lf 3449251)) (node (node (lf 2214846491) (lf 1117019165787209814) (lf 2214846491) (lf 2214846491)) (node (lf 48933972254741) (lf 8191102048734865047574) (lf 48933972254741) (lf 48933972254741)) (lf 2040053) (lf 15436513382)) (node (node (lf 90673421238059478307651620) (lf 7852343308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 137453853434066) (lf 1071947978161602598) (lf 137453853434066) (lf 137453853434066)) (lf 3162371) (lf 136350985814060)) (node (node (lf 4094124077) (lf 1130517867491098672) (lf 4094124077) (lf 4094124077)) (node (lf 15504023779) (lf 999906875724611652) (lf 15504023779) (lf 15504023779)) (lf 3408193) (lf 8855473069064303984668))) (node (node (node (lf 117110136348821) (lf 8486484160886587736122) (lf 117110136348821) (lf 117110136348821)) (node (lf 42336231399437) (lf 90162369609740) (lf 42336231399437) (lf 42336231399437)) (lf 110621361574202983892762670) (lf 3539327)) (node (node (lf 2885984291) (lf 9372026973210245202010) (lf 2885984291) (lf 2885984291)) (node (lf 52232641372183) (lf 87963749056538) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315284696) (lf 119860458373196)) (node (node (lf 4228243495) (lf 138000520839194) (lf 4228243495) (lf 4228243495)) (node (lf 15101305045) (lf 1071947978161864742) (lf 15101305045) (lf 15101305045)) (lf 3260685) (lf 136354475475040)) (node (node (lf 69823216705583) (lf 1130517868967493702) (lf 69823216705583) (lf 69823216705583)) (lf 1892455) (lf 3375445) (lf 981901278274338900)))) (node (node (node (node (lf 73735) (lf 7822257251347178405932) (lf 73735) (lf 73735)) (node (lf 97322144410151951708749891) (lf 6124994647185017716744) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 61030211084331) (lf 3490145)) (node (node (lf 720660063086346376) (lf 8855392030659290234956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7449731143) (lf 104460584468492) (lf 7449731143) (lf 7449731143)) (lf 132507191877809) (lf 131951865233436)) (node (node (lf 97318121824421) (lf 138001460928574) (lf 97318121824421) (lf 97318121824421)) (node (lf 136903762043093) (lf 122052099522586) (lf 136903762043093) (lf 136903762043093)) (lf 2105581) (lf 126458870415456)) (node (node (lf 516147) (lf 1130507971215212582) (lf 516147) (lf 516147)) (node (lf 1144037465621479638) (lf 855780691190202416) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490077) (lf 954862087518715932))) (node (node (node (lf 9887797112474236461060) (lf 8855491092258906521644) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15503909063) (lf 747672309900558344) (lf 15503909063) (lf 15503909063)) (lf 7315742765) (lf 3285391)) (node (node (lf 15944730714125) (lf 8412724220483030745172) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839167571) (lf 81368826855444) (lf 5839167571) (lf 5839167571)) (lf 2056439) (lf 123156845821996)) (node (node (lf 10994736881380318609451) (lf 1130517864806744072) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 9150593986187843240088) (lf 747687703063347236) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 141304358887647) (lf 139654083887216)) (node (node (lf 34638576115739) (lf 8254996522) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622460577) (lf 8191246185913173721150) (lf 123709622460577) (lf 123709622460577)) (lf 3260715) (lf 8412670146501176623132))) (node (node (node (lf 5435957257) (lf 1080989266974998628) (lf 5435957257) (lf 5435957257)) (node (lf 58829979623499) (lf 891787497976676360) (lf 58829979623499) (lf 58829979623499)) (lf 15906480301) (lf 3391869)) (node (node (lf 6375596059) (lf 8634085152666482901082) (lf 6375596059) (lf 6375596059)) (node (lf 102762974726248130400518164) (lf 7010555464011580047382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800679) (lf 17047126142)) (node (node (lf 103365905588388) (lf 138003608223756) (lf 103365905588388) (lf 103365905588388)) (node (lf 6241869901) (lf 855775193632063526) (lf 6241869901) (lf 6241869901)) (lf 3293443) (lf 1144016570135068730)) (node (node (lf 4094009373) (lf 1130511271360757822) (lf 4094009373) (lf 4094009373)) (node (lf 59930430972003) (lf 999907975907491910) (lf 59930430972003) (lf 59930430972003)) (lf 3162439) (lf 1144050655263965212))) (node (node (node (lf 10256777031044682629126) (lf 9371927876426256826426) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 100344827939109294114947084) (lf 4966268940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773485287) (lf 1376408)) (node (node (lf 1351717) (lf 1117021365481586784) (lf 1351717) (lf 1351717)) (node (lf 122610110881943) (lf 792723697592205338) (lf 122610110881943) (lf 122610110881943)) (lf 140754200461528) (lf 131955086458956)) (node (node (lf 7583703085) (lf 16844931098) (lf 7583703085) (lf 7583703085)) (node (lf 14832803997) (lf 96761989693482) (lf 14832803997) (lf 14832803997)) (lf 3244303) (lf 136355146563690)) (node (node (lf 17047216314) (lf 114357061681226) (lf 17047216314) (lf 17047216314)) (lf 57731273252903) (lf 3490133) (lf 1144030864859971668))))))
set_option maxRecDepth 524288 in
private def p20537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc13086550b7a050a68fc05d052e156268ecd051416142c28889c71a3a343e06e8d0e9a3b34145028d191a37316c4f64c75851e007c63a4d198a16143424483f7051e017c00f817300a215f42bf865b0caa165c2dd85e30b66098c68b89f919a231dc4d54d17803e08e2685c05d00a62532682c50b1a0a342a68ac3ad0dd1344e286850b090a127c4ea851d0a3214446894d05869233dc28e850b0a3214342888d05090a127c4e089d51a27256c0b2814b0d6d344610489909a0b34140b9834901be007c285850d1402017c14980510af615fc32c86550be2178c2d984850912122c1fb8d0713ea334463b89a89a0f0a4c02f801f055e0e1411d4cf799ee142c2888d071a1f07fc4f64d0b8692342a67bccf7069234362858d0b8a2234260ff89e69a0f07044e34cf7838233da682c3491381273e285850d090a33444e7849f13ed340e4d8849f1385338e0e080b6924725a44b5826319e5161600f8005005514d62c0863f0c2a26d44dc8987138e272429b8391075a0eac67142678b0a014207dc36103821404285850d0a2210941a4834b04c6224c09f814304ce248c29a81df01f534065078349140d33fe4dc8cd119f9333e667817302ea278466889f2999f26d44dc8cd1199d33f64e0829b139133d66678cf499f7142c286848519a2127c4fc829313ed33e64f6834913cd33de4e08349138d33d64da817513e5327e00f807e81f703f407d844b17fd26166518c9f130933ce212826a999f05cc6674cd18a161434668426382e60704004800b016e098c0a14cf1840e26222acc01f0ab131b663689fd052e281a677c57b00a100c600f803099db33540b689b499d725d407c8c5699d30a644bf4ce78532279a0bccce702f205ec4cf4ce7935e05dc4f94ce58412261a671c9c50492270a670c42510f1315e62b811499bf0a6c4c84cdd884a26d2325c6610c9612e266dc50f0a1614440f781f310fd336617483a7073d335e00f802a99ab05cc0b489cc99a7081c4ca4cd1880e1222667c17b1391333628b8519094e101c4e7898f04122782665c1a7136933261d682ae98a30a846284c61801a0144630855a998f185c2e04cc399862612662c5e3046d330e0e089c898ff31fc0284cc18afa0142631c1c100a2318c05843c180a20aa41e0857a8b13004400f805b017600ac2c4806c997f26c40e089cc997b070409d4cbb86b60b1c1c2834e997319bc2e6c6610b9932de31f85be996b04f4659c03d0b82185c2bc4cb18bc632be10b8236995b127c242460b8cc2182a2c1c58300a132ae30286210ce917e633085f89953263410789cc981f07bc6074ca398b6328c4bd8c0f83e6303a652cca512f514f6270838b0a79329e4f3829b13e5328e0f78ca2802b00540164ca5840a25da651cc5b12f532860c781f5038d16262c4865b0acd327e4ba842512fd327604880349817302c4934c9b8a1e142c28b85190a1a301c6494c998a2207fa64bc4c7097e142c286840f091132560b4816b1335324e25784848b7319642dc45698caa15a2014c0230051324603180508b9719b42e54029802200a2647c9a9080227d2646c65b0ae5315662a818093f710041fe89fa935b26841fd89ac97ff12e428a8bff0c91322e29e866b8a2a2ffc335462397f6188a644c9f718e6282a643c95518e6257a642c02301f231dc09e85b11907196c2dd4c81804631da63fc57b0cb215c263ec5110a1a142c4468467110d31b614d829f13e915762bf80508ab301442bd857f0ab215742b285e318da00b263dc051047215fc2f3c6550bc516d62da86170bcd31e610b8a0098ef03e408a4c75842e08e2639c50f0a160c241d24c7185362752629c021001e014c6294c6f8caa16422e4c5910caa15fa2b0c5610b9131b6002823898d719642c74c5380520144629856498d318fc2cd4c67817203b22d7c6590b5d319632c85de98c7165c630c65b0af9317e2ae85690061317632d858898b7144428581fe98b319bc319c6610c65315e2da80510ac2160a62ac0510b8e314e32c857a98a30a645034645892e158e2b18644989f153423e8546989b136c113837d05c1312e26d831f09f5312605580c689fb135c19384fc988314541da8c410cbd311e26b855109ed311626b84fc9887138c29e4c418cc2186261fc4db05960c841bf807305c530f6281853c9877136c0c88075032d193632684b88bf7195c2fd4c3989ae13b427c45d18c2218842e846098cda182261bc4d709ed190e17c85f70c0319b430044958a0614e424a866b0cda190a61ac4d907de14a41704c338a9613e2618c125006930be17e839c985b22c445b8415116513fe2a984fe839f14440f181ce985714440e74c2986120e72613c63f0b2530960f0819103290fb626983ed1847145431286570cc5308627b84ed09de090260fc09101d930761bc828898371304265830e983313b427e4c17851e0ab260ac33709fd304e26b84fe9823135c27584fa981f142c2868511112530362ef83c18cb217c21dec3c1077a14ba605c93d06922502604c4dd02160fd2603c3bb074130161c0852e98070d7c283825f087a30061a685150c122ffe336865c8b87055c28a85c30c8e19925fec35b069d2fee336866a97f314240c781ef03aa07125fbcbd3177e10045b14bf586b6141c1c282c706992fce221836504f92fc60bf844502ad) (ReplayFast.packedGroup 6 0x1400f8261191e070464ac0b7000200b2647c5810c7e18542be865b0bd2037400289c9138e14dc1c883a913822714132824504de26da644c50f0a1614444fc89fd0a6e21fc0e089b890df0374002801f0a1e142c2868511192e1214244848b07ee32244d5899b02e60704028887f0af608fc32c886f0be20e2c1574c8981ba05dc4b5c01f00a215ec32c8565005a000c62b459399e626d217ec537072509862bd86590aca16120bdc005003e143c26384bf0a1614341178291192e05e4209817b13da267c4f980df0802014447688e70af615fc23386590caa17c42f182af071605ba0bdc22f192e05e4148801f01ba01442bf86550bc605bc2bf86550bc615f432d85e9097e08bc2638413052200140bd8d1704c2323c2008cf3133509862bf86550bc60a4400284bf045e131c209817b1a2e08ce4d783ff142105ee287850b042e08cc5028a070a6e23b20b7c22f046e08ec10b8c8f140d03ee06e80050012085c05b81c11381001607d896b0a1614440ff816f04c200140bd89e1139a33446768ca7191105be2858511040605f4002826102de273c0bd8ca71a65098662d826108c605ec6538ccc84c305ec4f98c5b01f605ec287850b074a0e840b782fd000a0e9c174899f13c227346628c73192a035c4f38969136a3224130806701f2327c2c785930cb218fc2d085bf01d202ac0a142fd8a36142c28b850d192e303417e8485093e0f320b7cc5b02f600140b78d1313e60a54699cccf1911344e285851119a2080c4f0416f82f605bc4f9829518b63332686c5f1055d33360bc8c89800a03ec287850b074a0ba40bd801f18fb2784639896900ce036c2e4c0510b9201fa0b7c0fb0057143c28583a50a1a325c11f8488800b03ec287850b074a0ba40bd801f191231f466689f318b60a7c4e68cc502de035c028857b0afe196432a85650bc600ac0028236999b03ec285817b0a1a122466683f7193633f462d89cd19aa347c4f34cc58a1e142c6624d09845e325a662c9e9180e2632644c22f0a1e03ec28583a1074a05ec00f851118fa303464489f318da33340ba8cfd00a233146844cfd8a16144406b82031319331610b82e9003e15fc32a8cc4999b142c28882031369322628d850b0a2e1434242849f06460f3263ec17b1a1a05ec00f80fb0a1e142c1d282e907420e9c60b89f3052214342888217046e177c2f186590caa17c42bf82a904ea097c63e8051015e1bba63ec1751295305e148850b0a1a1214244848b18030fdc6004c0d8a1e142c6038c5b13d1300611d8c0d055d17ce2888c7d111115ce007821704ea00fc2ba85730caa196c2f185f319f905ee07d817b12d7016c029805f0a1e142c4ae8c071291256e287850b1312301c4eb42198a1e142c4ae8c07130d05ee0bd81c101ba03ec00f850f0a1608641d282e9124230044fa8c7312d6019c03f85910caa16640588c1719a2281c14a8a01180e264405e895a982f25ac0da89a8980305ec10c81c10a1a144413086ee924307041178297052231b46898a00843305ec0b980dd01f6007c287850b00a215fc32a85910432248469a89f518e634cc4b54921843205ec0b980dd003e01442bf86550b2215ec32c85f103da03ec20f896d134224840da89f518e625aa4b6c50f0a160e841d3850d090a12244b68c9b1999107e287850b074a0ba400f841f12df019c03f496d82fa142c28689cf090a122c15749218a1e03ec28583a1074e05ec0b980dd003e01442bf86550b2215f432d85bb0af619642f881c1070614344d080f90286097c0da841f04c612042458c17057232244b64263803e098a20fc9fd18e625ba131c3f718ad08660bd817301ba007c028857f0caa178c2be865b038203ec1c1850f0a02142c1318d3512420e9417482370b76165c004800b043202c40a1813b06c2077c20f8c009a6b070428685111a631094377426382f605cc06e801f00a215ec32c85f1038203ec287850b0a1a098c50384851a260e842458a011a5f0e9c157426382f605cc06e801f00a215fc32a85e30afa196c2dd859701f6098c6984cfd803e143c285823719b20aa20bdc0fb1a5a33f4697817b01ba03ec00f850f0a1601442bf86550bc616444e08d35137231cc69989669a6b085c698c01f0a1e142c69849a1803e143c28589a118e62594699c3a500ce0ba403f4d31874a0ba411b4d2182f6037400f80510afe19542f189c1133634c44dc8c731a4134c600f850f0a16085c200823d05d20e92697c0fb139234b606e801f0a1e142c28683a1074e34a46688485137234b42458caf0bbe178c32c86550be215fc157805102da340a696c9b9052e2702695c16d02ee2672657c50f0a160e94174801f195e2702694c50b098e12fc2868489081e349e639899b1a4306d44b340fb9a4203ec029895e9a3726ac50784c7097e143428889f9082633de200888681f734845028d1b19ee3484507829b003e03740bd80510afa196c2cb85bb0bd2271c21281c101f634960a18007016127ce62d89f29a4708144ea488d940e131c25f850b0a22104c647888c9a430d2467b89c11a1a281c2858511038214dc37a4d1d9402146c28585170a220f244c883ad1105343e0168d058ad216f267bcd1d1a0a281467b850b0a1a1444242849f13b2271c687816900ba142c286848907ee007c68f89f919a226ac07c8c7718ae)) (q (ReplayFast.packedGroup 6 0x13400f850f0a160bd40bd8ce713da27841d2830905d225a40338c9f0b1e19642b2801485eb05e4016829713ce24840164179805a0024287850b02f2314413880fb05ea0a6c5028c0719be08244f342f58a1e142c4f982f3941e301c104899681f700b407d8a0d05362802138cc7113b905e601689b513820a6469689c6805b316c0028179005a086c20f417981f60bd4138800902f233b4285850d05fa0bcc2448cd107ee15644f042fd8a1614342448cd107ee15644dc4179884603ec17a801f05fa05e4028857b0cb215940bd841d13d1108e07d82f5003e0bf40bc80510afe19542d984230b2207044cf89f3080231da2c8c0050ae7143c28886e4884726d44cd800505fa12fc263822f0826143c28585111392100443b81f511d90bf607d82f50012007c684802d19aa01442bd86590aca0bf4179841d93c20056121801513bd0bf607d800519b627a2016c9b501f60bd4016827085eb037406b8cc511c509c662d8009139a037417e89b081f7002428b8519054603ec2578295051e281c285850d090903ee62d82a30012145c28c841d0956108c002801f0a1e142c28880fb19ea0bd406e80510afe19542c88271092215cc43d85930382247c1d24271883a33d400f80050546002428b8519095603ec17a80dd00a215f432d85970af619642b2827085eb143c28689f3136a124417a4271998609c22b9c50f0a16124429b88f681f70a8c00485170a321074255800501f514ce0048390805b05b4016442398b60a8c00485170a3210742558005003e143c28580fb0846037447189f3074a0e84248802b05d20e9c6004423883a001400482a30a2e146425580fb0a1e108c4f984910e2d108e20e8cf5003e01442be865b0b2e15ec32c85f10aca001400482a30a2e146425580fb0846070413844238a1e142c4e4849111ee0abc29b83a70742271a015c4910055107600482a30723142c28b85190a1a324a17ec01f00123354028857d0cb6165c2bd86590aca001465f8c94805b007c028857d0cb6165c2bd86590aca00144da802d000207bc05b42f593ce10944774271800a007c64a40fb8a1e142c2868511197e277443c887f08ce21ea015c50f0a16143447b88ef08d623a2004c0050a1e142c286817d0056002407d827119fe273c17989f30e3611c438a42f3800a086a138c0fb045e0a5c50082a918d903ee1488295051e281c66889f4801303ec00480dd19fa316c60688e28013142c28881ff001203ec015817d000a007c4e78ccf00a215fc32a8591083e248c0df821b8a1e144413041bf8a1e142c4e48c8f136906e6287850b0a22070429b887e8013316c07d8005003e06fc67a80510afa196c2f485330012007c07d81bf19ea0144002850f0a2209840dc41bf82fa007c285850d090a12241548d0307ee27a463c817318f506e62c0863f0c2a15f432d85e9000a143c280850b0a1a14444e4891d0a6e0bf443f88f307220bd417989c1037e06e4211841d042e09941b28bfe81f70014287850b0a2203ec06e80db18b6238c4b483a506121b944f0895313ce02a42b940fb98b600ac002801f01f6333c028857b0afe196432a85f10b22086c138841f12470014287850b0a22164c1d28261123f0ba400f89b9061225bc4b345938a1e143428889c7141e07046708a0484e333444b689f88437007c01580fb199e01442be865b0bd2001428785010a161434288859304e2247c4da89f30436279a2c9c02b000a143c2888cd113c209844dc40fb800a007c07d859319ea01442be865b0bd214cc004c57f0caa178c2be865b0bd2165c002801f0a1e142c4aa83a505d208dc491800919c525560028a0f138e087450245938dee164c4f646f7803e143c28583a507420ba41d38c168b27271c68c8a0481f7001400f80fb19ea01442be865b0bd209c4299c9b513e608744f34271800a143c28585110dca1c6c29b8cc281f70a8c002851b0a1e146407d89530512279c0fbc2750ded03ee285850d09120fdc002801f0a1e1444372871b01f607dc0284269875a1c3210ec21719e5086e212859310f223cc134821b043a070c0de853304e209cc5ff49238afe19542f18cae91c7037406f89ec8b0b0a8c28d851701ca0eb41e4858490df26340b989868b0b143c285850d0a2221d447188df026e07dc4da40fb8afe19542f1857d0cb6165c63a8d1701f6279a015c50b193200ac0bd89e9000a0aa420fc9f313ce143c2868cdd0e290aa6285850d195905ee0028cda82df14dc4e3402b82f605bc14a828f0056281a0b7c2a9133e05ec002801f0a1e142c1d283a100560ba41d3817913e631f428784c7097e142c286822f02de100420985df11da239c32c84671a190aa60bd800505520a541478585140d0aa606e817b000a007c287850b074a0ba42c2817900a215f42bf865b0caa165c2dd85e90bc616440b782a9083e268463981b512463482154c50f0a160e9417480050b0a037400f80510afe19542f1816f0af619642f883a1074e0aa44fa827512a905be00f816e8b0b143c2888d2904c30704372417b800a007c130817b13da267c06f89e710de05e44f980510af615f432c865b0aca17a42c2859290df142c286848907ee26d40b8896a84c30a4c1478a0482f705ec002886f02f209846444c8f8a6e1c6a130c0dd003e01442be865b0b2e15ec32c856501ba) (q (ReplayFast.packedGroup 6 0x143c26384bf0a16145c28c850d010e301c0fc80db12d231cc13141f98a1e142c1d083a701ca3314031828f04d215ec32c85f105ea0ab413a8952810f267c4f68087097e0d244cf8005125e12ec287851704a613ec0d5896901221db2043c005125e086428d85170122021c07881f907850bf60d8800919510bd624989ee85e734bc078429b86960d145ff4271805a303a10dcd1113a906c60048d230012086c13882050a1e142c60381b084e308140048cf08467160402841b18362276207dc51d0a3614640b280d101f607041198271069208244ca42718a1e1444410820902962522119c50f0a2226244a689d9017a0d243d2421b8012086c102899c84370024119821a84d30a3c6484263895e103c24042338a1e142c1d282e907420e9c1c180231a56147428d85190a1a14440b282890466070413189d712ba052c411882104be2072131c02301ba0a3c131894d00c601440da857f128a19546588c8684c70a3c01180dd00b209d41e042338a1e142c1d282e91a5603744d8894b1386015c14780511a4e15fc4dc86551961086e28e851b0a1e146428881650512086c0e082630466275c505814b06922082131c1b112bd08ce287851104ea2074431814b0692276210dc50f0a1614444a589c713860d2413a886303ea22a207dcce51361038619c83cc80bf145c28d83c9000a143c2888c0b128224fc49483ad10e9005663f80408013131c25f850d0a220054004898501ba036c47189e7133e26d44f9896918e6109420989e100be100405788868013086c4bd80e1001203ec4b1421b81ba036c471896901f731cc64b4015802a03ec4cf8219835625a20bbc005125e33e413140fb834a069c4b240158a36145c07d8015130a086410d8c73046602440bb830101e2092c1e1423381f600544c2821b18e6086411989e719f227cc2128263849627b44c6851b0a1e145c28683c913d20eb446f423398e626140e082331a6a281429b824b1a3908ce6398d010496283c28d85170465086e10c821b04c30244040421b897e131c209850d0436279c4cf89e113e61004212872e843712fc26384130a36143c28585170382086c4d489f5140e223420085370be628141d083a505fe08f615c83cc8437070425f84c70826146c287850b0a2e1434288821b07420e9417f83cd047a109444389fb135908f625f84c70826143c2868511135e27f450883ff10ee221c12f82b310c9086e0e0850b0a1a144410d8425112614dc68d421b897e131c20989fd141e0d2410d4233879228342878511038206e443a83ad132d086e2878511038206e411988768433001428784c7097e1434288892b125e24f44a181c1084a21e46058c73082633dc49a401581f60014285850d002a325c2448c7304360864493421b847e05da10cc0050a1e14446058261125d07e6048832301e105de0488086802b0aa428d85170a320054651897f130225c464b8c7302ee0f244c1828904be0eb437c4015855203ec00a850b0a1a325c2448c7307ee07e44d58a05132a282c01180f9051e018462b41f98552145c28d8c73079214440fc8cf9069207045008d15132107e615485170a3631cc1e4850f0ae607044f48269131907de5008061132105e64f48061131905be002892900c224fa07dc0150a1e142c4e0899b004605bc4e4829b01f605e402881f7180e270c02c894a83ef25d44e089b5138e06c61a48cda82f327044e4829b1336008c287850b0afe19542f181b102f2271a0d8c005125a02444e089c912ea26d4287850b0a6e0d243b740fb938205bc4e4829b1336008c4ba8015130e03ec0288055129505ee046803481f7272414d899b0046143c285857f0caa178c07d817998e60e944dc82e9042e05e411e40fb93920a6c4cd89b5138e0d2407d853482df0014496850b0a1a05bc0488c97091208fc041416f8552270c4ba89c1136a146c2878517130e34a41e489c7069209a200ac01502e605c44cf401582de26d2002cc5b000a00544bd40d9852e33444f04015802a05ea016c9d5136210944ee4015800a036401680d9002a06c20dfc2b9095d06c669580050a1e142c4bf897d12e606c41d28309036a258a0d8c00512ea03e46518421084e25dc02e891b003e143c280850b0a1a1444004898319d2315c13181f30902122c62a8149026a139c0d8887f068e0d0c5ff40d9802a0014287850b0a1a25dc4bf816d072212241fb8d1f01b200246038970802b00540bdc005130905e64e4840113350056154800513020054154800502ef146c2878519128e0a240fb897e82df05dc4cd4015800a25ec1548005130200140b78015005b33444be40158a1a142c154801509120fdc0168173000a328c00f851b0a3214444b9897f05120a3c12f86e10e0607e4675416f8a1a142c1548015090a122c24483f7005a05cc002801f05221bdc00480510af615fc32c86550be2178c683898281c731942b2402d800a25d2004c0e31305001662d8005005a107c002821b0011017e4cf89f30a1e131c25f850d0826278420088e680130014004805300be00b402d8219037e271a07dc50f098e12fc285822f0802104c0b788ec805b00b41548d0b001100b6004801580be014c4ae400998b600b400480050a1e142c286851102f20054628827101f605ec0e0887910fe11c4179417b805a329c00ac533005a) (ReplayFast.packedGroup 6 0x14662ed85c48a2f188430f45158c421842280c6210c0913fe31085fe89f718842f744f98c42167a10fc647043d13de32386368993191c2f644c78c8e189a1f9c66d07e512fe33686308977175432044b98baa17d2255c6170c5d124630b85ac891b18fc2d243f18cb60fc2238c65b0b5110d633485148867199c28a44318cbe1452217c65d0a29108e3328514883f198c28a441d8ca612e2209c65109710fd632784b887e7192425c421f8bba087a006c55f00190fc62ad800c87df155c00643c98a0e32ea1e0c5030a790e462778c4a871f142c627435783c230ea1aac4d718650d4e1dc8c2e86a3135c27f434789ae30621a1c4d907e1066626e8198833713740cd43018a16151a17fc50b0a890bf6285854885c7136c17142f58a1a10ca173c50f06a50b96287835485c3143c1a842d589b20fba157c4d907e90ab626c83f28557136c17342a989b60b9214cc4db05c10a3e28684308507143421a426f8a1a10ba0cbc4dd032d067626e819c832b13740ca41d189ae13e20e6c51103a1072e28881cc837314440e541798a1e0d5a0bbc4dd184905b6002893c81f7001449a40cf800a24ba04ac54f0a5d018e0bb806316be02540bc8b9e812b2e0c07c8b13173e05ac1388ac51532015c0a58017017e32d2043c06f05860b545ff406382ee018c137808701f606940b68b55147e2c9c54581c100ba02f4007814b0371021e043827102da025455a8b05145a29fc00880f900ba052c067813c812b09c40b680dd0382069404a4275943a02fc50c409595162af40a58065017e04fc04a80b084e3022c040426f834a2d6a134c05d04c7007c62f85bc8053017401440cf8046343a031c17704c2018a066c0cf0a5a033211dc32709de13da10ec21d017a02ec539421d950a02fc55d421b8382050c2e086170af207e4000803c843304f42e086170af2319c01e42098172307a0fcc0dd0382036606c80b083ef16942d1863f0cb616fc2cb8d24837332cc09f417782ee2d7c0d8c1ab15c905e61078b2e82ef08140b7cb5b036a2b8207dc20915f5036604a8142815f0e841d182cf06a9025665b859a810f08145bf4063840a081c5954051834a069c569402d8baa17aa015c2b50505005632c85948013005465280150012001404a8926802b0024002851d0976143c2648519002a00b449789e7136a01444e68063024226640b08195028e206c1a489ed193627cc212802a80c7045c0044051800a0254497402d802a039425d850f097e142c28b851900a2018c0e084f91a46021c60384af19360814286851113b600b44ee895b091a223a043c1c1040a27641a4808680c7014410289b080a300240288063012a0704002850d0a2224f4698894280c70024002809512590146004800500a2025449e40518012014403180958246045a031c1c100c5021e287851110f9018e00282a9127e146c28c8511124a0a2413a86e080a3002400a8005125a048c64e8ccb12cd00ae4f989b5139a0014497851d0a2e14642868121094e27bc4cc8161091e051c41f401580560054654402b802a086c00a802b040a09c2015c0150a161434015848501f6143c28582b9074100ae1c880158012001426384bf002a00ac497812300c600ac0048015000a0144497402b802a002400284c7097e00ac49e812300c600ac002893d00120054028402b802a002426384bf0056048c02880638496102408c405f847e0c42028c5170a3212940918188805700142868511128624b421281c10ddd005600480050a1614341548cd1090a122424583f7002a24bc4f3898d01b227a40bc89e1004a085c11c85df0cb217c415782ab075e09bc4f5825113bd0056004850b0a1a00ac24483f7090a122c66882a90a1e037400a89c1140207dc4fa8173004a0a44028857b0afe196432a85f10bc60abc66c823a802b0374004850b0a1a12241fb848509163344154805f0246061404381c1012a0054031899300b22522031c2a900c201544ae4015838205cc0a2806301ba122c028857b0afa196432d85f10b2e16ec09f8cbd000e000c05b825f002a0aac4ae40958a2219e2043c063130e270c4dc8061004a085c11c85df0cb217c415782ab075e09bc4e28251136d018e14b828f13ed017e002892d02de24fc49a8173051e009410b8c7a80570024287850d11c600ac4f389b5131a27b414c834900be27cc67a84250e2605dc4f0821d0bd2196c2be805100aa254a02fc9ed053200144978123131a0aa466889e902f227842c283ad004a01442c0863f0c2a0e3c17b82ed12d227ac04a8034805700ac1038990805700ac669834900be06e4103899680bf081c4c3402b91c6002425d850f097e145c28882a90056334402f8063010e048c0c28189028a122c27c81b1015e01844c3899503820d2443e41b1840e264a057c0510afa196c2dd85970af619642f88cd3069202bc6648986815f070465e8007016d021e0b9886f138e270c1a4858480c70a5c67d405f8a2e146c1e48511004a26e44fc89f7131e07041d686e68057001449681c100bd00260158009194900ae00480050a1e142c28b8519036224bc4f3899f139a008c0b582fd01ca07e44f98ca7010e301c66284ab00c6124401582690af619642f882f301220862015c9f3133e131c25f80db12d231cc20989e10056100405785f283f3267c4e6816b0046)))) (q (q (ReplayFast.packedGroup 6 0x2a2c58280bd019a1a4a134c055017a03dc00c814f007a15d429e810082072c9c5458055160a02f406b8c31167e03dc00c814f16ea00f42ba85770a7a123408180e907ca2da4128824f16de0ebc5b8413d81ee04f42d481028413121c242814187b60bd2031c31d05963132018c00316aa2c140188a8b00c60274048809715a62af40a0804700b22dbc0b48b3f024a06140c4815d035f127c251828f18261ce20b4c0170615050605f801700ce05040ba8b7702d22cfc0928189093a304c3584169802e053c104414180ce036c0618b3f024a06140a281af0079018e61880ed167e02e407b8019029e018c0238059027a2dbc2de824f0a7a2da408183e516e9018e0a7801901ee00f42b885b90b760502018cb55160a000c5af8a8b00622cfc0928c9d00a100c606e81c102e603dc00c814f028616f4641853d02062dd41f28b69048e093c5b58b6f004a01641488cc0803712ec2db400380062c3c5bf8b5b02e2018c00d8a5100622cac02d8a95001e09a466b403196fe00c40298a94806306ac57080f902e2008c4e989d1006215942b385af191a317464081ad034209c4561806500220fbc1ea8a95017e01bc01f82c304460fd410f83ff1761006e001816916562d6c5bf806300360124030830480372d6c5878b2b01ae2a5405e817101f22ec400d8ba907fe32042c485b1053e0a746418bb3175e050c2a181b703fd006e125824d048e2eac5d68ba7075e09ec00d80e9007e32342d143059756093c1828ba68617053c2d5430582e2092c5d88579175105a60018b5b03560984570401d803a01b2014c305180d000e0148003041e2ca2001c0290006015c5474003800600a45848169149a06ac56e8a8f001e335c2b38c5d0616022c55f8065017e01b2185c1ab01022b72182c375015d0b5e10f83f485270f6417a4209807a01b429b857482d7024404341698052000c0d5826115b903f61ed840e810f06ac56e4041889a0bd2014c00301f205ac07e814b027a16f42b480570082083c0d58afb159609c455a8029002e28b4104808681fb010453f40c3829e030a043c14b1969000e582800316a9017613480308083083c00180f902d203f402e808700822a12134c565043303e42bf402980ba00a466b800f14e5021e07e805d000603e40b480870432022c2e980418296003c020421981f208640a6c2710ba5021e07e805d004e000c07c802302d2160c1348149029a052c4ab895914e6174c03280110052024c2b285670ad22aa42d785b907de3174640814307aa06b40d08293154e021c1fb8aa914e608c4552824304822a8c1858305025a311416b82a90ff90a4e1ea806512b2255c0b48293010f1574054808685270fdc1188293154a2aac2e0c3090481086602e81690296003c10c45838baa018a2bfc5b90b76050a134c0f902d209a409e457984260ffc2c88c8081fb000c07e8057150a176c50c423583562bc207ec00301f205a403180fd150a28c40a5813d198e15e411a85c1035602045674235950a08740b18aba81fb03e4011816901fa28640a5857f027a0fdc2de8cc718de15e42ec8271144a036c033807f0b060ba411a824114bd176650c827502c628722e3c51d086903f62e380970bb2032407e814b0bb709842e940fd8d0203f434645d9812e03b22e3c5c70bab171407645c78122174c0a585c68ba706ac53a45c781f205a409e8cc70af206ac5578a75002e02fc01e45c581e20dec06981e503f5058e00b803c82bf058c295815e8b83023428045a584520b522b0c2b5095d14060d58ace892706ac557438785f2140420941af8ae2068e00a85bb0161060630483870699010609e8d0519ad000e001804081fb114c0b240c3803203dc65a4041841e2c9a001ca8b0296000c5458abd002e015c05f803d0aea14dc032806c80072a2c02b814b134e268c0b48003147e003c249808b0132335c5698b710aca159c2b680db00ce31ac2dc8c8d0ac2068c0d7807f027e04f401e804103020bac0de80fd0186110c5ff449380ae052c249458b81b6314c149829516e62ddc2a182008927003c07680b9001700f42c585748007015c0a58169012e2dd407680f10172169463285b9027a002c001803d0af215840c0849316de094c1dd824b16e22dcc5b5829d05da08da2d2c0570ae2171c01e81810036124c2d245bb836e07ea2dac54b182116ce2a784f307320bfa2d6c551182516ae07b813d020216a629e85bc8b4b2da41278b6e8b3f025c01a459b817e164a2cbc4330a2e0ec22cac4fb0865164e03281f88b2316d411c458f85ae1d622c5c56919ad086e0b9821a8b13008c62b45858a06322a0fcc17303f11606032858889af135c610457f82e232122bec509194115ee2818c428ae7135c60a402f803e00ba216c505085910ae282842a88531414214434d8a0e0d321f5c4d307d508e60128238846f009411b41158046045203fc02100fd157e1538bf285bf135416f42dd89aa0b7216dc4d505b514e62818538838b14240e2434f8a0e0d3a2adc50717f9072628481c8838f14240e342d989aa0b6229dc5030a7515660ed8bf087cf134c1f343e989a60fa211dc4d70475155e32b864c8a93195c31645478cae180a2a2c6570c4910c633084308a7b19542d545378caa162a29ac65919dd0fbe32c83ee8a67196431d451d8bb6176228dc5db0ba5) (ReplayFast.packedGroup 6 0xc626081d0804702fc05e8abf0b3e2ca200bc12516862e640d58add002e2afc00ec08d0101005e00c80f5017e001c2c6849109560404082814507ca061c5c6848b048e2e3c1ff8416800f019400e400180520004003817100b9001e00380170051006e279854f07320bf200aca750b362aba003c001005205c407c8023000e005406e803113c6279454c800f19ae15942b385af0b72323462e8c810286139c0e180a9015a09c401f83ef158a0f5403782c304460fd410f83ff178d005600180290002001c0b880f90046098c0a185090382070c4f18a99001e335c2b285670ad616bc29a8c8d18ba123464084e7002a2b141388b2f017a00fc074826d074e0a945e282bb093e030a00ac0150035030e5e483fd178d020e22882f48037019405f83ef016600fc03783d504620b2411182d6800f05c407c81ab15ca07040a185bd0ad2335c0078a74800300a40018007000228b40d58acb02e203e410c85a714fe0a545808125193a05ec55a8afb14fe033406286928003020c00d8a3101ae03e40b881ab144a286405e8081000208640c385a1030203a40478a67075e299425081ae800302f406b817101f2051410c81fb0ae206dc01e800101b1006e0418a6b0106057406f8a6902e206ac51282190ae2058c50c80c3146a24e40b6801b0916061c0a280c90bb1006e0b882010a62150c53683fd08e6006c640415d82e2020c0d58a2501f2058c50c80c3146a24e40b681810193022c07880ed0d1a08041bd80c90a9e14bc0ae844d030d060650e804d80ca01320b1c0b901da022c13a40838106058c0fb818102e203e405e821d02f604945928019029e08642d3810083ef058c0b881f701860a8205ac185031207fc0ae80b48543086c14fc12518621a4c14e80cc843706ac56841f7817a14020b1c163012203c4100854f0ae61a3a0b1c171043215c40d680c3009e2b44092859f030a2abc0a28162835b02e405f80ed012e124a041c5d30bb6020c0c0c081011a03340198692827f113405ac47b051d020e542817101720874046807901060b4c174831d01ce2aa410c8607063102c61a8868e80d308642c3404f82e203e406d8067009b16ec06c40078052001c00bc1a51625001e014817101f2008c001804d027e00c414f8017126e24ec52a8a31038207e410d800703ee050c000806902a2054c2b880e90b7e320c01f836518d2330421781810169005e0b880c30062013c5978b49024a06c40bd80cd02e203e4562806501b206f40e1801701862d244f289e300461e3c081878502a601b42c38c5d002a16bc1f785a3016632041ea80e9059206b42ab835b083d013e0b880c301f2166c0da804f01620234618820716490a7e0b880f9017a08745188b2f0382050c2de853d036a2b3c0468c31164a0a5600c814f020104fe07c80cb027e29542cd81b5143a09a61388a24827f05c4061813f1692049464e81b0827f098402840cb8172032c52a8275036a289404580ec8197032c0d58c1f15c9032e60f8050809b013454c8207150902c61038aba809f081c567404d943200a454c81b504c229d2025ca55040e28c2018c0dd01ae2cba014c003160a2d540188a3f151604fc1348029164e012c0ba8b7701ae014c00789a71346335c2b285670ad60054646848d007a00fc074814502a2054c0988365030e02c405a842f093e01a43048b6f075a0d32025cb5500062c140188a3f151604fc134805300522c9c06b800f003e269c4d1830b0aca159c2b5856d0a6a323424684ab007a00fc074814502a2054c1b282a5030e108c5b7848b093e13242508b7504fa0a3c34e868d019a01cc3828225083100a60018b0516aa00c451f8a8b027e09a4029800f00520134025804f02ea2ddc66b85650ace15bc00a8c8d097200f40a28131030e02c4245849f00ce2dbc569808b05e501360018b5500622a2c09f8029160a28fc1348053001e26a44d282950196032466b8567191a00f40a28187009a2dbc25184a10a5d0136582858b04e22b4a014cb05147e09a4029800f157a01941588b05147e2af4032830504d2014c00789a901860c2c2b285670ada14cc6468c5d095600f401f806f028a05440a9818709162dd425d8b6f093e2ddc14f804d01be11d45b98531077600a214fc015157a019451f801f0a6a02cc150829f06822dcc5b583bb06a603c461480a289770da44d389a304f6107c20c84170a8a0f3c1f5430b80a6003c66b430584d2014c00782950563012c66b85650ace005464680b1026200f214ac0ef04d2014c0078cd70ace323401e8145030e0a5415c8b6e852b03bc076858b15a6024c1a886a084d3014c007801f017202f405f8b27157a03bc076809901162dc456980db00ce335c2b2856918d601fc177820116e6150c1dd8b7716de0a540ba855c827f00c451f8a8b00a6003c5aa8b0516be04fc003856519ad04fe5828b55006228fc5458053001e000c66b80bd164e02e45af80dd038205cc029801f0aca15bc2dc8535097204fc0a2803b030e122c1588b6f093e2ddc150826916e50ac615883a701dd09a61dd80ee800f07040b980150b7209a40038142852304ac0c2426983820374058415b88b2059a081c15d02b60bd426683d9032e0442018cb0516aa00c45938a8b0006040c1348b3f024a02f4148829d8d261ab4038810f022205741494291964e)) (q (ReplayFast.packedGroup 6 0xa7e543814b16890a7615b8288818b0e5c17340bb818a02ec05e80bf156d02ee0628a6f01762a0214ac50b040600220a9c0ab0076054c53d814714f10a4e12f834c81730dc405c4273826a097c5c18add036a2d520a9ca7715fa052c57f40b9859a0b92049c293012602e4040808903f60a54350829d02a60d641b0821b0e31054e35081d9031e14240a9851b038e02ac38c82cf0046013414f817901de1c94380866f0cea0e0c07384310a2e0ed41398b2e82a707642848677086a10dc14f87190156054c36486b10dba08360f3820c853f0b3c11a81790e820e0c2bd429d89aa253c4bc87070dba02fc03a896082a729f458389790a12054c21a42958656032c28f85210aa6152c2a8821b074203bc104828f053a0a5434c869b0d461a7c34e838908ce2f4a14ac0ab05290a765838b13162a2c5c57c8b1b0756109439042958e361c3438b871508ce039c59b429383de02e213ac45902c9072621f8135039210ac136c4f70b9d09a6322842284c7108c26383e6818b29e457b80c51561098627b842a80970a5c025423d8cd614ea0d7c50903ae06ba11ac2cf073605e2118c6b5087e1b62111c509035d087e10f844108761cda10fc72708721ca2106c10702cd07e610681f9157202fc541420d841a2be210ecb15166202f454d421b859e0b9210cc37b01d60342049c0810126022410d852303d2086210dc0810126022461f80b9043609c406985290a420d64065870709aa07bc0ea818f0a121b74358819d032e041c26686c905ea06bc39c421b8102024c04480cd01a201c4290821981961b7205cc081011202e434b8093043209c437980cb0a42148c0684219810202e434b8093043207a4366421981a6148410c81970d9908662628c370de5024e04780930199016e02d841e8427035c16c420d9566031453e41f9817602f453840b98172020404481fb00121bcc277832b186e14842a9854b01de1ba437a80af01ce07cc59982e703ef0e243724119823e04620e1c4b1096a0be20d8c503087e11ac218866f034506be21f8135085e172c0e2402180ce00820d6c1ad17d20eb459d41ad87520ebc59e41a389be14ea0c0c5090386192a0bdc441028505c61e883ea82db101c08e416b87e2159a010c0210b9105a628a86750c1e13dc2338429096214e20b1c13508ce2e2a0aec33b06a105360d38ad482870f3c1f4413d857e0c5c16d4105857e041208ac5170ce9041618b83c105b617ec338410380e2065a07cc55103a103d616782e081d3119c29d40e38532132c16a40d9986e13041a140d789fe10ca065c4ef186d03261b882cd05c5030e0c88c2a816b118c29c40b185960aa2056c22b055502a62aa823c812f00cc053409185960b8a046c32d0531022e27c8432810f00cc12e406f86520c3a034c619076101861158c3480bb14ac29184a480b717ec16d405584860a62028c0770339011e023805103562d7a027c3d1085901361b982e48097085c11c80e319ad012624f8482808f0144572404588be0a2a01fc3db090900f61e58521078900a61a880ee80470b3c1b7839505c1005e2278292800f153c003401587ba1342003c32307320f0a001c17318c500060008015000629340298a8e800700540008003165201545474003802a000402480470052000c54780591726001c04b8c31049e092c5a18b8d171e2e6407a83ff0426164408a4007800200545478b09008a000c55f80bf002e001c5a18125030a040c356400780ca001c0d18586802f00545478abf000201645c98029002e2b7460f809101e2093c1bd83bf171a034c5ca82ab03d2163a00bc1b517050056000801500a6016c0238029150a053453981a51532004410c8565005d005600080470052000c00a8a2d14fe016402a8b1d15f6005c55a809704a602c4078401782d22c040d58125193a2b2a00ac0010052000c00a80170046286402a8a31035609a2011c023003a00fa011c097186203b405c804f04c2011c2e9821b15e6016400c814f046a04f412783e515dd005e07c8045008e005c50e82750099005e0238023043a00f414f804b00aa005c544404b950a05a4592403f8ba601542804023804602442e28c1e804703e402280470ba606b40278aaf02d2019456880d9024a06dc05a86ac802f01a40034015802a00a4000804b0092011c0d28b2f00c22f141278bc704962edc2bc8bba802b005400180290002005c1388022802f011c04b8c31002e2a645a48bc700b200640a7813d178a0f941278bb6802f09c40284015805203e40008017002a00f403281f915320154597403d957601545394015805203e40018001008e005c01e8015012230c40d28ac5153205a45a44015802a06c201eca550b26287200ac0f9036a0052011ca55036a289200bc0cb034a2b1405d8b2e800300a4001817d000226f44e089bf13762c2400b802300ba2afc0378a8f001e335c2b3856b191a12340d5803d007e2b74225808701fe032459480d701d208341b285c2810f00040018029002e2a3c0078cd700de159c646803d028a009c148406f80ba2afc58480b9151e02f459480ed0116021a02ecb0900ca004466b856718ba01b405f8a8e8047000401481a51705005e0008029000629345848a8f002e06140c48459004601740b38c31053a30c45848a8f0046040c3c7816b019901760f581e70f0d) (q (ReplayFast.packedGroup 6 0x79c297421183b605fc108459f89121292107c3890af507960f2859e840b08145d0820f166119b604980a48b530d742d445c78b8e19b447045978716165a37bc1af11b103460f480d082af04d40ab46e78a12141444946e18a0e142443f46ad88f209ba1b2c6ad118a0d9445046ad86c60da4455469f88aa0d0a0a3c14716fa2a340aa8b408437086c1d182e68d3b02bc173469b89960b9233cc67910891a660f788968d2707bc3fa4679922e04d444b4677868613340ca466d87162342103c071033908161028207165919a60f7875e8ccf022405146658c8a1dac1c687648cc71dbc1c287688cc314840e8462781a20264069404587020112188c2c106ba189a075c0810621035607580d48cbf131461b46278c4e10ba32ec0330cb70ce412e465989da0c2e2a9830a8caf195c1ae835f1141195e45e8369114d038615980e08cab0b0416388ba858701cc161402b88ae089c01542fb99560bea2c9c4570b250a3615a84570519105e224843b1081013e20b804e833f10c42eb8211033e06a60d48bfe89f3134c28284f88ca70cf4623465183b610c4337853a86570cac2ed45d58baa10e421f843b1071193e19e8c448c9b138c2c2464980e60cd4171464787a22ffa322c38907161d8a320c46702fe2ed231fc4c3188918ee28c862a8c6f0d8c1ad884e8723152c1c8426188460f4413045e9844e17a2318c417085113e627c841e8c031804217458d89d22ffa2c5c58b0b1912be2578c3104ad18be19e85b48c5b0d5436e462983da0642134c17f04d1189e304834e8c4b05fc24b44fd89de13f2310c5510475169622d85a48c3f10c433785388c2f140c28289168c2b0f5c156461188aa11ca303c36306ba2382302c35b117901a61e4838500d1180e1e98465085517fe24284088beb076c3f045f3871211ac12f8bea8be303c406845ef88b60b522f6c51f060105a612f8168863b0b2c18e45d98bb210fc21c88428bd717ac21e843f105d17ae420844b116917a61bf807306660aaa2f1c51f03a1177e11585be8adb116c2b645dd867a0d1a2edc4ef188916a628385a88bb3245422288408bab17542228441106d17564838449107d031e1b380c68ba715441988c128b9f07cc1e045c981ce08422e3c38d0712234a2e2c5c511c20d843e945c586b60d9c3e545c383c6167a2dfc455078916f62de87b906ca1f4a2dec36d06ce22aa2ddc4c501f116e622484308b6f14b461545b185820afc46843e187c22ffa2d7c447044a084a2d5c46b09be14e22d4c2c10425169e019825a8b470d741b1885a8b43131426684088b3f08040e5459b871614e22cac4ef188d0ece1c583b2842713541094593856a12922c5c43b0b1516462a88c388b1f0ae425244f98a8a13e22c6c58d0892111c415458d906e112c456458b887e10f441445898b12162c3d783650f79162e1b3836d113116261b4836306d61ec22c3c7c506da228216fc183095d035e06b82de8b0713842c243e998460fa220cc50507a210ec20c457f8a1613cc268457981ce1dc22bbc54502e115d6270838d0b0915ce08a83b08ae3134c43040698c1601a2027c43b009d14ee27181f30a7515be27f86288adb08a41e2456587ae1592131c3cf082a1104131456b823a04b22b4c11d0255159627684088ac323fc1c488f08abf0e245fb455d871a0c6229ec089014914de2e3821087670f0408a83b28a6b11a40d14533862a311214fc4391215031e07380c681bb24542208908800703740014147828e0a7a0e4c1d7039113e621d84f8895b0764256416988ce05a20dfc555037d144622b8560811b0ddc046430f89de0c3a0b8c43b02e101562798054820707a4081417b882a05ea09ec3630279113e2a98572821b079c08640cb8aa6032a152c44b0549104e2a68412852b144414a43d9867a304a18ec31d053106e61ec844f068506460c881e10371140608f811681eb0e6c07a44f9844a05c225dc37705c512e609281888963232411288b28017003c00544ad86c23122005c053001512ae03380db18c10f9e22383e689530cbc07644a386e60a22250c13517f1124e1e8843b07d111ce1eb834288231374239440d88221304206402181b60082246c07b013d0ece1b183b289170d6c2c2440f857e0b6201fc40f007e104223ac47516f22db41fd8b7a88eb11d45ef83fd17c111d61ff840117dd11ce0f48c0486ab13ac1aa442d87ae103a1e1c12300690c6e0f181b885070f6c141430d8952147c25640558732153c18d83c3059601541864419884613dc214441789ee183a209c47d07df13c417f43d5848209621e5c33118990efe1e883e682d310e41c48169096a12cc2148c590a7105a61c4843902d20efa082c36302090f161eb82d4877f0d6c1c4834c87770d942ca855e821b11740868166875f00cc09743ad95da069456c43a9898213b427582c8874f2d440d58ada860b0de41824395856630721c7c4f1071d0d4e1b184d5031e07d40d74337879e134c5ff432586ea0b9a18ccae903562d8a187c4c309d60e8c0bc430b866e30da065c32501950a761bc829c860b114415842f3882613fc16c42d78066028a164c2f50506113424342c386660b8a15bc033065208fc12c40c586de031214ec45705390ac61598288854b111c21e86c1002e1b120afc10902bd0a8654f814f1699051e0a781471525) (ReplayFast.packedGroup 6 0x54c35140df8db61b6436a86d302d21b3a05bc0b701be1bec20a86fe81bf037c39f87230e6e17cc38b40df882a1cb438e872702d21c3a05bc7310e3e1cbc39a871102d21bf2047c253051101fe2358b8a80930ad41444037909e1c1a016c2250e01009613b8700801b003407d8541005a000c1ff8733004a00dc397804901861b5a024c203081900de2f1828e804b03e42434003823a28dc513800309120b242668201147607340e081f30de9000e08e8a3f052e284c5138a37004a1ec452383fb0e661cbc147851f08a6114461b86c30dfa0804024803b006e000c51d402d823a14c4016807f146e28fc3d88a47052e085c1fd817508ee08e431e402d805a01fe1ff83550e650126513806500ce286c50f808f010100b608e8a27005a287c0498081018601240328a1b011e01662da86dc809304740168a1f01120ba404981b7144e28fc0248543148a0d2406f8236809304740168a1f0126030c04081cb039a14ac26682f50906194c36e402d823a28fc10b82971426289c51b8531004a019c06d8393148a150c51d8173038201fc17482f114860edc1ce8341016e1674634802d046609ac02b8059083628e40248a40876f0edc1dc8a41145e016405e800280ff289c06d8067147e1ca42f28c2700fd08de51f8217052e289c05b82370b310e4e51380db147e085c14b82f706920e4c30982378bce08da2a0c11d0bc213ac279873301121c2c1ff83fb143e291c17b85411489178626084c5023a08040e6840d05921cbc39d86ef07fe07d451d440d8126047420d8489081a17843d883ff10371cd40fa86ec8f6328dc2128a468bc329242128a5a881b047452a8a25036a28fa0d4cc2b0de5003600681a9040100360d4840d001908e62f38238891f0e8406583a4881b13b40e8851f0a4615440a082090396103408b8491023e05942f08a4914b6293c24784a28bc307cc0f786f4892304bc1f8c167030d00360d4874101f6009436e81910de6024c0fa8a21142a29545148a4900ce06ac10b8a3b022e0fc4519801901ee053c006849102010fc65248a15023e041c527814b0d9106a607d81a90ec60fc20f1c1e303950fc61aa87390dba1ac41fb81910de6009404981ef142a29545148a2114920a5c10b8067026a04e411c86c90bc2041c1f8801914651d8e1aa868b8dba16a60fd80c383c2030a251c6c70e6e04d437841a989e20f6c3d841a7857608b412b41518382294a07dc15101f606a4294852b0b52069c10085a8834f28ac27881a709461c642a187628b5328ac5258a530396070437944a39496297c5318409084a0f6c39c41a789e208d417382e5034e132c2a184088353054407d872b1496297c0a0873907a210ec2128a6309460e5439281a90e3202e411a8707034e150c17383730e02216c41f41a794a602240d38a22835328ac5258a5f126224cc1ad87630696150c52981c10de6072c0e681d3031a06a21cac0c50e32097c1ca87008947292c52f842514c620dc3c7820881f728ac5258a5f01f613b41aa81d10a3e14842a98551028208240578a630ec60b9c40e41518d16206c50b8a4b14be1cac20a86b10e7a20843c78837027e1ce40a88a5d04ae09dc15a870082a31cac21d822110b6136c11382b508ae1b24383825b0946054418a85a90e31216e380822d04be213e05c87188f1f0ae414e825b0f1e095a41bc7410e5603ec3928837015e0e841b980b90e0208b4383883f844a297241bca2b14c21d8c1c5871910571c2c1678178904328ac07d85210a9a155405782e70ec61c6240dca2b1496297c07d83551036074428f85210aa6154410480af05ce298c1478763103b109438a481b8752122408e870994c60ff451e468b8e661a2c2da8735188a0d44277871f07461c241c58a608d170cf434547f5802e292c52f8a63084a1ce42b2872e85bf148c29582de8f7b041c10347798f8a0d8c3e9452786ce0d8c3df40958a1602520b0c1e7020e058204bc329012d0efe11283be89b7060c28844d98a4e136426d8525051208b2332cc2b0125198e33286630ef108f6271850303ea076411e463b87b611fc1374559826a124c31d855882af075c0ab47b188fe10223d7c10908ba0d0a3d2c45509491e3e196822c85f70afc27083c107160c5c17d4643881e0afc32141c583ea063c0e24293858e0a4a3c2c3db0d591dc622d82ae892b105423484df09291dbe13387828ed7014c66b476986fa0aaa3b2c76516ea2f6c2008bec8ecb1d945b583fb16ed1d961ff83fd17b903f624280fd090d1d8e530834914bd1d7e0c781c68223093c12883cc821f0444087845d05a91d663bc80e70e9d196e1b7839705c10dc61b880f48c4701d40ce40318216188c0ca852b0a4600c41a14623898a13340e8851f0685174615c865a855301d419982a8869f14b417142678a6a188c0bd426583b210c2130c5d1069d04ee26982608087085c14b802501b6099c660802d19063234132813b0156010a394c297042e08da373c3db0dcd0f2605583c885870dfc16140c986660322389c1a7034a2b5a0b5c16b19ad1c362fc840e8dcf114c13740c783ba031a356c44d0d59081e0f482068c930dfc324402b86fa00aa1dfc43b077d1b8628186e08537140c373405586ee0152143c50705350a161438529050916e626985b8822b0ec408a8c3c8e0b079c08381948df3))))) (q (q (q (ReplayFast.packedGroup 6 0x18d42db84d5058206342ab400583060b7c13a4003800a019c061805d012604740fd80030de61bb401886eb06aa105437a86f103e6154422784fd03a2304c37483a301be0cf4322831880071424002811d00ce030c02e8003004e07540fd800f001a063c0f7807f09ce019c06181fb000a0474049805d0006009c095812d008e03fc085810702fa1cac364818709a60f3c224878f0e4a0a1c38c80b90e0e0d8c21a841f17fe14642a282bd02b20fac0268024801b030c0fd811d06aa04ac09681ef020e01fc0c3855103a213bc1d480df074a12243b2800d17ee0d2401c86bc801f019c06181fb000a047402e8003004e1ccc0f7812b025a003c08386c3030e04d42a8872f07520742002c067018601740018005004e0fdc025803109da00fc1aa81d10402147c29085230aa615440498141015e124410f84850bfe0b9c083850109960c4c05b86ef0e761b140918736816f02dc37186f50dd21bc435b838b0c8102de10081ef001e04d436086cb0d7a1afc35d84d303aa0d6c2ba404b87ee019c061805d00061bcc05b85a10e0a1b240fd81ef05061ce409a800f951a003c0298b8300962e0205bc00300ba019c06186f30a120fdc23180b7028a079c083810d03f6059c39581d503de10dc229845f0e721c0406d80d902722e0c13c813a81b71cac54c8a8710b60f9454b40d980a6003c3b5856708e204045a3804b169102de04986f3003e1b240fd81ef016e1cf40c3817f161a2df45ce8a93173e2b7c0998131052e085c029800f095502de0eb84630f0a11f439c8741026a071465c853a8167110421c872b002e1ce2033c00300ce1b72047c5cb17f101fe58883ff1605019e341835500ce07fc013807f0d9a07c4049808f09da13bc06f811d074a1b442ae86d2811f31140e8833b066a1484291862701de123203fc3550dbd019e10080fa80bb000c3588355040201740e884c509de037c0e683a50112080408b86b30d4e1aac35481ef0ab901761aa80050a3e148429185530aa208240e580af03120a3c173816503121acc35386a502461aba01fc35509da03e401f404388b6010a02bc6f5026a1cea021c229051500e637281350e2900d636286c70d961afc35e81690d71003600683fd07f62d4a006cb9107fe2d5a001c00d0072000c1eb8057006a1ebc0f18117008500d60c380350c221404021405787ae07ec01a810d0f5e045c21684ed0db900d60c381850c220e3c08580b70db9000e01c800d006a015c0c2805d03f60544018862d00ba07ec0068039006a005c2448003011e1fd202ec00d00ae00e40c3803500ba05442dd81cc80bb030c316820080af015c0068039006a005c0c486b10aa2074427585410912000c3fa4057801a117401c8035002e1ebc0848183099a13040b38483039e148c0fd8301000603f201ac057021a117401a87af021213040b3852303a21b7201ac05708ba043400b803503121ac43178551067a194c2cf80d90982093c0874057830a047400b812500ae00c406187390d921bcc04981fb026a07bc1d34057830e11541a184c101f21b72021c42d09e2080201cc0390ec6080201cc00d002e0174090867b0e72054c04986f300fe07bc5148a49142a29545278a21026e04d409c8057052e085c06d8067008608cc630825f18d200e405941518e6604740a886f302a7030c36e415180fe07bc1ff8a3a82430d54006805d002e02dc244800301fa154422a84a68007003400b8489023a1c242f0800281fb122439887350e5e119c0f98a5a816f005c2b285910909023e0068017081a1784001872e80ff292c0a88a2a80070ffc001405d80ba0d5407d80fd00fe07540498017011e07c40a98145031e138c05b8031028e04840e880470db208c427680df026a1b4c36b8b0713660f4c143415381fa03ec03f80b70062057c35a408f811e1b2c086815f0fe1023e0f780170e7604d45468b7d02aa2d04359810b0dbd01fe14a80170a3e148429185530a9615440b280af090a0b9c2b2811d00fe1cfc365873b03de05fc047407f83e201fc09186bf0d86157c35e407f89461cc403f8736824707c40bf816317461c841c4871481fb03ec14a80170dde03f428f85210a46154c2a5855102ca02bc37486f5090a1bc435b82e703ee190207ec0fb016e00c436640fb839a072c262852303a1017635880170e72057c364805d023a048423986110a561cf40e5817f0de607bc047c13516f90176094810b0db90036006808f00ba1a3a047c05d00661ac202ec08f0aa2017405bc3d900690176019808f0aa21a0c1aa81d11826131427683a904a6122402e830d024a0652047c355052a023c08b8035067a054c2478123091e00d419e830b007e03f461b851f0a420a3c07d80b682a7037c1858c370a421a7206fc4c302a60c3a047c0df098613bc047848f0746054e1b782e4811f037c0478123898605e41d484ed06a2304c05b851f0a4203ee144824f0515023e261817909da047426283a9089e02dc04785290a56117c0c381290226065c04d85f1066201e2047c08f0a5a0df41c080fb097205940898197013601e207dc3f1025102de24080b681bf0a5462281d10a3e14842a98209051e02bc04782e7016e074429185530a42147c622808f04120a3c01f85ff024604842668165032a08040e58295015e0b9c01985f101be1bd438d87030d96) (ReplayFast.packedGroup 6 0x1c2a010c7010e4a090439984f3046a0bfc38c854d04be1cf415d8465054e2f9a00ac007004e005c39c85050a160004392870706c613540018383007209043998307060608d418483d30e320b0402280350e02097c21e803f069a0fe41fe846508da11bc306860f0e7a155c264854d031a008429284550029008612082e9094a129c151824b048609f413f82250e560abc08c8b05147e2b4c0298020806b000400387250e0e0d8c01380390006090411a87190582011418387330706005c39c80470e7a1054395822908b6010c2f780350a4213341808c2b03f5011e2a68592808b001c0018241046a1c6400b87390e660f4c181838308c6120c2a1853f007e1c0415a828508ae0a2401e84d90a5a0e041ee81cb0d4215fc37986b1031a02ac26d81c90d9100fe12f843d0c620d3201ec229050900e61c18007004e005c39c870700021c940018039007a118c23e873d016614141b184d5045e08fc2b6870b0e020c5c15383b10c32186c30e85f90c6610c42a38563081e070c24c8221085605241e2845d0d9100f61c185050e4a0d8c26a803d0e7a02cc11f856d0e161c0418b82a7076218642fc8431081e08840a983c50de611740eb86c8807b15342df84550486129201cc0070e56001c01380170e720f441c1850500021c9438384d5000608bc11f870b062e0afc0a986f309d2063c1c34017800e005c09f872b0e7a1054399803788fe0a0a013c001000e1c94383836309aa000c3a08503004e143400b872b006e0e0c05783a10a5214b41ba837302820bd414786a10e021ccc2668463088e137c61585390de609943374037806e00e401e84cd09820f6c120806f012608040e6403d8e4a1d0401b87190712005c395870705921ab4041873d05761c0411682a7044a2f6201cc4cb05a208fc1644037843605e429484cb05e9009e003874100021c940018027006e0e0c1c5882a806f001c39c80030002009c10d83730e0210f41ba86a10e4a1d04281870706c6135401b82bf0e1608fc39985ab0cde077421840378a1e1c943a085030e0e0d8c26a822f0e0210f401b80af074614b411f873309be0f4c23585ab0cde18cc3258431085606340dd81a8806f140c1b184d502f20c9417384cf059e1a842968c2b0e161bcc18b84e103b2180417c40278e721c943a0870709aa1c641d08389058200dc24280270e02300c12f8b1f155600e406086f303ca1a82013c7070712140c26a8457004e1a8401e81530de602ac0ec8b1f08420c4201ec6a116162a4405580bf0de62b04061807a806f1c1c38c82c10e4a1d041c483a10a060d8c26a81530de600dc05586a100721c04013843708ae117c22d873d0d921cac233813503ae04ea01ccc0304be06f45cb40278702009a01bcb0b1646109458f4035858213540e9852d18061c04013c28904860a2a003c003000e13f412040238a42148c2f8400f8a3e148c0b3400d820e061a003c4ed0cc2000c000823f000e00341a38249048a0a1419e80f1066213b4068807906aa07441d1851f0a46154417381410412065c0ce84cd0816045c08f8161006a19f40ff80bb03f207cc02b400d89da193c34140078186000c003852309ae0cf4341400783960d541004001800600040658659048100060038001001a1b24013815303b60a7438080370f0a1ce421e86f3026a008c38c825f0072104c00785b3070611543858293009e1caa01cc6f30e8207fc0f88b82804702e4062836f00460b9c38387410e160e0c26a81f10b05009e000829d0e02009c01bc36906be00da013c001000e11f400686c903b6118c14e87010f0a1ce4001823f0e8210f4282870b09c2009c38c83a504be0b1c1c68a031805009e05c836f05ce1c1c1c184d50c3d0036000829d0e02001c3c28739087a14142aa800308b2003c3a0802708c6003428780b906de008c17282e70e0e1c2c25e838309aa0da4270852f0a72074c335400d8e320d7c12f800d0b861bca013c00108b200962aa858e801f155423e858e801b07542318405001a1cac2698418801b1ebc35840018e7a02cc0038003001a106c00b814105061cac229845108c6101c23f84d30d921c0400087410a06061c100817f03b607cc29d8a930cde09e4218400d800e000c007870b011213a439c873d016600943a084850402119c0f98aed0a762f245c589f1163619bc213868f001a0ce438c8bcf06de0b9417584cf03020734379402589d21cf4278854f018a1c64163868b0602101c01281ef0de6078c0e586c9030e14ac0bf839502dd009639e80b3004a1b240c3817f03b62b7c5be8b0d173e2d644e581b3084e0a1a012c1e30de600941b0835f06ba1a843808707044e0112012c1d5031e141436e810d0e56134c323400f800e08fc00140078006090439980230e32139c003873d0166105439580170e72120c1e984650b6600363a08507040207cc29d8bc9171627c458d866f0ce20d141a584310aae06040e9818d0351001e001824100461c64283829d05721c041af86b1000a1b241528007002e04fc226828f0e561d0423184d30ca1001e14e87010572008c38c87330e72097c00680070e82080424481f308d62f22003c323000e0e6402a837b007a08b404380ec801b008c38c829d0e021ce412f873307a60ae400282a50aaa139c28384550f4a167c231801b000e015421481fb0e0e)) (q (ReplayFast.packedGroup 6 0x35a06dc45f01b5006e0fd801a8427084c1ef83e302d10956228863a82af055c249415f8156057a125c45f02cd055e0ab862a845f0754117424986de0e5c26582e0848b0afc0a9423983b206ca11bc4cf097505d623281748373042c0dc423397aa2d9c1ff8bc283ef07dc574413383e604ca109c3e1042506860ea81a0846307dc573401786ee005a117c4d304c5088e29482f4843f10dc17a858a81c708ac1988c370a3e148407140618982130c1988060842f2f545e384251711055e28c81568407116c23941ff89a6135446341f783ee0bdc1778bbc83ef2efc1788bcc80b7076402d41f183de22520f6c2b904a907962818509112d078e48088db062e23320e6c1e7020e06720a4c58706d60da43dc413b9226246420a890c818f052409d408b818e0d9c04541cb85da0bbc57141c9839222c4225883a83931124223882e838b105c41d843f1211070e221842e81a30ccc06841c189ce110419b41bd81560682084c52d0a560a2205ac5cd0c16071c25b855a80b70b040558509016a016c1d58108837711fc37341b783f21a820d9c36b01560b04130875e835b03b41e641a981da0f1a0d0c1ef0ebd066e1b187a0831313543f24185888221320c1c2cf009906063ba80e70e9505f60fa83c082f3171c47c4175888a189202fc4f500bd05ce270859a82af10fc0ab416f888212520b4c4d505e5058622384f881c30de40704029805214f2001c509000503c603a809081830f3c06084150ade03c208ac38b0229057e2e5875e82b3090412d41558aa20f620a9c4d500b502561bc809482a308fc27a85fe82930524488846b122905262338469121d04ee489891908ca245a09cc65f032904de055875e82670c5c1d941318106132c02640c1862e0302096c49d093614ba091c3cf09ca1072090c2cd0099035e26a80d6823307ec17e410f826a0362084c1d9011612b202fc32900bd03f62e3890281f70ab415784cd0a56066a078c22507cd037e3bb8761062e1d9a048c3210121036e26e86f881b310e430140d1844e1da2066c22101fe05c2060c2bf044a0da416c40bb8ef20dac1b388c4816f181c30288c4816b141c26a8310816711740848472816307cc33440af893e061a03ec07d0141021e2828086815b07cc34c40878a0e142443c407f8962241203dc713063101ce1b183670f1101a60f7886c80cf07bc439405d86d60db444e4057821618442b4404b80ee012a006c12d001a04aa027c2290ee1012e0f4837f01a5011604982d6808701c4069403f8066061c097403d83aa063c0f782228073077434b81d70d2900d60fd838e804f11641064021826a00ec5478a7904be02ac3774017865a02a2003c37b01290016113828a8007075429b4001800e1a3c00080070e4a001405c87190a0e0d6c01a8701004e0dfc35080170e7210f412f80030e160e741c28bf514062aac58f8515018210ca001c003000e005c39c80210486001416582a90db9005e0028333004e14b429480b90002000c00b814105ea0e8412084cd0cca306a010c0050666001c013837f0d4214b42908529006a1c04000872501721c641ad8507087a097c0108039044208ac39584d307a200f42148463094a1cf415383bb163a0304553403d887a18d431c854509f605c414080ff0076059c364403981721c6439280b10e160e741c28bd717ca09ec5554021800a001c0104027800600040038005006a009c38080b90e321c94199803907060e141c4870b0e8213cc1658091002e01bc138873904be06b459c83ab17c500e60038005007a000c0008035004e1c0405c87190a0e1c9401c873d0166010c01f825f0e82005c39c4039807a1c9405c871906b6011439c813f00721d02022c04b0e4a02e438c835b007e01142a6874080970ccc269872b0dba01d4056404581721c6412f843d066600f4283842f0866300c25f84fb057a12d4161829908521a8411084630502129401d84590d91010e05c82a717ca27fc1ce83bb04420c7201fc03d0e4a02e438c835b0a0e14c41d080390e7a02cc1538aad1642282462080e5017a1a8403980cc807302e438c80390e5608ac2df831d048100f60e986dd018601d437980d303b21a8201cc44709a6141c218842f0cde182401c87390f0a1134399828f09be02d201cc2930b561c2c11f8732806b001400a837d000e000c013c24304920aac010c0750db900561138284800b001c00080030e0e009c00b80150042001438c837305cd001600380010e4a1c1c1b18035007213cc00380170e7214140008725000600f411f872b0e661054358873d000a153422b86c90a220bf414481db0b7205f40f683810bae17243504039806a0a141108001000e1c941b18003045e1c2c18b838509d2190a01ac007002e1ce428280010e4a0d8c26a800305460ad412480350e7a1c2c0598317070a01a41d88b9b0c32054c21881bd0de500d62798017000e000c11f82b50e661cf4241841505fe1cac290804280431ce428284d5045e1c0421e802108c600d41208733046a0f4c38c82c104be10a431a84f70a92139c1fa81a1080500d6380843d0a0a1c941b184130e7a0aec15380350e3208d40bc832505ce1c2c15e84cf0d4214a4296831718561bcc0ec8213044208941e2872a80431c04392802108260fbc39e82bb0a420a9c1738719006b097c5f2823f070a) (q (ReplayFast.packedGroup 6 0x1f5c444826311d1035e269841f0a8a0fb40a184b0819f003c0198569001b0134007801900de07f426e800d068e11840568033019e09741de866c80df0cbc037400d801e0064026806f006608b412c828302da0032055c1a1117a02ac3e2406f80ea08da026c00f067200660078019005300cc19e84fd005100ee0b5830280330c2401c801901fe042c0ff803b009a185c05d80ad00a6105c20f85450512035c0d9404d8076003c0fe8083099613041ed804d0002024c1d0811d00de03f40da40e9818e14ec48940d78002124a04dc8cb116a0a0446c408b81fa0e7c5c3857b0cf1014e4428909031e0c3a01dc019061216240078033021607fc01c81e5039210bc5fd803b06521c94379874102fa1c2a01dc0ef0cd9007e281850912a21eb4434803b104d0066184803903fa003c0ca818d099a022c019801f0d3e04ac0ff811d0f0a185c05d80ad038e006415a82890b4e06cc0b6830c80330654019812b025e0474266869f098a067403581c904ba127c2048019047e09da00fc00f01160c2401c81fd013602ec05681d703ca04340ff85d9086219bc0ca818d038e00cc266819d00d6006400f815104ed007e0638481169e2e2c5508679029e14d441e401996962a6c52b8b8501ae054c00c805301ee0854162801e813702b418480bb001e04340ff8195099a133c01c81fd0106088c180809b073e03f43268a9d108a22e401d87de813704341168195099a0adc164408b832a13340c6800f033a01ac1848039062a026c04c832901161a7c09581ff023a1e1430b80bb015a071c05e82bf02a6105c44288fb121a20ec1a98908817b21c437b8832811713340c684cf007204340ff80bb015a079404582890106176418381c6811702b408881e5017607fc01c81fd060210c421a866f0a36022c05e8223038e054c25982bf01d2237205ec0fd073e2a743268b33017a1f7a111c22305c90c3e44281af1075071e18788308117071c440808b0f550c360008216861307f40078075032e133c26282e3036f02b40db42e3866a0b8c2908c36836f03bc0db42c1832e1334267822305c5003e0078279889e1a3a0d2c10b034907d63c0877d0ede1dea0d4c4310cde0b9405881fd0351076626682f4835303cc1cf8663166615ec3ac417783ea0b0420a827881db03cc076400f818607f400780f300f20c22088c8cd1202236c082891881db134c0ec898a802f110c22088b0801f030c0078111020e07f400080ed002e02c4340818702972e245d2814b153d0446061830a811b03cc0fe80b10619003e0ca84cf098a0c44088817706ee023405c800f01da06a41e683a5048603aa088c195099a1314267817706ee02340768017030e04bc09482470222047428f81410bfd0c46196817782ee0c2e05c830a861f232c0d7886a80d307cc034430d83f21d3209cc553027108de11b819686171a2434886850cfa02d43434309816207e433e42858b7a1d740c780b10eae1d743bd877f09a606ba133c4d307d106060fe80f301622cd43ac818103b2099c14243078b62054a11cc239118d0aa6283850910f903a6074864d11fe0e2c46c428986e6086a13bc7070e4a0c5c385405d84ee0a2402e8267055104564198835108a13a408a4303890e0a3a0dacbd115ea06d45bc430186021114221844110510c061808839089622ba180c447089220b2163c6e1082a1f6448988eb058e222a0bcc4450892242a07ec5c701fa05e41c288dc83af210c48a8895120223341a989188367245c0eb856103650bfe243826e834b115433b414d829a06ac0d28ae6829b05345b041b38fb6232c44881b311e108f63a6823d0eb90bf609a883085f30dac1ae87ca84731f54442823911c90bde03c819c815303b405442f38986196a178c07501a1034e0f480d285db0df407842eb81560682086c10b006604bc086818684d71534285826a809f042c02741df88aa30220b5c5290d35007e00f816a8247134c091416186d205820ecc5790e89075e0ec81df03ae1ea20ecc82303b21e62174c1db03aa207a173c1db03aa208a0f5c107039a07ac03c42df88be083216cc4cf0cb50b5e01985d1053a08b202fc103099e024c02f42d18a9e0e5c08c42cf83f60c02165c093014500561598014800b0df400242af83aa07743d342a5854e212a14bc2970f2e075c3ce427984f20d8c1b587ce84f323041b387c080bb0abc02e827885130a2415242c783b2098a160c2c10f860d9c46142c186c60dac3e842bd890616ca152c89f06da1f0a12ec22d04b909de15282770f7d0abe02e87c0855b0ccc333406980d20da40f7886885530aa43e383690f750aa61b5836d11450a961b583690f65029e0198075066603bc05340c980ea0322001c0e700050a5e0ef81d910310a1e611817083eb149c0fa88be80e70a1c03987f8852b042c1034293869e065a101c10b04050a261b583690f6d0a1e1b583630f19035603880d48337066c3cf836710a10a163a380e70ee50a0615f85ae84ff0ae419c827d8482169a13cc3690f6909de1b6889a84eb039c3c542138e1a19ba0cdc36b0335083e1b582bf042507d6293836b0f9902d60ec81f5041e0e2405580b50cdd09ae22b841084cb0e24245426381560d8421785cb0af9036e1bc80da81ab0dec06a405183d20142130c4830601092e25480ee83d707ac125425f862a) (ReplayFast.packedGroup 6 0x16240e981fd003e10c433782b70436022a012c00903d2004401481e10159004e04980ef013d004600680090a5a14ac017801300920042009c10b0d3e13340cc4011802608b40178011001a0024296828d004a18842d680f9098a066401d8253001a002429681e903ce0044146802503c2188401780f9098a066401d81df089e07f401880b101da13042c4852b03a615ac24f826f00ca1d1c3a7874303621d22032c1fd01e607e201dc5230a5609042574025801a00bc00481e903c214b401280a90119009600481e903c207f40f38011005e0034056852b0a4600940df82b9064602141208257078600045b281ab15d5009605681fd0076093412984af004900ee056800101e607f45638b3514b2160458c4031801a174c017800903c207f40f4852d055602b4350824b03f100be00481e900f2004e004800d03d214b4009800903d207841854025800201ba008c00d001207840f381e90a4614ac61c8011005e00ec01284630efe1d5c3a687830ec210fc26a836b047900be00481e903c207f40178523187206da017c01102d20022008c0090a4630e400681e103ce07a429685df0f0a004c00882270509004e19680a880230024291852d03c2079c00687850bbe30e40f4828d0509003600481e103fa003401980310122113c00981110902031c0568a5b15922c6c0088065005e159c62e806d017e2a82009c009001a02442278033006207840fe852b03260c0c24080c7015a296c5a78aa10026053c5c540918012074c0f081e903ce00c4296800d0066014c014810d03fe052c2ec80c701ad014e03a8091055900c60068033001207840f38031067200fc0c982ca806300242918c39001a043407e822103ce07a40f081d3014e07fc0a080ff025e0a6c2ec81d7015a02ec21880530bae23fc3ed884101ce0842006c0fd001207a429685230062113c09c812b01fe042c006412b825615a209cc0090062113c09c412b84a2093c0d6403181fa00240f381e903c214b4291852b03a604ac018823b1872074460984c3098a130419882ff016204ec0cc80ff02a504ee2918c131872064c0b1412b801207840fe81e703d2074c09d8151025612042ec80c7015a27c406b412b827600240f081b90162056c095416983d201e20b1c2510ad1056e00481e900f2054600481e901fa07840f382270456054414240fd801207840f381e90a5a148c29581d3181203f4227823b187200a40e88c1309860cc4088814101fe02c40a9c1fd01da17540c08177053606a20a0c00901fa148c609833103a213140f4802900f20662088c0fd0012148c0e884c1187214ac17f40fd801207840f3815101f9035e056829b01760444218843501ae19bc28d81a3028104ae09580ff03e904ae004852b02550546004813b029714ac1814141908a245c25088968277002409cc1e703c203f4097c0090a560502095c199099a0bfa08ac885026a20ea029c29b050e014a074c0e910cd044646582e9119e23240d88830801b07d40f9878280130024006821904f104060ea875c81fb121407e4009818600340fe80090002010c2948521051e0404609833d0162085c3464101800207f439c80ad042d03f60fe87390d921bcc3a0873d015a058a07bc1d5104903a641784a11169035e445883d121e244c1a988fc819f232c17e886a815f0ff41fd8b5c80df2e2405782a10ea9005e00b806f121502be54f8bcb04f62ee2004c00d001201061c080428013003400481fd012605b402185290a420dd41068041091230e439c87190e021b2413986f28083010c1ba83a10a52082404987850082090460d8329064e1a3a021c0430be1008e289841700a5002600680090702003402185f100190026057800901f21304276804109110026057800d019e02bc0fe80090046003205ec1ef1105008e05e802301ae130c0e8851f05ea1212011c4c10045035e26e84d109da0ea424140bd898a008e01181d0815f00343478071008a00343478103099a1ef406b8041015a0a6c14a81fd043e081c07f818d062a00cc199832903fe0d9402981c7017a13a415f80af044201a40b483d105cd02be12b82a3015e0454000814a81af1a3c074803301ad03a6006868f052a00cc19981a681af0aec12d40cf82061314327406783e6019a006c0c300190136281861e801f11740b3400d801e003438284c50c9e0132037c441088e22da009c013005e159c238810101ee2e2a026c1fd001a041c037815b009901be006801988a60832006c00d034a003400c829d001a003c00c806f00660ce415c825c80a702b40294069883e15dc04d403b889a11e4012400d801e006403781fd001a0c1401d80310216080c06380ad00d2065424089f1031a1ce437981af0d9100ee0078019001a0c14037803b089e175414d803903fe031c0568069086219bc07481a3108a04ec134891880770064007815d001a00ec0fe804d815a0132034c70706d61a8202ec2f9117a0d843e2404d80021ce4242821680770f6c041400d801e043400c800f02ba1cac180800f003201bc01c804d001a017401d844f0536134c06380ad083e10bc2a28bfb01d2068c48b88cf02760efc45c405d80d2017407f8139029100ee0068301001e0064037803903fa113c06780ff015a007c06b803b0591035e269841f0a8a035c1638c2d0276233411283eb079e)))) (q (q (ReplayFast.packedGroup 6 0x1e0201dc00100060e040694039817a09b4063402b800600ec000402783d2010a012c04b0007002400180270002000c2a6803909e6006c01282b500660ca412d80ef023217040524025804a00ac03c40258072006c012868e807300e4001800100d201dc01580bb008e04fc1b98083010a01ac02782b500660a340e2805502b2088412f4055838a07fc04180bb10d6033c047404780ee00ac0018001010a01ac027804703fe015423d841700b5021603b801300d101de034827f000501a6034802b067e000c2a680010a220ad40ac812502120bda034c003053a0002015c00300560002001c00105be000a02dc06d055202ec20f8435015210ca02ac8e511aa01a41c288fa80a70aa4047404980ba1a8438386f30e32016c3924003800600040c180390d1e000400182ed003602ec086801103fe012407f86f303f61b240c381ef028d01261548423086a131c28d8086805f1c2c38382770489000e03b80ff00aa014c0008003013e02ec0248085005e02441b587d50fba1e6c04585590fb5024641888c7119a232c0bf841502ad02163d5836b10d5000e03b80ff000201540298091016202540ff80110072108c26380bf086a146c04280c100061f7448888db03c6050c272818f041d000e0bd87d9107a23f40f7817f00050306098803c817f222c442817b112902c602a809f81921a3a048c0c500a901de02a80770d1e000417880c5017501de347807700d60004178805500a6031404880958a121bca048c1ff002200e4211841f086a158c2fd851d0a3603cc058809f010a024446d813d1201024604a88fd082a024204ac0e7027a20cc0f78210812323f441a8175026223fa042c131005101de347807700250156029801100720aa402a81ff00ba02442118435012a131c28d80ff010902a62fd85150a36027c05480b18f8a1f2409e87d2815302a417588d1027a2382054c8bb117a0f24462409f90d621c409e888081230aa448888db112a2334485808d057e024204ac0d90d1d021e046808581da0214043408d8fba22540f8813711e902160bd80850115021e076808702861f52034c0690471021e0768143010b221417588e480ef00041bc819d0a560ac202ac68f05e20002029c10d0d1d0116154841f086a17ec28d8029004716c416e401f809e0002007c083088a135421784bf048a235c438810f11b10006061800906aa007c0008705020e014401380450106003c0118365013d008e04184cf0cb6008a000c355003e0004347807100660ca4165400180aa042c07f8053008a020c00685eb003e01dc0818071099e0b0c019836503fe199c01e8315000101de0228083001a17ac00f877b09a6012c1b280df01ad015600f82070d1d014e26e801f03d2001c02280530216118402a8077003601ac07f8097010a0c54116824103d902162f58657012a16c416d85fd0bee131c2e580bd011a03a202ac37b01a5014e00f854f06f6142c0f484dd032a131408e8053025204b41674053808a007c0f481950a9e1314042404580120d5400f804500e21a3a022c01f03d2065c069852903b1008e32b809e803f030c004801f00ae008c0138355008a008c00f8053001e0af42c48087013d014e0f381070722188c34740458032008e00f8235004604fc05f402386aa011401185bd0106014c04f8053003e04342798079021606642b480fb099e094412380ea80a7011400f8371004101160228355003e06e4011858900ae02c2022c01f00a60e443474023803e0af400f8055019605240dc80c50161007e1aa80a9003e041c011401f8152011403a80c1029203c401980f503fe00f407b80ff04ee17ac01c8149010610bc00f85cb01d2058401440f7804602a207ac10b0ad103c606080c5004103061aa80a9008a01d40a480f1018a04fc0dc80750182142404f40c1911621c44338885112a2204060886a81e72354463813d11f503c6054804500ea052415481b9027e027a076c88b0fb206f447540d980660474148812680ff0aa4458888512161f54472806902be070a034c1ef11090006034807f079e000413340c79212242c48280c701b1035e034842f0b9603a41128028807b2424442803d1075031e08a8908811b089404640bf86aa008205ec909110a128441d40b18552027e38387330de61c04395809f0e79011602280a9002700cc00940458152011419c80a880431ce435086f30d921c04010871881530d54347408f80da023c217409f844a08ba04dc4d50ec1025e1cb854f05e6046204ac2a9117a22ec46488c710d600a432a8091831e146c091408d87d605c41e7890e81171f6420a87d4810b07ec13040838a121414448406d83ba07543d5403b83d2137401d806c80df00dc004406d83d20102032c3db08fe13c413781fb0bd9015e1cd84f301ea148408c405380ea0c84078852d0581012612480828077114404a403183e602f2007c10b03ce003a017c8c906d61f6200fc149003e026a014c8cb10621284435401f83ba1f6a008c1791086110441d400d83b603da004c00d002200cc02b80090a5a00440198053001a0b5c004852d001a14ac0248009002200cc00f81e903c2008c0c98012804b03bc04b4023806615a200fc00903c2079c006801100661e140f480290a5a014c01281ff004608b40088033001a00240f381e10f0a07a4014852d00a6) (ReplayFast.packedGroup 6 0x16b428b8009076a161426982a510bd002e1aa80068003001c27e85a90112001c000867f0016177408d400b800e000433f802f008600b4003800b01ca010c000867f004e00bc01d802b062a0284035807102aa1774007804b101a204c234848715d9002e0038001005e19fc021800b0042065c2628023005b0cf457340238a66001a005c007009a010c0178acd000219fc013803b0056026400583a315d200b40118806805b001c015838b02aa17740078487005a0122026c0070086000433f803b0056204c0aa85dd001e121c406802d88d20eb2010c043005e2b34000867f007600ac291852d07462ba4010802d000e026461b84c3002100b6003803b005e010c0158acd07462ba4010852d000219fc026809d005a0042026c007000219fc19e80a280970004025804d020a09d2026c0e70f11012e015800101ce1e52021c0070086000433f833d0299010e0038001007619fc0d5802f00560e8c03d82ef100e05542ee800f090e01242348b66805f00ac0008629005d00ee2278006804300ac000803b0042200201dc001070a0e3401d40418086001a01fc00d000d00d61a38007800e1b7200cc2210031007601a801d0d6100d600e80010db9002e000800a80330c5c00c400f8002003a00cc363003100c618b803e804b02e401a4015859a00d2008c2e1006900160fe801100ce00c440d838508e9000e00183310c7e0f2a001c003002a01040128121006a018c0688075000a10dc22d845f0b8a0a5c2b885070866145436a87a3108e0f2442c4025844e0df40128299099e0a2c2958c2a806b1aac00086d2802300d4024801104650126401800110ad00460578010808f08a42f784c1188901160ae8012808714846094027866a009c03a84c3098a0a4a020c5e9000500ee36a802b102500e6015805880531fbc007c751102a00a4407833d0b6a205c27e880500721fec02583570192003c3c8403983e604cc082803b05f500a63a8815d1029009e19a8038804b0cc41998002803b0c7c2ed400380061d6a005c027022e002c03880810299002e0138117004a00a4017800b14ae00740a6400b804e045c0128029005e2d8400580430409002e0138117001609c40a6400b804e0094014802f00822a6c0c58145043a002a020c029004e045c0a680410b2a0222021c27103562b9a020c027004a1e4c056821c80530644013c201004b16d435840138026009c1b1885300260092013c01300820d64013885c804b0004014401380260d641aa821a8027004c00080248083066c0008072806b00d4118403f871615cc0b9403d86820e7a01dc06b01ca01f201cc07505c600b626784c3005a065a01bc3350c7e192201ac1cb03ed00be0f98692805b148c61b402b86aa001a014c81106c61ff2012c0250ff20d74404402586b60d8c3fb4023862e1ffa010c389100d007e08f8164802f134c22080168037140c2cb4019842605ca00bc4e508d20e2c02640138b4618dc4284011978210045b2400f901602d43f940098012217c221884a801b01840714009888e0612003c0010d61000e3a98001818600040068009000e015c34780070002017c34780090002004c0358075002200d400780b303fe00640018048801f00040048011006a1a3c009807500d6003c2ec870709aa0122007c00f0011004e34780130023002400d80078002001c006cc390a960022003c009001a001c00881e906ea010a008c01f0002001c03680bb00220734059806b006a06ec0418003005d00460008035003e001c05d806d002e020c2ec8011000e004c347400d801a0022008c06b005d003634782a9000e000401a801f016e00440f487bd00de0a54038800d0bb207fc21a803d0a3600a42d880330cce0c542d7804101d1004600f8007000200d400881cd016601ac0ff805b086e18ec0014011800e007c00080350d1e005c2ec801103fe016c035801280230044000401f80961a3c00380a6802f0194000401184060082007c0370001001e00480c5001e07a406a800f0096001c3b0835d0ed9001e00080070406003c02581ff0012142c2a780db04aa020c0068035002200f43b0877f0b620f443ae84350a3612840c7858d1065003e00380010012142c2a780db0406005c0628035001a07fc00882550106017421a851b011a107c2a2803d001e00a42d8801f00460acc32e80cd007d008e3ed82eb11e1007e041854f112220941e8817f033e0394070400f89e20b4402e800f0ead005e00a8006801f1dfc3ae813500a5001e0008009006a001c0838705039a02cc0c6806b002e06ec00780c50f7a01440ff877b0202195c041842f086613fc3bf83d10ec216c401183f3044a13a4452400f801200040038705039a01ac16c800f00da00d4059814903fe007c1548017086a146c01280b303fe10cc27f802d00450096055886a803f0abc03f400f800e073403a868e800f0004004803509ba003403285eb018a003c0f4800708c2042c14a861500960674110865700d6026c022400f800200240328020800300041aa80088003030c000400381ba10ec14f400180120004001826b0056003c1c081e9057a010a007c009004a000c000800f0f7a07aa007c02b0002000c1358025007601c400f87610eba00e4035800d0106011c04b878101be1d5c00783630eed011e3b085b10eda0d743be818f0382)) (q (ReplayFast.packedGroup 4 0x1fa42fa8029054e1f8c00180070026005c3f5400b804e000400280350fda00ac3f3800d005211a400587eb0882105401187e902e619cc2b184970022004c1ad802480231fb410580168017000401580050fce003401f845d0016008c3f284c10fd2006416a400f800200ac00287e7007e008c3f283170fd10036002803900190016007800b09860074290802b004600e400283a30021001601a802b00660054002824307a90016016802f004e00e401a801d0a3e002c26082f50902148c0b3801f005600e4011803d006a024c002402f8072002c262802d0636073c0fe402d804e061c0178001005a044a017c3af001d00b600580270046130400085a5057600543414007808e001a015c5db000d009e2d6800680470d440034021867a001a00ecc13000d002e62280068013008400e800b001e00043f887e5001200dc003400980121e1a00ec007001e0b4c02280070016003c00080210fe205542ee80290fda11a4011801d0fcd008e19580068043003c00ac015000d0076018815d0fd1005600a833d0bba09f200ac4fd000d003e0008682801b00043f840098012000401d86d480130004003833100060034004836709c607cc0ee8041003a215442484d3088e16141328383002a0042004c00706ce039c27181f303ba173c1c586750002) (q (ReplayFast.packedGroup 1 0x2c015800d000a00043f387e10fda1fa42fa8029088a0e2c0b787eb007e003c00981890035000e01a8023004e0024005802b001a001400087e70fda) (ReplayFast.packedGroup 0 0x30002008434140038046009c01a80030546))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20537 : (runProg 6 (evenMask 217) (s20537,get4 s20537 0) p20537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h64 h69 h91 h96 h100 h116
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u32 (R u28 (R u27 Z1395 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1399 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1400 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1401 27) 28) 32)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s20537 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5158 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R Z6656 u101 101),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96)⟩,Z2632,Z3716⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),(R Z5570 u60 60),(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91)⟩,⟨Z1949,(R (R Z6934 u70 70) u85 85),Z1949,Z1949⟩,(R Z2872 u103 103),(R u69 (R Z3984 u12 12) 69)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5850 u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2224,(R (R Z7314 u77 77) u101 101),Z2224,Z2224⟩,Z3124,(R u69 (R Z4548 u60 60) 69)⟩,⟨⟨(R Z1205 u20 20),(R Z6276 u77 77),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2394 126),(R Z7653 u85 85),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3386,(R (R Z4901 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5227,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1712,Z6755,Z1712,Z1712⟩,Z2729,Z3763⟩,⟨⟨(R Z595 u92 92),(R Z5715 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u7 Z1997 7),(R Z7008 u70 70),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2920,(R u69 (R Z4116 u60 60) 69)⟩,⟨⟨Z999,(R Z5930 u101 101),Z999,Z999⟩,⟨Z2272,(R Z7389 u77 77),Z2272,Z2272⟩,(R u126 Z3202 126),(R u69 Z4660 69)⟩,⟨⟨(R u28 (R u27 Z1343 27) 28),Z6424,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R (R Z2451 u79 79) u103 103),Z7701,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3469,(R Z4945 u26 26)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5308 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6813,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u62 Z2783 62),Z3825⟩,⟨⟨Z660,Z5769,Z660,Z660⟩,⟨(R u57 Z2089 57),(R Z7115 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121),(R u69 Z4232 69)⟩,⟨⟨(R Z1048 u5 5),Z6020,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z2295,(R Z7503 u85 85),Z2295,Z2295⟩,Z3254,(R u69 (R Z4732 u60 60) 69)⟩,⟨⟨Z1461,(R (R Z6472 u85 85) u101 101),Z1461,Z1461⟩,⟨Z2500,(R Z7780 u116 116),Z2500,Z2500⟩,Z3524,Z5016⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5406 u26 26) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1885,Z6866,Z1885,Z1885⟩,Z2821,Z3875⟩,⟨⟨(R u7 Z722 7),(R Z5821 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2183,(R Z7242 u101 101),Z2183,Z2183⟩,(R u57 Z3030 57),(R u69 Z4380 69)⟩,⟨⟨(R Z1124 u85 85),Z6133,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u62 Z2358 62),Z7601,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3326,(R (R Z4866 u12 12) u60 60)⟩,⟨⟨(R u126 Z1533 126),Z6576,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2563,Z7831,Z2563,Z2563⟩,Z3644,(R (R Z5057 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5165 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z1614 32),Z6677,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2660 u116 116),Z3733⟩,⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),Z5578,(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91)⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R Z6953 u70 70) u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,(R (R Z2877 u87 87) u103 103),(R u69 (R Z4024 u12 12) 69)⟩,⟨⟨Z903,(R Z5858 u60 60),Z903,Z903⟩,⟨Z2233,(R (R (R Z7337 u77 77) u85 85) u101 101),Z2233,Z2233⟩,(R u62 (R u57 Z3131 57) 62),(R u69 Z4604 69)⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z6308,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2404,(R (R Z7658 u85 85) u116 116),Z2404,Z2404⟩,Z3413,(R Z4911 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5262,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u100 Z1750 100),(R Z6770 u77 77),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2740,Z3782⟩,⟨⟨Z602,Z5731,Z602,Z602⟩,⟨(R Z2052 u36 36),(R (R Z7023 u70 70) u101 101),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2927 u116 116),(R u69 (R Z4156 u20 20) 69)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5972,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2277 100),(R (R Z7428 u85 85) u101 101),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3207 126),(R u69 Z4684 69)⟩,⟨⟨(R u28 (R u27 Z1348 27) 28),(R Z6428 u101 101),(R u28 (R u27 Z1348 27) 28),(R u28 (R u27 Z1348 27) 28)⟩,⟨Z2459,(R Z7712 u101 101),Z2459,Z2459⟩,Z3489,Z4975⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5364 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u100 Z1849 100),(R Z6820 u85 85),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u62 Z2790 62),Z3833⟩,⟨⟨Z690,(R Z5781 u60 60),Z690,Z690⟩,⟨(R u57 Z2100 57),Z7144,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2960 121),(R u69 (R Z4248 u60 60) 69)⟩,⟨⟨Z1078,(R Z6044 u70 70),Z1078,Z1078⟩,⟨Z2310,(R Z7533 u101 101),Z2310,Z2310⟩,Z3260,(R Z4747 u12 12)⟩,⟨⟨Z1472,(R Z6492 u85 85),Z1472,Z1472⟩,⟨Z2504,(R Z7786 u101 101),Z2504,Z2504⟩,Z3550,(R Z5027 u60 60)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5541,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1895 u5 5),(R Z6871 u101 101),(R Z1895 u5 5),(R Z1895 u5 5)⟩,Z2830,Z3879⟩,⟨⟨(R Z780 u12 12),Z5829,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2189,Z7262,Z2189,Z2189⟩,(R u57 (R u27 Z3034 27) 57),(R u69 Z4396 69)⟩,⟨⟨(R u7 Z1132 7),Z6200,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2365 62),(R Z7606 u101 101),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3353,(R Z4875 u12 12)⟩,⟨⟨(R u126 Z1545 126),Z6584,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2582,(R Z7837 u101 101),Z2582,Z2582⟩,Z3663,(R (R Z5081 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5176 u20 20) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6712 u116 116),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2664 u116 116),Z3739⟩,⟨⟨Z577,(R Z5582 u60 60),Z577,Z577⟩,⟨(R u7 Z1984 7),(R (R Z6979 u70 70) u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2888,(R u69 (R Z4048 u12 12) 69)⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z5866 u60 60),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z2239,(R Z7363 u77 77),Z2239,Z2239⟩,(R u126 (R u121 Z3157 121) 126),(R u69 Z4632 69)⟩,⟨⟨(R u121 Z1268 121),(R Z6328 u101 101),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2425,(R Z7672 u85 85),Z2425,Z2425⟩,Z3425,(R Z4918 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5275 u60 60),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1777,(R Z6787 u101 101),Z1777,Z1777⟩,(R (R Z2769 u85 85) u101 101),Z3801⟩,⟨⟨(R Z620 u5 5),(R Z5741 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z2056 u36 36),(R (R Z7056 u77 77) u85 85),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z2939 57),(R u69 (R (R Z4184 u20 20) u60 60) 69)⟩,⟨⟨Z1025,Z6001,Z1025,Z1025⟩,⟨(R u100 Z2282 100),Z7457,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3211,(R u69 Z4700 69)⟩,⟨⟨(R u27 Z1352 27),(R Z6452 u85 85),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2475 u64 64),(R (R Z7721 u101 101) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3500,Z5005⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z5375 u26 26),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u100 Z1859 100),(R Z6833 u101 101),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z2806 126),Z3840⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R Z5794 u60 60),(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7209 u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u121 Z2964 121),(R u69 (R Z4280 u26 26) 69)⟩,⟨⟨Z1084,(R Z6067 u70 70),Z1084,Z1084⟩,⟨(R Z2342 u101 101),(R Z7569 u85 85),(R Z2342 u101 101),(R Z2342 u101 101)⟩,(R u126 Z3301 126),(R (R Z4765 u12 12) u20 20)⟩,⟨⟨(R (R Z1499 u77 77) u85 85),(R Z6509 u101 101),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u57 Z2512 57),(R Z7794 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595,Z5039⟩⟩,⟨⟨⟨Z478,(R Z5557 u60 60),Z478,Z478⟩,⟨Z1926,(R Z6892 u70 70),Z1926,Z1926⟩,Z2839,Z3883⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5833 u60 60),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z2198,(R Z7278 u101 101),Z2198,Z2198⟩,(R u121 Z3055 121),(R u69 Z4412 69)⟩,⟨⟨(R u7 Z1141 7),(R Z6236 u77 77),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R Z7619 u101 101),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3372,(R Z4883 u12 12)⟩,⟨⟨(R u32 Z1557 32),Z6597,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R Z2608 u116 116),Z3689,(R (R Z5087 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5194 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z1674 1),(R (R Z6725 u70 70) u101 101),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R Z2692 u20 20) u36 36) u60 60),Z3759⟩,⟨⟨Z585,Z5710,Z585,Z585⟩,⟨(R u7 Z1992 7),(R (R Z7003 u70 70) u101 101),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2902 u64 64),(R u69 Z4092 69)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R Z5872 u60 60),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z7368 u77 77) u116 116),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3197 126),(R u69 (R Z4644 u60 60) 69)⟩,⟨⟨(R Z1338 u92 92),Z6368,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2433,(R (R (R Z7676 u85 85) u101 101) u116 116),Z2433,Z2433⟩,Z3445,Z4933⟩⟩,⟨⟨⟨Z265,Z5300,Z265,Z265⟩,⟨(R Z1788 u36 36),Z6807,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u62 Z2774 62),Z3808⟩,⟨⟨Z652,(R Z5752 u60 60),Z652,Z652⟩,⟨(R u100 Z2073 100),Z7073,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2948 57),(R u69 Z4212 69)⟩,⟨⟨Z1041,(R Z6006 u101 101),Z1041,Z1041⟩,⟨(R u100 Z2286 100),(R Z7474 u101 101),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R Z3232 u64 64),(R u69 (R Z4716 u60 60) 69)⟩,⟨⟨Z1450,(R Z6468 u85 85),Z1450,Z1450⟩,⟨Z2487,(R Z7774 u116 116),Z2487,Z2487⟩,Z3517,(R Z5010 u60 60)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5388 u26 26) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6854 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u126 Z2813 126),Z3866⟩,⟨⟨(R u7 Z713 7),(R Z5812 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2157,Z7226,Z2157,Z2157⟩,(R u126 (R u121 Z2996 121) 126),(R u69 (R Z4300 u26 26) 69)⟩,⟨⟨Z1102,(R (R Z6079 u70 70) u101 101),Z1102,Z1102⟩,⟨Z2348,Z7579,Z2348,Z2348⟩,Z3318,(R (R Z4789 u12 12) u26 26)⟩,⟨⟨(R u62 Z1510 62),Z6524,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2538 121),Z7809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619,(R Z5049 u60 60)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z5562,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1933,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1933,Z1933⟩,Z2852,(R u69 Z3918 69)⟩,⟨⟨(R u1 Z823 1),(R Z5837 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2210,(R Z7298 u77 77),Z2210,Z2210⟩,(R (R Z3119 u92 92) u116 116),(R u69 Z4528 69)⟩,⟨⟨(R u7 Z1148 7),(R Z6257 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2388 126),(R Z7630 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3378,(R Z4888 u12 12)⟩,⟨⟨Z1569,Z6644,Z1569,Z1569⟩,Z2618,Z3708,(R Z5150 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5160 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z6661 u101 101),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,Z2639,Z3719⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z5571,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R Z1971 u101 101),(R Z6937 u70 70),(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R (R Z2874 u87 87) u103 103),(R u69 (R (R Z3988 u12 12) u26 26) 69)⟩,⟨⟨(R Z887 u20 20),(R Z5852 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2226,(R Z7323 u77 77),Z2226,Z2226⟩,(R u62 (R u57 Z3125 57) 62),(R u69 Z4552 69)⟩,⟨⟨Z1221,(R Z6284 u77 77),Z1221,Z1221⟩,⟨Z2401,(R (R Z7654 u85 85) u101 101),Z2401,Z2401⟩,Z3388,(R (R Z4903 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1717,Z6757,Z1717,Z1717⟩,Z2731,Z3775⟩,⟨⟨(R Z596 u92 92),Z5716,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z2030,(R (R Z7010 u70 70) u101 101),Z2030,Z2030⟩,Z2924,(R u69 Z4120 69)⟩,⟨⟨Z1002,Z5942,Z1002,Z1002⟩,⟨(R u100 Z2273 100),(R Z7396 u77 77),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3203 126),(R u69 Z4664 69)⟩,⟨⟨(R u28 (R u27 Z1344 27) 28),(R Z6425 u101 101),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7702,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3470,(R (R Z4950 u26 26) u60 60)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z5310 u60 60),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u100 Z1845 100),Z6814,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 Z2786 62),Z3826⟩,⟨⟨Z661,Z5771,Z661,Z661⟩,⟨(R u57 Z2091 57),(R Z7122 u101 101),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2956 121),(R u69 Z4236 69)⟩,⟨⟨(R Z1049 u5 5),Z6028,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2297,(R (R Z7506 u85 85) u101 101),Z2297,Z2297⟩,Z3257,(R Z4734 u12 12)⟩,⟨⟨Z1464,(R Z6476 u85 85),Z1464,Z1464⟩,⟨Z2501,Z7781,Z2501,Z2501⟩,Z3531,Z5018⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5534,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1888,Z6868,Z1888,Z1888⟩,Z2825,Z3876⟩,⟨⟨(R u7 Z725 7),Z5822,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2185,Z7258,Z2185,Z2185⟩,(R u57 (R u27 Z3031 27) 57),(R u69 Z4388 69)⟩,⟨⟨(R (R Z1125 u70 70) u85 85),(R Z6172 u77 77),(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨(R u62 Z2360 62),Z7602,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3335,(R Z4868 u12 12)⟩,⟨⟨(R u126 Z1535 126),(R Z6577 u101 101),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2572,(R Z7833 u101 101),Z2572,Z2572⟩,Z3645,(R (R Z5077 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5169 u20 20),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6680,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R Z2661 u116 116),Z3735⟩,⟨⟨Z573,(R Z5579 u60 60),Z573,Z573⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z6965 u70 70) u101 101),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,Z2878,(R u69 (R Z4032 u12 12) 69)⟩,⟨⟨Z905,(R Z5860 u60 60),Z905,Z905⟩,⟨Z2235,(R (R Z7340 u77 77) u85 85),Z2235,Z2235⟩,(R u126 (R u121 Z3151 121) 126),(R u69 (R Z4616 u60 60) 69)⟩,⟨⟨(R (R Z1234 u72 72) u96 96),Z6313,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2407,(R Z7659 u85 85),Z2407,Z2407⟩,Z3415,(R Z4912 u20 20)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5264,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u100 Z1752 100),(R Z6772 u77 77),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2741,Z3783⟩,⟨⟨Z609,(R Z5736 u60 60),Z609,Z609⟩,⟨(R Z2053 u36 36),(R (R Z7024 u70 70) u101 101),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2928,(R u69 (R Z4160 u20 20) 69)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5980,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2278,(R Z7438 u101 101),Z2278,Z2278⟩,(R u126 Z3208 126),(R u69 (R Z4688 u60 60) 69)⟩,⟨⟨(R u28 (R u27 Z1349 27) 28),Z6440,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2461,(R Z7718 u101 101),Z2461,Z2461⟩,Z3491,(R Z4977 u60 60)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5367 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u100 Z1851 100),(R Z6822 u85 85),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u62 Z2792 62),Z3835⟩,⟨⟨Z691,(R Z5784 u60 60),Z691,Z691⟩,⟨(R u121 Z2112 121),(R (R Z7182 u77 77) u101 101),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2961 121),(R u69 Z4252 69)⟩,⟨⟨Z1079,(R (R Z6056 u70 70) u85 85),Z1079,Z1079⟩,⟨Z2313,Z7535,Z2313,Z2313⟩,(R u126 Z3291 126),(R Z4748 u12 12)⟩,⟨⟨(R Z1495 u85 85),Z6497,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2505,(R Z7789 u116 116),Z2505,Z2505⟩,Z3589,(R Z5034 u60 60)⟩⟩,⟨⟨⟨Z440,(R Z5549 u60 60),Z440,Z440⟩,⟨(R Z1897 u5 5),(R (R Z6872 u101 101) u116 116),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2836,Z3880⟩,⟨⟨Z797,(R Z5830 u60 60),Z797,Z797⟩,⟨Z2193,(R Z7263 u116 116),Z2193,Z2193⟩,(R u121 Z3045 121),(R u69 Z4400 69)⟩,⟨⟨(R u7 Z1135 7),(R Z6212 u101 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2367 62),(R Z7612 u101 101),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3355,(R Z4876 u12 12)⟩,⟨⟨(R u126 Z1546 126),Z6588,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2585,(R Z7841 u101 101),Z2585,Z2585⟩,Z3670,(R (R Z5082 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5177 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z1663 1),(R Z6718 u70 70),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,Z3753⟩,⟨⟨Z579,Z5583,Z579,Z579⟩,⟨(R u7 Z1986 7),(R Z6983 u70 70),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2897,(R u69 (R Z4052 u20 20) 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z5868 u60 60),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2241,(R (R Z7364 u77 77) u101 101),Z2241,Z2241⟩,(R u62 Z3191 62),Z4633⟩,⟨⟨Z1331,Z6332,Z1331,Z1331⟩,⟨Z2427,(R (R Z7673 u85 85) u101 101),Z2427,Z2427⟩,Z3427,(R (R Z4919 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z5283 u60 60),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1779,Z6797,Z1779,Z1779⟩,(R (R Z2770 u85 85) u101 101),Z3803⟩,⟨⟨(R Z621 u5 5),(R Z5745 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u100 Z2067 100),(R Z7059 u77 77),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2940 57),(R u69 (R Z4188 u20 20) 69)⟩,⟨⟨Z1028,Z6003,Z1028,Z1028⟩,⟨(R u100 Z2283 100),Z7458,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3228,(R u69 (R Z4704 u60 60) 69)⟩,⟨⟨(R u27 Z1355 27),(R Z6457 u85 85),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2477 u64 64),(R Z7722 u101 101),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3501,Z5006⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5380 u26 26) u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u100 Z1862 100),Z6849,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u126 Z2807 126),Z3841⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R Z5800 u60 60),(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,⟨Z2136,(R Z7221 u101 101),Z2136,Z2136⟩,(R u62 (R u57 Z2970 57) 62),(R u69 (R Z4284 u26 26) 69)⟩,⟨⟨Z1086,(R Z6068 u70 70),Z1086,Z1086⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7571 u85 85),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,(R u126 Z3302 126),(R (R (R Z4766 u12 12) u20 20) u60 60)⟩,⟨⟨Z1500,(R Z6511 u101 101),Z1500,Z1500⟩,⟨(R u57 Z2518 57),Z7795,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596,(R Z5040 u60 60)⟩⟩,⟨⟨⟨Z479,Z5558,Z479,Z479⟩,⟨Z1927,(R (R Z6895 u70 70) u101 101),Z1927,Z1927⟩,Z2847,Z3884⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5834,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2200,(R (R Z7281 u101 101) u116 116),Z2200,Z2200⟩,(R u121 Z3056 121),(R u69 (R Z4416 u60 60) 69)⟩,⟨⟨(R u7 Z1143 7),(R Z6244 u77 77),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),(R Z7620 u101 101),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3373,(R Z4884 u12 12)⟩,⟨⟨(R u32 (R u27 Z1560 27) 32),Z6600,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,(R Z2610 u116 116),Z3690,(R Z5112 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5200 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z1677 1),Z6735,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2719,Z3760⟩,⟨⟨Z587,Z5711,Z587,Z587⟩,⟨(R u7 Z1993 7),(R Z7005 u70 70),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2908,(R u69 Z4096 69)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R Z5890 u77 77),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z2269,(R Z7369 u77 77),Z2269,Z2269⟩,(R u126 Z3198 126),(R u69 Z4648 69)⟩,⟨⟨Z1339,(R Z6404 u85 85),Z1339,Z1339⟩,⟨Z2439,(R Z7682 u85 85),Z2439,Z2439⟩,Z3446,(R Z4935 u60 60)⟩⟩,⟨⟨⟨Z267,(R Z5301 u60 60),Z267,Z267⟩,⟨(R Z1790 u36 36),Z6809,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u62 Z2777 62),Z3818⟩,⟨⟨Z653,(R Z5759 u60 60),Z653,Z653⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7076 u101 101),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u121 Z2950 121),(R u69 Z4220 69)⟩,⟨⟨(R Z1044 u5 5),(R Z6007 u101 101),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2287,(R Z7475 u101 101),Z2287,Z2287⟩,(R Z3233 u64 64),(R u69 Z4720 69)⟩,⟨⟨Z1452,(R (R Z6469 u85 85) u101 101),Z1452,Z1452⟩,⟨Z2489,(R Z7776 u101 101),Z2489,Z2489⟩,Z3519,Z5011⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5390 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6855,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u126 Z2815 126),Z3868⟩,⟨⟨(R u7 Z716 7),(R Z5814 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2159,(R Z7229 u85 85),Z2159,Z2159⟩,(R u126 (R u121 Z2997 121) 126),(R u69 (R Z4304 u26 26) 69)⟩,⟨⟨Z1113,(R (R Z6080 u70 70) u101 101),Z1113,Z1113⟩,⟨(R u62 Z2351 62),(R Z7582 u101 101),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3319,(R (R (R Z4797 u12 12) u26 26) u60 60)⟩,⟨⟨(R u62 (R u32 Z1515 32) 62),(R Z6528 u116 116),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u121 Z2544 121),(R (R Z7821 u101 101) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620,(R Z5052 u60 60)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z5563,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1937,(R (R Z6921 u70 70) u77 77),Z1937,Z1937⟩,Z2853,(R u69 (R Z3966 u60 60) 69)⟩,⟨⟨(R u1 Z828 1),(R Z5841 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2212,(R (R Z7301 u77 77) u101 101),Z2212,Z2212⟩,(R Z3120 u92 92),(R u69 Z4532 69)⟩,⟨⟨(R u7 Z1149 7),(R Z6260 u77 77),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),Z7631,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3382,(R (R Z4892 u12 12) u60 60)⟩,⟨⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R Z6648 u116 116),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,Z2619,Z3710,(R Z5154 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5162 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6664 u101 101),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2651,Z3722⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u91 91),(R Z5575 u60 60),(R (R (R Z543 u67 67) u73 73) u91 91),(R (R (R Z543 u67 67) u73 73) u91 91)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z6940 u70 70) u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,(R (R Z2875 u87 87) u103 103),(R u69 (R Z3996 u12 12) 69)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5855 u60 60),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2230,(R (R Z7326 u77 77) u101 101),Z2230,Z2230⟩,(R u62 (R u57 Z3129 57) 62),(R u69 Z4576 69)⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z6292 u77 77),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2402,(R Z7656 u85 85),Z2402,Z2402⟩,Z3390,(R Z4904 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5233 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1729,(R Z6758 u101 101),Z1729,Z1729⟩,Z2735,Z3778⟩,⟨⟨(R Z597 u92 92),(R Z5723 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z2032,(R (R Z7016 u70 70) u101 101),Z2032,Z2032⟩,(R Z2925 u116 116),(R u69 (R Z4124 u20 20) 69)⟩,⟨⟨Z1008,(R Z5956 u70 70),Z1008,Z1008⟩,⟨Z2274,(R Z7405 u101 101),Z2274,Z2274⟩,(R u126 Z3204 126),(R u69 (R Z4668 u60 60) 69)⟩,⟨⟨(R u28 (R u27 Z1346 27) 28),(R Z6426 u101 101),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7703 u116 116),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3472,Z4971⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5312 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u100 Z1846 100),Z6815,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u62 Z2787 62),Z3829⟩,⟨⟨Z663,(R Z5772 u60 60),Z663,Z663⟩,⟨(R u57 Z2093 57),(R Z7139 u101 101),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2957 121),(R u69 Z4240 69)⟩,⟨⟨Z1076,(R Z6036 u70 70),Z1076,Z1076⟩,⟨Z2304,Z7513,Z2304,Z2304⟩,Z3258,(R Z4745 u12 12)⟩,⟨⟨Z1469,(R Z6480 u85 85),Z1469,Z1469⟩,⟨Z2502,(R Z7782 u101 101),Z2502,Z2502⟩,Z3534,(R Z5019 u60 60)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5537,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1893 u5 5),(R Z6869 u101 101),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2826,Z3877⟩,⟨⟨Z758,(R Z5826 u60 60),Z758,Z758⟩,⟨Z2186,(R Z7259 u101 101),Z2186,Z2186⟩,(R u57 Z3032 57),(R u69 Z4392 69)⟩,⟨⟨(R (R Z1126 u70 70) u85 85),Z6184,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨(R u62 Z2362 62),(R Z7603 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3351,(R Z4869 u12 12)⟩,⟨⟨(R u126 Z1536 126),(R Z6579 u101 101),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,(R Z7834 u101 101),Z2576,Z2576⟩,Z3647,(R (R Z5078 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5173 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6688,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R Z2662 u116 116),Z3737⟩,⟨⟨Z574,Z5580,Z574,Z574⟩,⟨(R Z1976 u70 70),(R (R Z6973 u70 70) u85 85),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2884,(R u69 (R Z4036 u12 12) 69)⟩,⟨⟨Z908,(R Z5862 u60 60),Z908,Z908⟩,⟨Z2236,(R Z7344 u77 77),Z2236,Z2236⟩,(R u126 (R u121 Z3155 121) 126),(R u69 Z4624 69)⟩,⟨⟨Z1235,Z6316,Z1235,Z1235⟩,⟨Z2413,(R (R Z7661 u85 85) u101 101),Z2413,Z2413⟩,Z3418,(R Z4914 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5265,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6773 u77 77) u101 101),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2744,Z3787⟩,⟨⟨Z611,Z5739,Z611,Z611⟩,⟨Z2054,(R Z7028 u70 70),Z2054,Z2054⟩,(R Z2929 u116 116),(R u69 (R Z4176 u20 20) 69)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5984 u85 85),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u100 Z2279 100),Z7440,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3209 126),(R u69 Z4692 69)⟩,⟨⟨(R u28 (R u27 Z1350 27) 28),(R Z6444 u116 116),(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨Z2463,(R Z7719 u101 101),Z2463,Z2463⟩,Z3495,Z4978⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5370 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u100 Z1853 100),(R (R Z6823 u85 85) u101 101),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2800 126),Z3837⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R Z5786 u60 60),(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,⟨(R u121 Z2115 121),Z7193,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2962 121),(R u69 (R Z4260 u26 26) 69)⟩,⟨⟨Z1080,(R Z6060 u70 70),Z1080,Z1080⟩,⟨Z2316,(R Z7537 u116 116),Z2316,Z2316⟩,(R u126 Z3292 126),(R (R Z4749 u12 12) u60 60)⟩,⟨⟨(R (R Z1497 u77 77) u85 85),Z6500,(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,⟨Z2506,Z7791,Z2506,Z2506⟩,Z3591,Z5036⟩⟩,⟨⟨⟨(R (R Z461 u12 12) u26 26),Z5550,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1924,(R Z6873 u101 101),Z1924,Z1924⟩,Z2837,Z3881⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z5831,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z2194,Z7264,Z2194,Z2194⟩,(R u121 Z3046 121),(R u69 Z4404 69)⟩,⟨⟨(R u7 Z1137 7),Z6216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2368 62),Z7615,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3357,(R (R Z4881 u12 12) u60 60)⟩,⟨⟨Z1553,Z6592,Z1553,Z1553⟩,⟨Z2586,(R (R Z7842 u101 101) u116 116),Z2586,Z2586⟩,Z3675,(R (R Z5083 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5190 u20 20) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z1668 1),(R Z6722 u70 70),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2667,Z3754⟩,⟨⟨Z581,(R Z5584 u60 60),Z581,Z581⟩,⟨(R u7 Z1987 7),(R (R Z6986 u70 70) u101 101),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2899 u64 64),(R u69 Z4056 69)⟩,⟨⟨(R Z940 u20 20),(R Z5869 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2242,(R Z7366 u77 77),Z2242,Z2242⟩,(R (R u62 Z3194 62) u64 64),(R u69 Z4636 69)⟩,⟨⟨(R Z1336 u92 92),Z6340,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2428,(R (R Z7674 u85 85) u101 101),Z2428,Z2428⟩,Z3441,(R Z4920 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z5296 u60 60),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1782,(R Z6800 u101 101),Z1782,Z1782⟩,(R (R Z2771 u85 85) u101 101),Z3805⟩,⟨⟨(R Z623 u5 5),(R Z5748 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u100 Z2068 100),(R (R Z7062 u77 77) u101 101),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2945 57),(R u69 (R Z4192 u26 26) 69)⟩,⟨⟨Z1032,Z6004,Z1032,Z1032⟩,⟨Z2284,(R Z7459 u116 116),Z2284,Z2284⟩,Z3229,(R u69 Z4708 69)⟩,⟨⟨(R u27 Z1358 27),(R Z6460 u85 85),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2478 u64 64),Z7731,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3505,Z5007⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5384 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6850 u101 101),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u126 Z2809 126),Z3854⟩,⟨⟨(R Z704 u70 70),(R Z5805 u60 60),(R Z704 u70 70),(R Z704 u70 70)⟩,⟨Z2149,Z7223,Z2149,Z2149⟩,(R u62 (R u57 Z2971 57) 62),(R u69 (R Z4288 u26 26) 69)⟩,⟨⟨Z1088,(R Z6076 u70 70),Z1088,Z1088⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7572 u85 85) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,(R u126 Z3304 126),(R Z4773 u12 12)⟩,⟨⟨(R u62 (R u32 Z1504 32) 62),(R Z6512 u101 101),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u57 Z2521 57),(R Z7796 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3613,(R Z5045 u60 60)⟩⟩,⟨⟨⟨Z482,Z5559,Z482,Z482⟩,⟨Z1928,(R (R Z6911 u70 70) u101 101),Z1928,Z1928⟩,Z2849,Z3885⟩,⟨⟨(R u1 Z814 1),(R Z5835 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2206,(R Z7290 u116 116),Z2206,Z2206⟩,(R u121 Z3058 121),(R u69 Z4420 69)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6248 u77 77) u85 85),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2384 126),(R (R Z7621 u101 101) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3375,(R Z4886 u12 12)⟩,⟨⟨(R u27 Z1566 27),(R Z6632 u101 101),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2612 u116 116),Z3696,(R Z5114 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5224,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z1678 1),(R Z6742 u101 101),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2722,Z3761⟩,⟨⟨Z590,Z5712,Z590,Z590⟩,⟨(R u7 Z1995 7),(R Z7006 u70 70),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2913,(R u69 Z4108 69)⟩,⟨⟨(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91),(R Z5906 u85 85),(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91),(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91)⟩,⟨(R u100 Z2270 100),(R (R Z7383 u77 77) u101 101),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3199 126),(R u69 Z4652 69)⟩,⟨⟨(R Z1340 u92 92),Z6408,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7698,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3449,(R Z4938 u26 26)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5305 u60 60),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1791,Z6811,Z1791,Z1791⟩,(R u62 Z2780 62),Z3821⟩,⟨⟨Z654,(R Z5766 u60 60),Z654,Z654⟩,⟨Z2083,(R Z7101 u101 101),Z2083,Z2083⟩,(R u121 Z2952 121),(R u69 Z4224 69)⟩,⟨⟨(R Z1046 u5 5),(R Z6008 u101 101),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u100 Z2288 100),(R Z7476 u101 101),(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R Z3234 u64 64),(R u69 (R Z4724 u60 60) 69)⟩,⟨⟨Z1455,(R (R Z6470 u85 85) u101 101),Z1455,Z1455⟩,⟨Z2495,Z7778,Z2495,Z2495⟩,Z3521,Z5014⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5401 u26 26) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6856,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u126 Z2816 126),Z3873⟩,⟨⟨(R u7 Z719 7),(R Z5816 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2161,(R (R Z7232 u85 85) u101 101),Z2161,Z2161⟩,(R u126 (R u121 Z2998 121) 126),(R u69 (R (R Z4308 u26 26) u60 60) 69)⟩,⟨⟨Z1115,(R Z6084 u70 70),Z1115,Z1115⟩,⟨(R u62 Z2354 62),Z7598,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3322,(R (R Z4824 u12 12) u60 60)⟩,⟨⟨(R u62 (R u32 Z1516 32) 62),Z6532,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z7822 u101 101),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3627,(R Z5054 u60 60)⟩⟩,⟨⟨⟨Z493,(R Z5564 u60 60),Z493,Z493⟩,⟨Z1945,(R (R Z6923 u70 70) u77 77),Z1945,Z1945⟩,Z2856,(R u69 (R Z3976 u12 12) 69)⟩,⟨⟨(R u1 Z830 1),(R Z5845 u60 60),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2220,(R (R Z7308 u77 77) u85 85),Z2220,Z2220⟩,(R (R Z3121 u92 92) u116 116),(R u69 Z4536 69)⟩,⟨⟨Z1182,(R Z6268 u77 77),Z1182,Z1182⟩,⟨(R u126 Z2391 126),(R Z7634 u85 85),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3384,(R (R Z4896 u12 12) u60 60)⟩,⟨⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6652,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,Z2620,Z3712,(R (R Z5155 u20 20) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5164 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6672 u101 101),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2658,Z3725⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z5577,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6950 u70 70),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,(R (R Z2876 u87 87) u103 103),(R u69 (R Z4020 u12 12) 69)⟩,⟨⟨Z901,Z5857,Z901,Z901⟩,⟨Z2232,(R (R Z7334 u77 77) u85 85),Z2232,Z2232⟩,(R u62 (R u57 Z3130 57) 62),(R u69 (R Z4584 u60 60) 69)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z6304 u85 85),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2403,(R Z7657 u85 85),Z2403,Z2403⟩,Z3412,(R (R Z4905 u20 20) u26 26)⟩⟩,⟨⟨⟨Z141,Z5234,Z141,Z141⟩,⟨(R u100 Z1749 100),(R Z6766 u77 77),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2738,Z3780⟩,⟨⟨(R Z598 u92 92),(R Z5730 u60 60),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z2044,(R (R Z7022 u70 70) u101 101),Z2044,Z2044⟩,(R Z2926 u116 116),(R u69 (R Z4136 u20 20) 69)⟩,⟨⟨(R Z1017 u92 92),(R Z5968 u77 77),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u100 Z2276 100),(R Z7417 u101 101),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3205 126),(R u69 Z4680 69)⟩,⟨⟨(R u28 (R u27 Z1347 27) 28),(R Z6427 u101 101),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2454,(R Z7706 u101 101),Z2454,Z2454⟩,Z3488,Z4973⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5338 u26 26) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u100 Z1848 100),Z6817,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u62 Z2789 62),Z3830⟩,⟨⟨Z675,(R Z5777 u60 60),Z675,Z675⟩,⟨(R u57 Z2095 57),(R Z7143 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2958 121),(R u69 Z4244 69)⟩,⟨⟨Z1077,(R (R Z6040 u70 70) u77 77),Z1077,Z1077⟩,⟨Z2306,Z7532,Z2306,Z2306⟩,Z3259,(R Z4746 u12 12)⟩,⟨⟨Z1470,(R Z6484 u85 85),Z1470,Z1470⟩,⟨Z2503,(R (R Z7785 u101 101) u116 116),Z2503,Z2503⟩,Z3545,Z5020⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5540 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1894 u5 5),(R Z6870 u101 101),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2827,Z3878⟩,⟨⟨(R u32 Z774 32),Z5828,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z2188,Z7261,Z2188,Z2188⟩,(R u57 (R u27 Z3033 27) 57),Z4393⟩,⟨⟨(R (R Z1127 u70 70) u85 85),(R Z6188 u85 85),(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨(R u62 Z2364 62),Z7604,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3352,(R (R Z4874 u12 12) u60 60)⟩,⟨⟨(R u126 Z1544 126),(R Z6580 u101 101),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2581,(R Z7836 u101 101),Z2581,Z2581⟩,Z3649,(R (R Z5079 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5175 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6708,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2663 u116 116),Z3738⟩,⟨⟨Z576,Z5581,Z576,Z576⟩,⟨(R u7 Z1981 7),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2885,(R u69 (R (R Z4044 u12 12) u60 60) 69)⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R Z5864 u60 60),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z2238,(R (R Z7347 u77 77) u101 101),Z2238,Z2238⟩,(R u126 (R u121 Z3156 121) 126),(R u69 Z4628 69)⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),Z6324,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2423,(R (R Z7667 u85 85) u101 101),Z2423,Z2423⟩,Z3422,(R Z4917 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5266 u60 60),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1765,Z6780,Z1765,Z1765⟩,(R Z2766 u101 101),Z3799⟩,⟨⟨Z615,Z5740,Z615,Z615⟩,⟨(R Z2055 u36 36),(R Z7047 u101 101),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z2930 u116 116),(R u69 (R Z4180 u20 20) 69)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5996,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2281,(R Z7455 u101 101),Z2281,Z2281⟩,(R u126 Z3210 126),(R u69 Z4696 69)⟩,⟨⟨(R u28 (R u27 Z1351 27) 28),Z6448,(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2472,(R Z7720 u101 101),Z2472,Z2472⟩,Z3498,Z5002⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5374 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u100 Z1857 100),Z6830,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u126 Z2803 126),Z3839⟩,⟨⟨(R (R Z700 u70 70) u77 77),(R Z5788 u60 60),(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,⟨(R u121 Z2121 121),(R Z7196 u101 101),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2963 121),(R u69 (R Z4272 u26 26) 69)⟩,⟨⟨Z1082,(R Z6065 u70 70),Z1082,Z1082⟩,⟨Z2318,Z7538,Z2318,Z2318⟩,(R u126 Z3293 126),(R Z4750 u12 12)⟩,⟨⟨(R (R Z1498 u77 77) u85 85),Z6508,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u57 Z2509 57),Z7793,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594,Z5037⟩⟩,⟨⟨⟨(R Z462 u12 12),Z5551,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1925,(R (R Z6889 u70 70) u85 85),Z1925,Z1925⟩,Z2838,Z3882⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5832,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z2196,(R Z7266 u101 101),Z2196,Z2196⟩,(R u121 Z3047 121),(R u69 Z4408 69)⟩,⟨⟨(R u7 Z1139 7),Z6232,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),(R Z7618 u101 101),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3359,(R Z4882 u12 12)⟩,⟨⟨(R u32 (R u27 Z1554 27) 32),(R Z6596 u116 116),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R Z2607 u116 116),(R Z7852 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3677,(R (R Z5085 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5191 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z1672 1),(R Z6724 u70 70),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2691 u20 20) u36 36) u60 60),Z3756⟩,⟨⟨Z583,(R Z5586 u60 60),Z583,Z583⟩,⟨(R u7 Z1990 7),(R Z7001 u70 70),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2900 u64 64),(R u69 Z4068 69)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91),(R Z5871 u60 60),(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91),(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91)⟩,⟨Z2243,(R Z7367 u77 77),Z2243,Z2243⟩,(R u126 Z3195 126),(R u69 Z4640 69)⟩,⟨⟨(R Z1337 u92 92),Z6348,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2430,(R (R Z7675 u85 85) u101 101),Z2430,Z2430⟩,Z3443,(R Z4921 u26 26)⟩⟩,⟨⟨⟨Z263,Z5299,Z263,Z263⟩,⟨(R Z1787 u36 36),(R Z6806 u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2772,Z3806⟩,⟨⟨(R Z625 u5 5),(R Z5750 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z2070,(R Z7070 u85 85),Z2070,Z2070⟩,(R u57 Z2947 57),(R u69 Z4200 69)⟩,⟨⟨Z1038,(R Z6005 u101 101),Z1038,Z1038⟩,⟨(R u100 Z2285 100),Z7460,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3231,(R u69 Z4712 69)⟩,⟨⟨Z1447,(R Z6464 u85 85),Z1447,Z1447⟩,⟨Z2485,(R Z7770 u101 101),Z2485,Z2485⟩,Z3506,Z5009⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5385 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6852,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u126 Z2812 126),Z3861⟩,⟨⟨(R u7 Z707 7),(R Z5809 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2151,Z7224,Z2151,Z2151⟩,(R u126 (R u121 Z2992 121) 126),(R u69 (R Z4296 u26 26) 69)⟩,⟨⟨Z1098,(R (R Z6077 u70 70) u101 101),Z1098,Z1098⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7577 u85 85),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3317,(R (R Z4782 u12 12) u60 60)⟩,⟨⟨(R u62 Z1509 62),Z6516,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2535 121),(R Z7805 u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615,Z5048⟩⟩,⟨⟨⟨Z485,Z5561,Z485,Z485⟩,⟨Z1931,(R (R Z6918 u70 70) u77 77),Z1931,Z1931⟩,Z2851,Z3886⟩,⟨⟨(R u1 Z817 1),Z5836,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2207,(R (R Z7295 u77 77) u85 85),Z2207,Z2207⟩,(R Z3118 u116 116),(R u69 Z4524 69)⟩,⟨⟨(R u7 Z1146 7),(R Z6252 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2386 126),(R Z7622 u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3376,(R (R Z4887 u12 12) u60 60)⟩,⟨⟨Z1568,Z6636,Z1568,Z1568⟩,Z2613,Z3707,(R Z5149 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5225,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1680,Z6751,Z1680,Z1680⟩,Z2723,Z3762⟩,⟨⟨(R Z593 u92 92),Z5714,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u7 Z1996 7),(R (R Z7007 u70 70) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2914,(R u69 Z4112 69)⟩,⟨⟨Z997,Z5918,Z997,Z997⟩,⟨Z2271,(R (R Z7385 u77 77) u101 101),Z2271,Z2271⟩,(R u126 Z3201 126),(R u69 Z4656 69)⟩,⟨⟨(R u28 (R u27 Z1342 27) 28),Z6416,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R Z2450 u79 79),(R Z7699 u101 101),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3456,(R Z4942 u26 26)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5307,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u100 Z1799 100),(R Z6812 u101 101),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2781 62),Z3823⟩,⟨⟨Z657,Z5768,Z657,Z657⟩,⟨(R u57 Z2086 57),(R (R Z7112 u85 85) u101 101),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2954 121),(R u69 Z4228 69)⟩,⟨⟨(R Z1047 u5 5),Z6012,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2291,(R Z7495 u101 101),Z2291,Z2291⟩,Z3245,(R u69 Z4728 69)⟩,⟨⟨Z1459,(R (R Z6471 u85 85) u101 101),Z1459,Z1459⟩,⟨Z2498,Z7779,Z2498,Z2498⟩,Z3522,Z5015⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5405 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1879,(R Z6863 u101 101),Z1879,Z1879⟩,(R u126 Z2818 126),Z3874⟩,⟨⟨(R u7 Z720 7),Z5819,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2162,Z7239,Z2162,Z2162⟩,(R u57 Z3029 57),(R u69 (R Z4312 u26 26) 69)⟩,⟨⟨(R (R Z1123 u70 70) u85 85),(R Z6092 u70 70),(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨(R u62 Z2356 62),(R Z7599 u101 101),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3325,(R Z4825 u12 12)⟩,⟨⟨(R u62 Z1520 62),Z6572,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2561,(R Z7830 u116 116),Z2561,Z2561⟩,Z3642,(R Z5056 u60 60)⟩⟩,⟨⟨⟨(R Z515 u12 12),Z5565,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1948,(R (R (R Z6926 u70 70) u77 77) u101 101),Z1948,Z1948⟩,Z2862,(R u69 (R (R Z3980 u12 12) u20 20) 69)⟩,⟨⟨Z864,(R Z5848 u60 60),Z864,Z864⟩,⟨Z2222,(R Z7309 u77 77),Z2222,Z2222⟩,(R (R Z3123 u92 92) u116 116),(R u69 Z4544 69)⟩,⟨⟨(R u32 Z1197 32),(R (R Z6272 u77 77) u101 101),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u126 Z2393 126),(R (R Z7637 u85 85) u101 101),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3385,(R (R Z4899 u12 12) u60 60)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z6653 u101 101),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,Z2623,Z3713,(R Z5156 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20537 ok20537)
