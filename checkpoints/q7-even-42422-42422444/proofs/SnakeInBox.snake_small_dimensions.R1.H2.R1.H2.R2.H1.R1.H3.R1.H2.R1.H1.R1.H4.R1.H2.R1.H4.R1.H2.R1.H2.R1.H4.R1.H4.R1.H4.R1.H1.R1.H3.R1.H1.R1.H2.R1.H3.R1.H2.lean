import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s16110 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 8634058121173113978952) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125907840344261) (lf 720658410730946582) (lf 125907840344261) (lf 125907840344261)) (lf 7584211025) (lf 116561923440716)) (node (node (lf 31338296188937) (lf 134704670769240) (lf 31338296188937) (lf 31338296188937)) (node (lf 5302214727) (lf 828752496356163620) (lf 5302214727) (lf 5302214727)) (lf 3408153) (lf 1116994970222805016)) (node (node (lf 31338833174537) (lf 101158828195848) (lf 31338833174537) (lf 31338833174537)) (node (lf 66526426865737) (lf 118754235842634) (lf 66526426865737) (lf 66526426865737)) (lf 3375461) (lf 918844280247222312)) (node (node (lf 34638441930775) (lf 828752495148040204) (lf 34638441930775) (lf 34638441930775)) (lf 61029942616103) (lf 13690830888) (lf 8855419039062914973748))) (node (node (node (lf 9887797112474236461060) (lf 9150666034429723279432) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15436792007) (lf 87963749056538) (lf 15436792007) (lf 15436792007)) (lf 2007251) (lf 14362083414)) (node (node (lf 15944730714125) (lf 828743699054886920) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728595) (lf 972868785957175334) (lf 1728595) (lf 1728595)) (lf 3457321) (lf 1080980466318344216)) (node (node (lf 58827831894059) (lf 936856480001851400) (lf 58827831894059) (lf 58827831894059)) (lf 136354006204616) (lf 3424627) (lf 125351037239336)) (node (node (lf 1515577) (lf 118754235842572) (lf 1515577) (lf 1515577)) (lf 66528037642343) (lf 119858310889516) (lf 8412679167994082541622))) (node (node (node (lf 29139004497941) (lf 8855419057754612645974) (lf 29139004497941) (lf 29139004497941)) (node (lf 57729259970569) (lf 96760244813850) (lf 57729259970569) (lf 57729259970569)) (lf 8121032793) (lf 131956697071716)) (node (node (lf 1319068) (lf 1071939182068416520) (lf 1319068) (lf 1319068)) (node (lf 121510330671253) (lf 7969822198936891752496) (lf 121510330671253) (lf 121510330671253)) (lf 3359035) (lf 1117024657037197336)) (node (node (lf 15839109284) (lf 675621309442588684) (lf 15839109284) (lf 15839109284)) (lf 1826911) (lf 12214255640) (lf 8043618180232095678508)) (node (node (lf 1531963) (lf 6125039689778361270292) (lf 1531963) (lf 1531963)) (lf 108807456308923179341512744) (lf 128654940913716) (lf 9150485882748046737466))) (node (node (node (lf 14362787991) (lf 1080992560946430048) (lf 14362787991) (lf 14362787991)) (node (lf 58829979623499) (lf 747687700915863588) (lf 58829979623499) (lf 58829979623499)) (lf 3195139) (lf 117653515862040)) (node (node (lf 30239321546787) (lf 855774093314916360) (lf 30239321546787) (lf 30239321546787)) (node (lf 999917878962176198) (lf 1071957873766760504) (lf 999917878962176198) (lf 999917878962176198)) (lf 3375445) (lf 9150548916650155622428)) (node (node (lf 12282405043) (lf 87963077918732) (lf 12282405043) (lf 12282405043)) (lf 128658297356515) (lf 109961632350236) (lf 7527109350565335220276)) (node (node (lf 12819308721) (lf 936830091722571796) (lf 12819308721) (lf 12819308721)) (lf 16175177957) (lf 116560715481146) (lf 8855355999663247949896)))) (node (node (node (node (lf 1409392645) (lf 1035937872303882312) (lf 1409392645) (lf 1409392645)) (node (lf 116561924391109) (lf 6789149499130388987926) (lf 116561924391109) (lf 116561924391109)) (lf 132507057660081) (lf 125358016593996)) (node (node (lf 84626873552489231146975240) (lf 91262015340552) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1712209) (lf 828753594659717158) (lf 1712209) (lf 1712209)) (lf 3244315) (lf 981894675969933336)) (node (node (lf 57727649128485) (lf 4966400008) (lf 57727649128485) (lf 57727649128485)) (lf 53332287234073) (lf 3506533) (lf 1026930672914726952)) (node (node (lf 93696104730989123407855638) (lf 101158828195852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 108203214782563847118798886) (lf 786472) (lf 7379535399074901999670))) (node (node (node (lf 385055) (lf 9150666036628746534988) (lf 385055) (lf 385055)) (node (lf 40136939708425) (lf 87965896540186) (lf 40136939708425) (lf 40136939708425)) (lf 134155586912434) (lf 14630518874)) (node (node (lf 121506840682645) (lf 82465117093896) (lf 121506840682645) (lf 121506840682645)) (node (lf 14698586323) (lf 96761989693482) (lf 14698586323) (lf 14698586323)) (lf 3440941) (lf 1053959967663112216)) (node (node (lf 1417261) (lf 108856617779208) (lf 1417261) (lf 1417261)) (lf 1558297154224275482) (lf 3449251) (lf 1035953265466703912)) (node (node (lf 66524279136297) (lf 675621310784782356) (lf 66524279136297) (lf 66524279136297)) (lf 66527500754985) (lf 131952938975276) (lf 1080963973644025910))) (node (node (node (lf 117110136348821) (lf 1080981565830070358) (lf 117110136348821) (lf 117110136348821)) (node (lf 57730333745161) (lf 114354578341914) (lf 57730333745161) (lf 57730333745161)) (lf 16712106200) (lf 136354877866086)) (node (node (lf 29140078370853) (lf 2818785288) (lf 29140078370853) (lf 29140078370853)) (node (lf 9003002017000365523092) (lf 882806687000985656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211583) (lf 7822194192156302082076)) (node (node (lf 3154468903) (lf 81366679191564) (lf 3154468903) (lf 3154468903)) (lf 14967070935) (lf 14227767320) (lf 8043681230626878980140)) (node (node (lf 1414164371814629402) (lf 7010483405318030360596) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1630363545429098538) (lf 109963377180726) (lf 963872581281824826))) (node (node (node (lf 31337759301653) (lf 9150621013826612281444) (lf 31337759301653) (lf 31337759301653)) (node (lf 44535388921925) (lf 7231871364596804927524) (lf 44535388921925) (lf 44535388921925)) (lf 3178761) (lf 810742494416699416)) (node (node (lf 88859811120685952419553286) (lf 792724797103849480) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48934106603593) (lf 7969885260326791331908) (lf 48934106603593) (lf 48934106603593)) (lf 3490133) (lf 1116978477548699676)) (node (node (lf 1482805) (lf 96760244682764) (lf 1482805) (lf 1482805)) (lf 1603338648727339044) (lf 119857237147676) (lf 7822320306140008218676)) (node (node (lf 12752191664) (lf 7674728321559367811092) (lf 12752191664) (lf 12752191664)) (lf 15906676909) (lf 125356808634426) (lf 8412670170690432434248)))) (node (node (node (node (lf 581639) (lf 8486529204579442917448) (lf 581639) (lf 581639)) (node (lf 98530627489893313900199942) (lf 828744801788035094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974947) (lf 117661971955796)) (node (node (lf 50031738724379) (lf 4966154248) (lf 50031738724379) (lf 50031738724379)) (node (lf 62128917192777) (lf 792724800862027814) (lf 62128917192777) (lf 62128917192777)) (lf 3440925) (lf 1080973869248479256)) (node (node (lf 31339370061833) (lf 882806686598234120) (lf 31339370061833) (lf 31339370061833)) (lf 136903762043093) (lf 3359083) (lf 1117002666804314152)) (node (node (lf 105015777091751) (lf 6979665932) (lf 105015777091751) (lf 105015777091751)) (lf 131407143297191) (lf 16107044904) (lf 7822320307239519846454))) (node (node (node (lf 3288473613) (lf 9150548947436481200212) (lf 3288473613) (lf 3288473613)) (node (lf 57730333745223) (lf 747687700647411738) (lf 57730333745223) (lf 57730333745223)) (lf 2007221) (lf 136354072559706)) (node (node (lf 120957017759892) (lf 792716001010696200) (lf 120957017759892) (lf 120957017759892)) (node (lf 1531272257522516036) (lf 101160036270122) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375413) (lf 1080983764853276696)) (node (node (lf 26941055082509) (lf 108858631045128) (lf 26941055082509) (lf 26941055082509)) (lf 14899962066) (lf 3416479) (lf 1080992560946429992)) (node (node (lf 66524279119897) (lf 720657306387431444) (lf 66524279119897) (lf 66524279119897)) (lf 62129454227497) (lf 109963242962996) (lf 7822320309438543102010))) (node (node (node (lf 116560313417877) (lf 1053962166686449754) (lf 116560313417877) (lf 116560313417877)) (node (lf 114362699792580) (lf 107759119400986) (lf 114362699792580) (lf 114362699792580)) (lf 16376496348) (lf 774704900767711256)) (node (node (lf 88253503491431971867082756) (lf 87963749056520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103367511432038939215151126) (lf 891813888269008952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 819740900531290140)) (node (node (lf 62125695672361) (lf 936830091722391564) (lf 62125695672361) (lf 62125695672361)) (lf 6913040483) (lf 15435874328) (lf 981879283209945132)) (node (node (lf 1556667) (lf 7969714097152671875092) (lf 1556667) (lf 1556667)) (lf 130857723322594) (lf 12214599734) (lf 1053944574500405306))) (node (node (node (lf 48930482233367) (lf 16441884684) (lf 48930482233367) (lf 48930482233367)) (node (lf 1495239061920104516) (lf 855774093314965540) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3195149) (lf 98962489376792)) (node (node (lf 15436529831) (lf 891803990382395400) (lf 15436529831) (lf 15436529831)) (node (lf 66526963769431) (lf 936856481612562500) (lf 66526963769431) (lf 66526963769431)) (lf 3440987) (lf 900818886352863272)) (node (node (lf 1387139475112755220) (lf 118753161592844) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1099008066820260036) (lf 128653330300956) (lf 8412616116499787612212)) (node (node (lf 5033730115) (lf 738672804676976662) (lf 5033730115) (lf 5033730115)) (lf 110620845065368920025317422) (lf 112163608428616) (lf 9150539933640156676168)))) (node (node (node (node (lf 79791760605864921497911300) (lf 8855473093253559795784) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 14362935495) (lf 936831191234461718) (lf 14362935495) (lf 14362935495)) (lf 811059) (lf 128657088397396)) (node (node (lf 10404369013426501148690) (lf 720657306387382280) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 131955422757064) (lf 8781478932684030279718) (lf 131955422757064) (lf 131955422757064)) (lf 3162407) (lf 963886874261880856)) (node (node (lf 89462576903014139050622984) (lf 101162049536008) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 119311374647496) (lf 3285391) (lf 116554675683368)) (node (node (lf 855785096552530086) (lf 101160036270092) (lf 855785096552530086) (lf 855785096552530086)) (lf 62129454243941) (lf 102266124582956) (lf 8855337975369133785142))) (node (node (node (lf 1543675923) (lf 1080980466318442580) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874309) (lf 855774093314916378) (lf 57729796874309) (lf 57729796874309)) (lf 7986798679) (lf 16107044960)) (node (node (lf 6375596059) (lf 936831191234035720) (lf 6375596059) (lf 6375596059)) (node (lf 121510330785989) (lf 107757106135082) (lf 121510330785989) (lf 121510330785989)) (lf 3506485) (lf 136347495694360)) (node (node (lf 130304007577765) (lf 972891874627551240) (lf 130304007577765) (lf 130304007577765)) (lf 14832804045) (lf 10469212184) (lf 810742497369554988)) (node (node (lf 136901614297269) (lf 891794094777647124) (lf 136901614297269) (lf 136901614297269)) (lf 66528037642313) (lf 119858847760436) (lf 8412616119798322495546))) (node (node (node (lf 84023517546408279781031942) (lf 1035953265466703968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 50033081294923) (lf 7674674284960909033504) (lf 50033081294923) (lf 50033081294923)) (lf 1818814) (lf 1053928081825431576)) (node (node (lf 15302230181) (lf 747687700647411720) (lf 15302230181) (lf 15302230181)) (node (lf 122610110881943) (lf 7969930289725995352120) (lf 122610110881943) (lf 122610110881943)) (lf 3195211) (lf 9150485866255372320796)) (node (node (lf 1466419) (lf 882787994900283404) (lf 1466419) (lf 1466419)) (lf 7181459491) (lf 10469310492) (lf 1080958476085887020)) (node (node (lf 1432179320012783646) (lf 7010501419716539875348) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 16175177963) (lf 131953610063926) (lf 8043699260418551283784))) (node (node (node (lf 18143619751945) (lf 16442015770) (lf 18143619751945) (lf 18143619751945)) (node (lf 129756332400836) (lf 7010555471708161441828) (lf 129756332400836) (lf 129756332400836)) (lf 3211543) (lf 100062001020952)) (node (node (lf 57727112241189) (lf 999890383049900040) (lf 57727112241189) (lf 57727112241189)) (node (lf 66526426882073) (lf 7969930297422576746566) (lf 66526426882073) (lf 66526426882073)) (lf 3244383) (lf 100062001020968)) (node (node (lf 1098979476296319124) (lf 936836688792256524) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1099008066820014244) (lf 12080021544) (lf 918833286473154612)) (node (node (lf 55530505183301) (lf 936831191234068502) (lf 55530505183301) (lf 55530505183301)) (lf 16175194343) (lf 13422559304) (lf 9150548940839411433544))))) (node (node (node (node (node (lf 872488965) (lf 8855419050058031251528) (lf 872488965) (lf 872488965)) (node (lf 125908377215173) (lf 738672805079711766) (lf 125908377215173) (lf 125908377215173)) (lf 62129454063665) (lf 117661435084876)) (node (node (lf 48930482233353) (lf 82464848576520) (lf 48930482233353) (lf 48930482233353)) (node (lf 6375989323) (lf 828752498369429540) (lf 6375989323) (lf 6375989323)) (lf 3490073) (lf 918844280247222296)) (node (node (lf 57728185999399) (lf 104457765732360) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972287513) (lf 972891875701358672) (lf 48933972287513) (lf 48933972287513)) (lf 3391845) (lf 954873077803057192)) (node (node (lf 31339772698647) (lf 972867685371379724) (lf 31339772698647) (lf 31339772698647)) (lf 57731273252903) (lf 14227767336) (lf 1026919677798645812))) (node (node (node (lf 9887797121270329483268) (lf 1026932871938179148) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1646665) (lf 792721498568917018) (lf 1646665) (lf 1646665)) (lf 1859795) (lf 125358687682646)) (node (node (lf 18143888187405) (lf 855765297221763080) (lf 18143888187405) (lf 18143888187405)) (node (lf 5839167571) (lf 1071947978162110502) (lf 5839167571) (lf 5839167571)) (lf 3195179) (lf 1117009263874179096)) (node (node (lf 58827831861283) (lf 972885277557686280) (lf 58827831861283) (lf 58827831861283)) (lf 1794139) (lf 3506547) (lf 126450683084840)) (node (node (lf 31339772813353) (lf 675621309711040532) (lf 31339772813353) (lf 31339772813353)) (lf 62129454243913) (lf 11543511084) (lf 981884780768084022))) (node (node (node (lf 46731190542357) (lf 1026938369496318038) (lf 46731190542357) (lf 46731190542357)) (node (lf 57730333810761) (lf 101158828195866) (lf 57730333810761) (lf 57730333810761)) (lf 8121032761) (lf 136354743648356)) (node (node (lf 2885984291) (lf 87963077918728) (lf 2885984291) (lf 2885984291)) (node (lf 9003002018649834406084) (lf 828759095439196208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440955) (lf 900805692213231644)) (node (node (lf 129754184655012) (lf 720657306387382284) (lf 129754184655012) (lf 129754184655012)) (lf 53332690034775) (lf 12482723864) (lf 837764095133827116)) (node (node (lf 34638576050203) (lf 720657307058569236) (lf 34638576050203) (lf 34638576050203)) (lf 1925227) (lf 131953475846196) (lf 918836585008037946))) (node (node (node (lf 14362787991) (lf 1117021358502264928) (lf 14362787991) (lf 14362787991)) (node (lf 12175256455500821782594) (lf 6494001601647080685604) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 3318163) (lf 6442778648)) (node (node (lf 56628540153895) (lf 891802890870751240) (lf 56628540153895) (lf 56628540153895)) (node (lf 972895731106496662) (lf 882809987549134910) (lf 972895731106496662) (lf 972895731106496662)) (lf 3391829) (lf 9150566931048665137180)) (node (node (lf 12550840499) (lf 90162369609740) (lf 12550840499) (lf 12550840499)) (lf 1876069) (lf 112160655638556) (lf 8043618184630142189620)) (node (node (lf 12819308705) (lf 7969822183543728963604) (lf 12819308705) (lf 12819308705)) (lf 16175177933) (lf 117660227125306) (lf 9150503904843137646664)))) (node (node (node (node (lf 73735) (lf 1053952271081799752) (lf 73735) (lf 73735)) (node (lf 125358017413317) (lf 82468338483222) (lf 125358017413317) (lf 125358017413317)) (lf 132507124990160) (lf 126457528238156)) (node (node (lf 84628054252200188107210772) (lf 2818670600) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 53331750395977) (lf 91264431505446) (lf 53331750395977) (lf 53331750395977)) (lf 3277083) (lf 109957605818392)) (node (node (lf 31338833158153) (lf 6979665928) (lf 31338833158153) (lf 31338833158153)) (lf 66526963769369) (lf 3539301) (lf 1035937872303685672)) (node (node (lf 93696104703966975552176150) (lf 107756703268876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 131407143526599) (lf 15301640232) (lf 837769592691966006))) (node (node (node (lf 9961593105864873607174) (lf 963886874932985940) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 48933703852103) (lf 936836688792256538) (lf 48933703852103) (lf 48933703852103)) (lf 2040053) (lf 125358956118106)) (node (node (lf 10738704532) (lf 720658405899026440) (lf 10738704532) (lf 10738704532)) (node (lf 14698602707) (lf 936845484885409834) (lf 14698602707) (lf 14698602707)) (lf 3457325) (lf 1080981565829988376)) (node (node (lf 26941055131685) (lf 936857579513495560) (lf 26941055131685) (lf 26941055131685)) (lf 122060556427474) (lf 3539321) (lf 1080989262411497512)) (node (node (lf 66524279136281) (lf 6789077440436839301140) (lf 66524279136281) (lf 66524279136281)) (lf 57731273269289) (lf 136350985551916) (lf 1116992771199860790))) (node (node (node (lf 12080873621) (lf 1117010363385905238) (lf 12080873621) (lf 12080873621)) (node (lf 114912455614661) (lf 936849882931986458) (lf 114912455614661) (lf 114912455614661)) (lf 16712106168) (lf 131957099724906)) (node (node (lf 55528357437477) (lf 104457765601288) (lf 55528357437477) (lf 55528357437477)) (node (lf 9003002018649834291348) (lf 7674728341350577111096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277119) (lf 810733701276532764)) (node (node (lf 4228243499) (lf 882786895388639244) (lf 4228243499) (lf 4228243499)) (lf 14967062742) (lf 14362001432) (lf 900814489917128748)) (node (node (lf 1414162721943142426) (lf 7305631310497920057364) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1630363545428901930) (lf 112162400469046) (lf 981886979791339578))) (node (node (node (lf 48929945346069) (lf 9150666049822886068324) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535388921869) (lf 747687705076613156) (lf 44535388921869) (lf 44535388921869)) (lf 3211529) (lf 954857684640038936)) (node (node (lf 88859811120685952352403462) (lf 828753594659684360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526426882133) (lf 891820485338775620) (lf 66526426882133) (lf 66526426882133)) (lf 3539285) (lf 9150638988642703196188)) (node (node (lf 1387139475112869924) (lf 108856348983308) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1603336999258325028) (lf 10469769244) (lf 7896107282434980642868)) (node (node (lf 12752191648) (lf 936830093333495828) (lf 12752191648) (lf 12752191648)) (lf 15906480301) (lf 128655343566906) (lf 8486457146985404858440)))) (node (node (node (node (lf 40134926082057) (lf 8634103157169387765832) (lf 40134926082057) (lf 40134926082057)) (node (lf 98531217785703672605851654) (lf 882787995303313430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974931) (lf 119860995244116)) (node (node (lf 50031738740763) (lf 114354578096136) (lf 50031738740763) (lf 50031738740763)) (node (lf 101553901350691461298487368) (lf 7305739406784581795878) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3490077) (lf 1117002666804314136)) (node (node (lf 57728186064937) (lf 891813885987192840) (lf 57728186064937) (lf 57728186064937)) (lf 136903762043081) (lf 3441003) (lf 954875276826345512)) (node (node (lf 105015777091735) (lf 972874282441244684) (lf 105015777091735) (lf 105015777091735)) (lf 130857387704518) (lf 16643981352) (lf 8043681236124437119030))) (node (node (node (lf 5435957261) (lf 8855419056655101018196) (lf 5435957261) (lf 5435957261)) (node (lf 48933166964745) (lf 90162772344858) (lf 48933166964745) (lf 48933166964745)) (lf 8121147495) (lf 15301640288)) (node (node (lf 2214846487) (lf 828744798566531080) (lf 2214846487) (lf 2214846487)) (node (lf 1531272257522515988) (lf 972878680487821354) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3391797) (lf 125351037239320)) (node (node (lf 1351106279510458404) (lf 1071965570347876360) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14832853205) (lf 3383707) (lf 1117021358502264872)) (node (node (lf 66524279021593) (lf 738671705165348884) (lf 66524279021593) (lf 66524279021593)) (lf 66527500738633) (lf 112162266251316) (lf 7896107285733515526202))) (node (node (node (lf 116560313417877) (lf 1080983764853325914) (lf 116560313417877) (lf 116560313417877)) (node (lf 118760746303684) (lf 118754235842586) (lf 118760746303684) (lf 118760746303684)) (lf 16040845503) (lf 837755296490422296)) (node (node (lf 125906229502117) (lf 828750296124751880) (lf 125906229502117) (lf 125906229502117)) (node (lf 122610110882003) (lf 8781541992974418231352) (lf 122610110882003) (lf 122610110882003)) (lf 3227975) (lf 900805693824106524)) (node (node (lf 11215841098488869093392) (lf 972858889278226444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7181475939) (lf 15704342552) (lf 1026915279752134700)) (node (node (lf 1532082) (lf 8191075026037589147668) (lf 1532082) (lf 1532082)) (lf 15973843179) (lf 125356540198966) (lf 1080966172667281466))) (node (node (node (lf 31337759301641) (lf 134700106727444) (lf 31337759301641) (lf 31337759301641)) (node (lf 121510062301381) (lf 90164919877668) (lf 121510062301381) (lf 121510062301381)) (lf 3211535) (lf 1026919677798285336)) (node (node (lf 26940786663461) (lf 91264431472648) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332287348761) (lf 972885278631592004) (lf 53332287348761) (lf 53332287348761)) (lf 3473755) (lf 98962489376808)) (node (node (lf 99517816152213) (lf 87963749056524) (lf 99517816152213) (lf 99517816152213)) (lf 1099008066820260004) (lf 131951865233436) (lf 8486403092794760036404)) (node (node (lf 5033746499) (lf 747680004065935382) (lf 5033746499) (lf 5033746499)) (lf 13503516619794991923246) (lf 116561655005256) (lf 963880277863219272)))) (node (node (node (node (lf 42334217707533) (lf 9150620998433449492552) (lf 42334217707533) (lf 42334217707533)) (node (lf 15436677319) (lf 936831192845123606) (lf 15436677319) (lf 15436677319)) (lf 679987) (lf 131955623329876)) (node (node (lf 1286173) (lf 738671705165299720) (lf 1286173) (lf 1286173)) (node (lf 14027423944) (lf 7969849215037097885734) (lf 14027423944) (lf 14027423944)) (lf 3227943) (lf 116554675683352)) (node (node (lf 32438747504683) (lf 891817184522125320) (lf 32438747504683) (lf 32438747504683)) (lf 136354006221012) (lf 3309935) (lf 1026937269984591912)) (node (node (lf 855785096552530070) (lf 936849882931986444) (lf 855785096552530070) (lf 855785096552530070)) (lf 66527500755045) (lf 109962706092076) (lf 9150485880549023481910))) (node (node (node (lf 1812111379) (lf 1117009263874277460) (lf 1812111379) (lf 1812111379)) (node (lf 44535120437257) (lf 91262283989018) (lf 44535120437257) (lf 44535120437257)) (lf 7986798647) (lf 16643981408)) (node (node (lf 1318945) (lf 972859988789870600) (lf 1318945) (lf 1318945)) (node (lf 121510330785941) (lf 107759119401002) (lf 121510330785941) (lf 121510330785941)) (lf 3522869) (lf 1117018059967332376)) (node (node (lf 11812577444) (lf 114356189265928) (lf 11812577444) (lf 11812577444)) (lf 14832803997) (lf 327704) (lf 7379517379178834346028)) (node (node (lf 16711622839) (lf 81368826724372) (lf 16711622839) (lf 16711622839)) (lf 66528037642281) (lf 12080382004) (lf 8486403096093294919738))) (node (node (node (lf 1491095) (lf 1053967664244621408) (lf 1491095) (lf 1491095)) (node (lf 58829174317131) (lf 7969822190140798730272) (lf 58829174317131) (lf 58829174317131)) (lf 991345) (lf 1080949679992307736)) (node (node (lf 15302295717) (lf 90162772344840) (lf 15302295717) (lf 15302295717)) (node (lf 119311441649815) (lf 936849884542795832) (lf 119311441649815) (lf 119311441649815)) (lf 3342667) (lf 9150503880653881835548)) (node (node (lf 3691421747) (lf 82468338319372) (lf 3691421747) (lf 3691421747)) (lf 15504023779) (lf 98966515908636) (lf 8634112148975479734316)) (node (node (lf 12819325111) (lf 738671707715567636) (lf 12819325111) (lf 12819325111)) (lf 15906726117) (lf 136351656640566) (lf 918844281589432392))) (node (node (node (lf 31338296188949) (lf 134701180600356) (lf 31338296188949) (lf 31338296188949)) (node (lf 129757137731789) (lf 7969786163542802956324) (lf 129757137731789) (lf 129757137731789)) (lf 3227927) (lf 900822184887795736)) (node (node (lf 31339370061863) (lf 91266444738568) (lf 31339370061863) (lf 31339370061863)) (node (lf 53332287332425) (lf 936857581124190278) (lf 53332287332425) (lf 53332287332425)) (lf 3277151) (lf 1116992771199516712)) (node (node (lf 1098977826827436180) (lf 972865486348091404) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1892455) (lf 12214255656) (lf 8412670159695316156468)) (node (node (lf 55531042054213) (lf 82470351618070) (lf 55531042054213) (lf 55531042054213)) (lf 16040943847) (lf 126457259802696) (lf 981894676372734024))))) (node (node (node (node (node (lf 1409359877) (lf 9150566955237920948296) (lf 1409359877) (lf 1409359877)) (node (lf 125908377247941) (lf 7231862349700968775702) (lf 125908377247941) (lf 125908377247941)) (lf 132507192107185) (lf 119860458373196)) (node (node (lf 48932092911641) (lf 1744928776) (lf 48932092911641) (lf 48932092911641)) (node (lf 7449731147) (lf 936838889426518052) (lf 7449731147) (lf 7449731147)) (lf 3522841) (lf 954873077803057176)) (node (node (lf 57727112241161) (lf 107756703268872) (lf 57727112241161) (lf 57727112241161)) (lf 66526426865689) (lf 3424613) (lf 981894675969933352)) (node (node (lf 34638307581975) (lf 90166933094412) (lf 34638307581975) (lf 34638307581975)) (lf 65428391780423) (lf 14362001448) (lf 1035926877187604532))) (node (node (node (lf 253969) (lf 1080976068271931468) (lf 253969) (lf 253969)) (node (lf 44535120453701) (lf 855771894291628058) (lf 44535120453701) (lf 44535120453701)) (lf 1859763) (lf 126458199326806)) (node (node (lf 1279039888305635348) (lf 972858889278226440) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6107603027) (lf 828759092217905194) (lf 6107603027) (lf 6107603027)) (lf 3244331) (lf 117654187327512)) (node (node (lf 10994520702001000833058) (lf 107759119400968) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 52232909840411) (lf 3252619) (lf 128649974775848)) (node (node (lf 31339772813337) (lf 5903633724897170210836) (lf 31339772813337) (lf 31339772813337)) (lf 62129454243881) (lf 125355869110316) (lf 1026920777310273590))) (node (node (node (lf 46732801155093) (lf 1035945568885276758) (lf 46732801155093) (lf 46732801155093)) (node (lf 48933703852041) (lf 104457765732378) (lf 48933703852041) (lf 48933703852041)) (lf 8120901689) (lf 128658296356966)) (node (node (lf 2886000675) (lf 90162369609736) (lf 2886000675) (lf 2886000675)) (node (lf 9003002018649834406036) (lf 972874283515314224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3473723) (lf 85768349745180)) (node (node (lf 3288719403) (lf 738671705165299724) (lf 3288719403) (lf 3288719403)) (lf 105784551419033653416149022) (lf 13422362648) (lf 8633913990591875072044)) (node (node (lf 32439015923739) (lf 6493974571253223391252) (lf 32439015923739) (lf 32439015923739)) (lf 61030076604459) (lf 136351522422836) (lf 7896161328929044070458))) (node (node (node (lf 18143619768341) (lf 1117024657037197408) (lf 18143619768341) (lf 18143619768341)) (node (lf 12175328519692063694914) (lf 6789149506826970382372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3514795) (lf 131948911853592)) (node (node (lf 88858040197222780681601030) (lf 90166933094408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777753) (lf 972881980096708670) (lf 1777753) (lf 1777753)) (lf 3424597) (lf 1026906483659112476)) (node (node (lf 12550856883) (lf 91262015455244) (lf 12550856883) (lf 12550856883)) (lf 57731139018789) (lf 116558702215196) (lf 837768493180338228)) (node (node (lf 12819243169) (lf 7969849205141493235732) (lf 12819243169) (lf 12819243169)) (lf 16175177901) (lf 119859250413626) (lf 7896161336625625464904)))) (node (node (node (node (lf 188423) (lf 1080973869248675912) (lf 188423) (lf 188423)) (node (lf 125358554284229) (lf 972859988790034454) (lf 125358554284229) (lf 125358554284229)) (lf 132507124990128) (lf 128656551526476)) (node (node (lf 84628054252196339615170568) (lf 96760244568072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62127843418185) (lf 91266444771366) (lf 62127843418185) (lf 62127843418185)) (lf 3293467) (lf 1026930672914726936)) (node (node (lf 57728185999397) (lf 828759092217905160) (lf 57728185999397) (lf 57728185999397)) (lf 66526426767385) (lf 3359079) (lf 1053952271081603112)) (node (node (lf 101717107957927) (lf 4966400012) (lf 101717107957927) (lf 101717107957927)) (lf 131407143526567) (lf 15435874344) (lf 8412553067204515938358))) (node (node (node (lf 1140957193) (lf 8412679184486756958292) (lf 1140957193) (lf 1140957193)) (node (lf 57729796874311) (lf 972865486348091418) (lf 57729796874311) (lf 57729796874311)) (lf 2007269) (lf 128657491050586)) (node (node (lf 14765260957) (lf 747680004065902600) (lf 14765260957) (lf 14765260957)) (node (lf 1744981) (lf 972874282441244714) (lf 1744981) (lf 1744981)) (lf 3522861) (lf 1117010363385823256)) (node (node (lf 26941055131661) (lf 972886377069330440) (lf 26941055131661) (lf 26941055131661)) (lf 14899970267) (lf 3187075) (lf 1117018059967332392)) (node (node (lf 31339638497305) (lf 7010438369321756573716) (lf 31339638497305) (lf 31339638497305)) (lf 66528037642341) (lf 100067638165556) (lf 8486529194683838267446))) (node (node (node (lf 14228357269) (lf 9150666042126304673878) (lf 14228357269) (lf 14228357269)) (node (lf 119310502125765) (lf 101162049536026) (lf 119310502125765) (lf 119310502125765)) (lf 136905573990584) (lf 136355146301546)) (node (node (lf 55528894308389) (lf 108856348983304) (lf 55528894308389) (lf 55528894308389)) (node (lf 1761367) (lf 882806689014251576) (lf 1761367) (lf 1761367)) (lf 3309887) (lf 8412526031313100505116)) (node (node (lf 7449468971) (lf 891794094777597964) (lf 7449468971) (lf 7449468971)) (lf 6510338129) (lf 14630469656) (lf 8855337969871575646252)) (node (node (lf 12752216242) (lf 720657309206052884) (lf 12752216242) (lf 12752216242)) (lf 1630361895557480490) (lf 116560447045686) (lf 8855419042361449857082))) (node (node (node (lf 18143619768329) (lf 9150666050922397696102) (lf 18143619768329) (lf 18143619768329)) (node (lf 42336231399437) (lf 792723697592254500) (lf 42336231399437) (lf 42336231399437)) (lf 3227913) (lf 1116987273641295896)) (node (node (lf 1491111) (lf 855775192826560520) (lf 1491111) (lf 1491111)) (node (lf 48934106603545) (lf 107759119450180) (lf 48934106603545) (lf 48934106603545)) (lf 3359063) (lf 9150666010240467468316)) (node (node (lf 1387139475112869908) (lf 4966268940) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1603338648727093284) (lf 125354795368476) (lf 8043681235024925491252)) (node (node (lf 12752126112) (lf 972858890352525332) (lf 12752126112) (lf 12752126112)) (lf 8855504637150434525356) (lf 131953878499386) (lf 8634031099575349706824)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8855464086054305038408) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 98531217821735768159698950) (lf 7674728322658879438870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974899) (lf 14227865684)) (node (node (lf 50031738707987) (lf 675621309442588680) (lf 50031738707987) (lf 50031738707987)) (node (lf 101553901283135817486237712) (lf 828753595867791398) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244321) (lf 112156629106712)) (node (node (lf 57727649128457) (lf 936849882931986440) (lf 57727649128457) (lf 57727649128457)) (lf 136903762026697) (lf 3457387) (lf 1026932871938015272)) (node (node (lf 101717107859607) (lf 96764002959372) (lf 101717107859607) (lf 101717107859607)) (lf 127008761233574) (lf 98967589650476) (lf 900819987475267638))) (node (node (node (lf 2214731785) (lf 1026937269984690260) (lf 2214731785) (lf 2214731785)) (node (lf 57729259986953) (lf 792723697592205338) (lf 57729259986953) (lf 57729259986953)) (lf 8121147479) (lf 15435874400)) (node (node (lf 2080595991) (lf 891795194289242120) (lf 2080595991) (lf 2080595991)) (node (lf 1531270608053633044) (lf 101162049536042) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424565) (lf 128649974775832)) (node (node (lf 1351104630041640972) (lf 114354578604040) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14832853197) (lf 10469212167) (lf 1117024657037197352)) (node (node (lf 11511025036863824265240) (lf 747678904554307604) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 66527500738601) (lf 116560312827956) (lf 8043681238323460374586))) (node (node (node (lf 47832447000599) (lf 1117012562409160794) (lf 47832447000599) (lf 47832447000599)) (node (lf 118761216090310) (lf 738678302637850656) (lf 118761216090310) (lf 118761216090310)) (lf 1949918) (lf 85768349646872)) (node (node (lf 12081004709) (lf 972865486348091400) (lf 12081004709) (lf 12081004709)) (node (lf 119311441748167) (lf 936849882932133944) (lf 119311441748167) (lf 119311441748167)) (lf 3260743) (lf 8412616103305648078876)) (node (node (lf 16174686381) (lf 81370839941132) (lf 16174686381) (lf 16174686381)) (lf 7181492323) (lf 16107044888) (lf 1035922479141093420)) (node (node (lf 1564735) (lf 720657311219318804) (lf 1564735) (lf 1564735)) (lf 15839617250) (lf 126456051843126) (lf 1116994970223116346))) (node (node (node (lf 48929945346057) (lf 1103500665894404116) (lf 48929945346057) (lf 48929945346057)) (node (lf 130306155323589) (lf 972867685371428900) (lf 130306155323589) (lf 130306155323589)) (lf 3244303) (lf 1116991671687872536)) (node (node (lf 31338833174565) (lf 936839987327189000) (lf 31338833174565) (lf 31338833174565)) (node (lf 66526426882121) (lf 999906876395864132) (lf 66526426882121) (lf 66526426882121)) (lf 3490139) (lf 837769590141796392)) (node (node (lf 101716973625493) (lf 891800691847462924) (lf 101716973625493) (lf 101716973625493)) (lf 1099004218327990436) (lf 136349911810076) (lf 8855337974269622157364)) (node (node (lf 1613893) (lf 82466190868502) (lf 1613893) (lf 1613893)) (lf 132507192090855) (lf 117661166649416) (lf 8634040106774604464200)))) (node (node (node (node (lf 42334217674757) (lf 8855491107652069310536) (lf 42334217674757) (lf 42334217674757)) (node (lf 126458200129735) (lf 972859989864153110) (lf 126458200129735) (lf 126458200129735)) (lf 1666396739890462770) (lf 136353669906516)) (node (node (lf 18143888236565) (lf 747678904554258440) (lf 18143888236565) (lf 18143888236565)) (node (lf 16107839692) (lf 91266445033510) (lf 16107839692) (lf 16107839692)) (lf 3260711) (lf 1026937269984591896)) (node (node (lf 32438613270563) (lf 891820483057057800) (lf 32438613270563) (lf 32438613270563)) (lf 1117012018962530504) (lf 3482023) (lf 117654187327528)) (node (node (lf 828762948696850582) (lf 101162049536012) (lf 828762948696850582) (lf 828762948696850582)) (lf 57731273498697) (lf 112161729380396) (lf 954863183003811894))) (node (node (node (lf 1812127763) (lf 9150666041026793046100) (lf 1812127763) (lf 1812127763)) (node (lf 57730333745221) (lf 828753594659684378) (lf 57730333745221) (lf 57730333745221)) (lf 7986667575) (lf 126459138850916)) (node (node (lf 53328528777241) (lf 999881586956746760) (lf 53328528777241) (lf 53328528777241)) (node (lf 121510599237829) (lf 6979928106) (lf 121510599237829) (lf 121510599237829)) (lf 3359031) (lf 1080992560946429976)) (node (node (lf 129754184655012) (lf 118754235842568) (lf 129754184655012) (lf 129754184655012)) (lf 14832738461) (lf 11543085080) (lf 7379535393577343860780)) (node (node (lf 16711622837) (lf 936830091722440724) (lf 16711622837) (lf 16711622837)) (lf 62129453998121) (lf 125356405981236) (lf 8633977048683239768122))) (node (node (node (lf 1753239) (lf 1053968763756265568) (lf 1753239) (lf 1753239)) (node (lf 50032947060803) (lf 936836690403262496) (lf 50032947060803) (lf 50032947060803)) (lf 991329) (lf 1116978477548142616)) (node (node (lf 125356406571173) (lf 792723697592205320) (lf 125356406571173) (lf 125356406571173)) (node (lf 122609976631447) (lf 972878681561825336) (lf 122609976631447) (lf 122609976631447)) (lf 3490125) (lf 8412670146501176623132)) (node (node (lf 3959857203) (lf 936831191234035724) (lf 3959857203) (lf 3959857203)) (lf 15772459235) (lf 100066027552796) (lf 7379517383576880857140)) (node (node (lf 1564859) (lf 7674584206371291693076) (lf 1564859) (lf 1564859)) (lf 15906726093) (lf 109963645616186) (lf 8412634141893413404744))) (node (node (node (lf 31337759285257) (lf 1103500666968145956) (lf 31337759285257) (lf 31337759285257)) (node (lf 129757137707204) (lf 792723701350400036) (lf 129757137707204) (lf 129757137707204)) (lf 3277079) (lf 963872580610506776)) (node (node (lf 26940786663433) (lf 1071947978161569800) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526963769429) (lf 972886378143219782) (lf 66526963769429) (lf 66526963769429)) (lf 3318163) (lf 900822184887795752)) (node (node (lf 1098979476296204436) (lf 90162772344844) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 65428391796839) (lf 12482723880) (lf 9150539922645040398388)) (node (node (lf 55531042086981) (lf 6789122477532624715798) (lf 55531042086981) (lf 55531042086981)) (lf 131957436268774) (lf 128656283091016) (lf 8412697192288196706376))))) (node (node (node (node (node (lf 2483101701) (lf 1026930672914923592) (lf 2483101701) (lf 2483101701)) (node (lf 1026937276964864197) (lf 7969732112650693017622) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 132507191877809) (lf 13690994764)) (node (node (lf 48932092846089) (lf 90162369495048) (lf 48932092846089) (lf 48932092846089)) (node (lf 7449731143) (lf 972867686445547556) (lf 7449731143) (lf 7449731143)) (lf 3195163) (lf 963880277192015896)) (node (node (lf 26940786647049) (lf 108856349114376) (lf 26940786647049) (lf 26940786647049)) (lf 66526963769417) (lf 3457381) (lf 109957605818408)) (node (node (lf 93696104730989123407855654) (lf 828753594659684364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 61029808136231) (lf 14630469672) (lf 1080962874132398132))) (node (node (node (lf 385041) (lf 1117004865827766348) (lf 385041) (lf 385041)) (node (lf 57729259987013) (lf 891800691847462938) (lf 57729259987013) (lf 57729259987013)) (lf 1728691) (lf 136353804124246)) (node (node (lf 1279038238836817932) (lf 81370839941128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14430150867) (lf 882802288551657514) (lf 14430150867) (lf 14430150867)) (lf 3375405) (lf 1026938369496236056)) (node (node (lf 10994736874783114616866) (lf 1071964470836232200) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1558297154224275530) (lf 3408249) (lf 136347495694376)) (node (node (lf 66524279136309) (lf 6051207677487115059220) (lf 66524279136309) (lf 66524279136309)) (lf 66527500755017) (lf 128654404042796) (lf 1053942375477149750))) (node (node (node (lf 46732801187861) (lf 1053959967663194198) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729796874249) (lf 4966400026) (lf 57729796874249) (lf 57729796874249)) (lf 13872496543862660726840) (lf 131956831289446)) (node (node (lf 1351717) (lf 91262015455240) (lf 1351717) (lf 1351717)) (node (lf 9002984002601856041108) (lf 855785091249979448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3506491) (lf 6641602571436743295004)) (node (node (lf 3288719399) (lf 747678904554258444) (lf 3288719399) (lf 3288719399)) (lf 12913148743045081579550) (lf 13690830872) (lf 7527172396562072010796)) (node (node (lf 1414164371814629418) (lf 6789122476433113088020) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1630363545429098570) (lf 102266795671606) (lf 954865382027067450))) (node (node (node (lf 13745439023113) (lf 8855473108646722584676) (lf 13745439023113) (lf 13745439023113)) (node (lf 1679437) (lf 7010510435711887654948) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 136347495235608)) (node (node (lf 88859811084653856798556166) (lf 91262283989000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53332287348821) (lf 7674737355146901635140) (lf 53332287348821) (lf 53332287348821)) (lf 3473749) (lf 1053928081825988636)) (node (node (lf 102266796671155) (lf 2818785292) (lf 102266796671155) (lf 102266796671155)) (lf 1603338648727339076) (lf 117658213859356) (lf 7527172400960118521908)) (node (node (lf 12416589985) (lf 882786895791685652) (lf 12416589985) (lf 12416589985)) (lf 15906676941) (lf 12483035194) (lf 954873078608461896)))) (node (node (node (node (lf 319495) (lf 1117002666804510792) (lf 319495) (lf 319495)) (node (lf 125358554316997) (lf 7969822184643240591382) (lf 125358554316997) (lf 125358554316997)) (lf 132506990543024) (lf 136353133035596)) (node (node (lf 84628054252200188107194376) (lf 107756703023112) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62128917192781) (lf 6789194543922755797030) (lf 62128917192781) (lf 62128917192781)) (lf 3326235) (lf 1053952271081603096)) (node (node (lf 57727112224777) (lf 96764002959368) (lf 57727112224777) (lf 57727112224777)) (lf 119311441764553) (lf 3178857) (lf 1080973869248479272)) (node (node (lf 101717107957911) (lf 118753161723916) (lf 101717107957911) (lf 101717107957911)) (lf 127008828350631) (lf 15704342568) (lf 7527172402059630149686))) (node (node (node (lf 2214731789) (lf 8634040113371674230868) (lf 2214731789) (lf 2214731789)) (node (lf 44535120453641) (lf 1071944679626637338) (lf 44535120453641) (lf 44535120453641)) (lf 2007253) (lf 131956025983066)) (node (node (lf 14765236372) (lf 82466190835720) (lf 14765236372) (lf 14765236372)) (node (lf 48933972369477) (lf 96764002959402) (lf 48933972369477) (lf 48933972369477)) (lf 3211569) (lf 119853210615832)) (node (node (lf 24741897609229) (lf 999907975236206600) (lf 24741897609229) (lf 24741897609229)) (lf 14765744338) (lf 3219847) (lf 1117019159478976552)) (node (node (lf 66524279119913) (lf 7969669061156398088212) (lf 66524279119913) (lf 66524279119913)) (lf 62129454227529) (lf 102266661453876) (lf 7527172404258653405242))) (node (node (node (lf 14228553877) (lf 1026940568519573594) (lf 14228553877) (lf 14228553877)) (node (lf 119311039013063) (lf 936853181466918938) (lf 119311039013063) (lf 119311039013063)) (lf 1941725) (lf 136355548954736)) (node (node (lf 55528894341157) (lf 118753161592840) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232641372183) (lf 7674737348549831868472) (lf 52232641372183) (lf 52232641372183)) (lf 3350935) (lf 9150395794262824747036)) (node (node (lf 1450033) (lf 81368826675212) (lf 1450033) (lf 1450033)) (lf 1859683) (lf 786456) (lf 9150485875051465343020)) (node (node (lf 12752216242) (lf 7674566191972782178324) (lf 12752216242) (lf 12752216242)) (lf 130857723322594) (lf 119858981978166) (lf 1026922976333529146))) (node (node (node (lf 31338296188951) (lf 9150666053121420951658) (lf 31338296188951) (lf 31338296188951)) (node (lf 44535388872717) (lf 828752495148089380) (lf 44535388872717) (lf 44535388872717)) (lf 3260681) (lf 963869282075574296)) (node (node (lf 1884327) (lf 882796790993436680) (lf 1884327) (lf 1884327)) (node (lf 53332287348809) (lf 7969930296323065118788) (lf 53332287348809) (lf 53332287348809)) (lf 3359067) (lf 94564442800168)) (node (node (lf 1387137825643986964) (lf 114354578210828) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 125909316706469) (lf 126454307012636) (lf 900818887963639860)) (node (node (lf 12349472928) (lf 720658405899059222) (lf 12349472928) (lf 12349472928)) (lf 1957999) (lf 136351925076026) (lf 8855392028460266979400)))) (node (node (node (node (lf 79791760533807327459983364) (lf 9150611991234194735176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127008023060679) (lf 882787997316579350) (lf 127008023060679) (lf 127008023060679)) (lf 811091) (lf 126458065109076)) (node (node (lf 10404224882845128286226) (lf 81365605449736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132505178579145) (lf 828753597881057318) (lf 132505178579145) (lf 132505178579145)) (lf 3195173) (lf 1080976068271767576)) (node (node (lf 57728185999369) (lf 972878680487821320) (lf 57728185999369) (lf 57728185999369)) (lf 1117012018962530504) (lf 3244399) (lf 1117004865827602472)) (node (node (lf 105015642742935) (lf 882806686598234124) (lf 105015642742935) (lf 105015642742935)) (lf 130857387475110) (lf 100067101294636) (lf 8412616117599299239990))) (node (node (node (lf 3288473609) (lf 1053958868151566420) (lf 3288473609) (lf 3288473609)) (node (lf 48933703852101) (lf 828752495148040218) (lf 48933703852101) (lf 48933703852101)) (lf 8121147447) (lf 15704342624)) (node (node (lf 4228112411) (lf 82468338319368) (lf 4228112411) (lf 4228112411)) (node (lf 1531272257522401300) (lf 104458571202602) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3473717) (lf 131948912312344)) (node (node (lf 1351106279510409228) (lf 6979928072) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14832853149) (lf 16643981319) (lf 7822230229749414133804)) (node (node (lf 12416639157) (lf 81366679240724) (lf 12416639157) (lf 12416639157)) (lf 57731139051561) (lf 117659824472116) (lf 900822186498523194))) (node (node (node (lf 84022336846697872777953286) (lf 9150666044325327929434) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 118761216090308) (lf 87965896622112) (lf 118761216090308) (lf 118761216090308)) (lf 1949886) (lf 1026906483658555416)) (node (node (lf 125356406571173) (lf 87967909806088) (lf 125356406571173) (lf 125356406571173)) (node (lf 122610110881991) (lf 101162049683512) (lf 122610110881991) (lf 122610110881991)) (lf 3293511) (lf 8855337961075482624028)) (node (node (lf 16107577516) (lf 82465117093900) (lf 16107577516) (lf 16107577516)) (lf 7181459523) (lf 16643981336) (lf 1053936877919010860)) (node (node (lf 11732412989545260630046) (lf 6125057704176870785044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15973834978) (lf 128655075131446) (lf 7822338331533634011208))) (node (node (node (lf 48932092846103) (lf 134700912082970) (lf 48932092846103) (lf 48932092846103)) (node (lf 120960239378628) (lf 90166933143588) (lf 120960239378628) (lf 120960239378628)) (lf 3260687) (lf 900819985864507416)) (node (node (lf 22542605918217) (lf 972868784883023880) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106505241) (lf 1071964470836527172) (lf 48934106505241) (lf 48934106505241)) (lf 3211615) (lf 954863182198259752)) (node (node (lf 1098979476296319140) (lf 87965896540172) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9003074083391570215076) (lf 11543085096) (lf 9150485879449511854132)) (node (node (lf 46734412161093) (lf 855766396733440022) (lf 46734412161093) (lf 46734412161093)) (lf 16175194347) (lf 119860189937736) (lf 8855401035659521736776)))) (node (node (node (node (lf 42334217805837) (lf 9150639012831959007304) (lf 42334217805837) (lf 42334217805837)) (node (lf 126458200129735) (lf 747685501624123418) (lf 126458200129735) (lf 126458200129735)) (lf 2007267) (lf 119861129461846)) (node (node (lf 18143888236557) (lf 792714901499052040) (lf 18143888236557) (lf 18143888236557)) (node (lf 16107839688) (lf 936839988938145830) (lf 16107839688) (lf 16107839688)) (lf 3309863) (lf 1053958868151468056)) (node (node (lf 58827831877675) (lf 107757106135048) (lf 58827831877675) (lf 58827831877675)) (lf 136354006221000) (lf 3359091) (lf 1117012562409111592)) (node (node (lf 855784546461073558) (lf 972885277557686284) (lf 855784546461073558) (lf 855784546461073558)) (lf 57731273498665) (lf 116559775957036) (lf 963870382258569270))) (node (node (node (lf 1220629) (lf 981902372954128470) (lf 1220629) (lf 1220629)) (node (lf 48933166948361) (lf 936839987327189018) (lf 48933166948361) (lf 48933166948361)) (lf 2039929) (lf 128658162139236)) (node (node (lf 10625473221738958618640) (lf 82470351585288) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119311307415701) (lf 118754235842602) (lf 119311307415701) (lf 119311307415701)) (lf 3277113) (lf 1117021358502264856)) (node (node (lf 15839133869) (lf 130849266532360) (lf 15839133869) (lf 15839133869)) (lf 995415378645057692) (lf 12080021528) (lf 7527109346167288709164)) (node (node (lf 136351858475188) (lf 972858889278275604) (lf 136351858475188) (lf 136351858475188)) (lf 66527500509225) (lf 126455917625396) (lf 8855337977568157040698))) (node (node (node (lf 14362787991) (lf 1080990361923141728) (lf 14362787991) (lf 14362787991)) (node (lf 58829040083011) (lf 972865487422292000) (lf 58829040083011) (lf 58829040083011)) (lf 925793) (lf 109955994943512)) (node (node (lf 1368103) (lf 828752495148040200) (lf 1368103) (lf 1368103)) (node (lf 122609976533143) (lf 999900279326097464) (lf 122609976533143) (lf 122609976533143)) (lf 3244369) (lf 9150539909450900865052)) (node (node (lf 3959873587) (lf 972859988789870604) (lf 3959873587) (lf 3959873587)) (lf 15772475619) (lf 102265050841116) (lf 7379535397975390371892)) (node (node (lf 1564855) (lf 7969741118750436147220) (lf 1564855) (lf 1564855)) (lf 15906726061) (lf 112162668904506) (lf 8486421118188385828936))) (node (node (node (lf 48932092846101) (lf 1103500669115629636) (lf 48932092846101) (lf 48932092846101)) (node (lf 5436465227) (lf 7231952429390097743908) (lf 5436465227) (lf 5436465227)) (lf 3293463) (lf 102261024309272)) (node (node (lf 57727649128487) (lf 96760244813832) (lf 57727649128487) (lf 57727649128487)) (node (lf 53332287332377) (lf 114356189265994) (lf 53332287332377) (lf 53332287332377)) (lf 3514795) (lf 102261024309288)) (node (node (lf 1499191) (lf 792723697592205324) (lf 1499191) (lf 1499191)) (lf 61029942616135) (lf 13422362664) (lf 963869282746941492)) (node (node (lf 117111747322053) (lf 7969714098252183502870) (lf 117111747322053) (lf 117111747322053)) (lf 1974385) (lf 136352864600136) (lf 8486484168583169130568))))))
set_option maxRecDepth 524288 in
private def p16110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fc307863b0c9e0a740f0828f149e28fc0c289f8944702bc0ba81be93ef04ec0a081e713e3113c05648c58b262eac4f88a31118927c6094852501b202bc282833d066e19343078631023e098452348c58252231429280d9015614140f1864d023e29124abc1a113ee04a44ab89f1018e126c2e2817501b21414326811f148a078c5cb49f192ae27dc07688c58b26155c5d58963147227c451988c5025a07840f1806d14452eae06586430a0a193408f8ba9919203dc51d495793ee176c4ab80ed0b2628c406586430a0a19345d4811f147527de2ed815f0b562eac4fb4a31946206144f84bab8b56176c2ab89570276079c07685931752287c463806d13e52ea60c288a901ee27c24abc0ed03aa026c2ed81bf02ea2e9c0f38ba5030a268c4f780a312ad2e9e06081ec93ef072426184d10aae27dc09f813b07d20f941ef80c70c86193c326835306d228961d8859293ef07840f389f7144a01b44654ba5943e26d4051896492df193c31d860f053a25ba5d1c3e5027d2e8608f81cb079214542624b9f966e18ea5cecb95166d25be147801f12dd2e6e28383669733032c5b84b9792ce288405189b6972b113c0aa813e972702443164b9185560d241984b8f876a0eb42c84b8d88ba18da5c5c45d0b452e0622e845b0c712dfe5bf8b810b592e165c289be971306a42c44b87886211425c2ca2d014625c25c1c45d0c512e060d7857a96ff069c0d4857896fb0a7c13d4b7b88ba15aa028c431085e01425bcc2ab065d2dde22e85ba92f7028c04e896e8e3711742f34713814225ea15cc0ef01da03640ab80d507c20d6c1b8816108a210a40bc82b9015201320fcc71b0e2607e438141118222243c0808a908223044c07d811111f52dd61d983ad10310e861d083a7073620525b9c35306d5252e135826912950e2e16b84550716086a010c26b0041025e05a803d012d11ae000846a824b030c0978124850f0a1c1bf821283b7076c0b281cc96e30d441b44b6f85460b9c1594b6d85520b0a5b5c31105892da61ec845096cf0d9c268851296cb12ec0b54b63884a0dda162c33305520b125b0c2a905912d7e10282c896bb0a9c1634b5b854e0b121e7c35d079d0cae19a832a96b301240bd4b1582c62c525abc33d01592d5619a832e96a7093410c4b5182ea036a5a7c431085a036a5a6c40707f92d2e155832a96930fac13e450587b614125a3c407053d2d161c5842896870d842144b41867210bc2284b3f8676114259ec4c9009d2cee27284f1064d2ce60b08176966f117c3274b2d87ba0f52588c35d06e114ce1ec83d387ee0f4a297c40908a114a60e180b7012d148e1f281408a3f0d7c1ea451d861e0a9c596451b87c6114228cc3df028114161ae83d489ff0f641ea40bf817e039225fc42b08a1129619c8450893b11a4072449582f203520dac495094902fe24e84bf0369005e05f801689930cec0564495892a0392115c4a309910856122822a8033002c00c40158016005200bc00b002d084e00882128423004410840eb80220852074c00f01d5016600780e8801b003402c4057801a015a224c42b0891139629484e489a314a428244bb89a212ea256c4d109591216268848489d313fc27444dd89fe1372249c4ff0925145628e85148a0f147428344618a661182288c5330a211436299850c89fb13f428d44fb8a3213ea25fc519097d00062978000892f14bc24b441d8a461072230c51f08390006230800083af070c05b814b03ad039600780e486e710b41b9417b886205ea162c42f05890dc6216837086f310b41bc4375885a0dd21bbc42d06ed0b2e21782ca858f10bc16342c3885e0b0a164c42f059105e6218817882fb10c40be4177886205da3a0c43116211cfe09a84b70957147425544db87ce1142224c3130891133e267809f013a253a267c9770142273223bc4cf09b500ae23b802a89b31d04130873e81cb052407244cb8a5e1362011c0030045076628c84cb03b12c9e0e181d688f711ec2444473800200ac2398460899b0b6402e448d899a13f4246446d964e2c8a05fc46d017d14c60e18124894312dc28e84a089c714c42714b3582ba05b2591c15d02d514960ba80d48937057459144958a4a126a236c4950a4a11b2599c00d00562ccc02c4b2382d62c8c0e444c18a661302238c52f08e1127e20e849f0a01128e29784a281cf003c073447588ea00aa269c52509a5039e06280e688f7149423d4b3388f6149423a4499832203b2245c519091511a623484988a5b14b424c44878a5e121a239c52f08e511a62968468893f14cc28f446388c6127a072c0c501c92cc607d8388965f0fe422b4b2d885e07fc19c82c296472c8c260444d885e0c442264b2b88560c542244b2981220292593c527096714c42594b25886205840bc44bd8a6612f2591c5330961148615282b289df01540c444e58a421072248c491090714a4272444b8856112a232c4650905119e23384ef064d2c8619481c909eb13d427f84c6963f14cc2774b1d8856112258dc4e109db14cc2764b19892212d629484b4962f0a8c1584b1583ba073a589cb13127208b44964b13845624ec118892a8457090c115893088fb146423e4b1182c605da587c17500952c36215844c8497092c10d4b0b88422c2619e8450960f09841e545038a62140a582c0ed0729209e1468291104d) (ReplayFast.packedGroup 6 0x78c05280890b5e15e418a80d50b2a152406585bd0a0a170408f854b08a20cf419b85b30b7209844c681311551152e2dd83e707c216cc14e85c3051e0544555431583ce159c09f4089837a28d40f181e708560684044833b0b6a1144057803f062a159c2cc85a10b462cd425b851508be16a41f083e307b2115c2d2859d0a96169a2b3c9f708cb0fa406d431582b604a406a816d096e1454232856708be0c542f683e107c60f6422b85e90bbe17ac2a5c3ef06a609841e343158a9616441f183d908ae160418a858e8acf179c2c4854b819215264fc85410386299c47080fd14f115065388a03030a2982232c5e508ca18a2277c3b106d1119622f862f07c20f6422b862b0c5a0fbc0c4c353023e0f22044ca350176013c057844f067a0cdc09f80d50112161c309854d0b42011406489a713ae06144ec408982b602242a185e1149e179a044c15b09de12e40c4846509d2153c2c486150b46011415280c901120acc03a89a689df2cd40b584ef008a14ec064853c89df160c064859e831312dc28a818909de0114300859f08be186c1e98457062a1862277c4b1163e15242a382a508be15541e984590aa60d041308326831312e427481890a7615242a3853d054a032415a89db04da25120c4c4b909d2119425884bd011206241e585830b3e184400980c90be6269c189861e87970bfc29040a58b8e15042d685d102ba02940b684b70972145427483cb009e173405782ff066e0acc15285ce879710ac19d85b508a2173c22f85d907c60f641f284570b96175c2cb831587de098408f83ca814b00fc02280af06761732035c0ed037a016c27780a5062a01ac2a080410b5901ae2da81bd00960684035853f0a8614ec2a680910b6e152c2b380c1174916de29d89f3115204144fd4567830a03dc24d454b918e22140c280a31196078c461434386222c72035c5b5008216bc2bc85b901220d0c02a806b00ce16dc18888ce868722a40098b2b0b610296277805b014a0c562ae85390ab20c5458e418982be062218ac5b50ad20c5418885610ace0d2c2b5801300aa0d0c45e40a589de16d40de804b01da068402d80a50a96189c2a145b58666255a2a5c0a5037a012c076805b0b6a15f42f380c1017a152a2dac0a509de06f402580ed00b616d402a80c10bc626c42a580910b0a2dac2c345e3817a01c4036862106222292052c4ef037a012c0d0805b0b8e15042d6857b0b6a05740b684b908ca124c2f180a5017a1742052c0a5011e024400985cf0b920c5416245e385ca01c416280a50122173a277c1bd0096068402d855f09de171c2a0855d0b5a17340ae816d0972119427485b50182178c07682a1054a173c5aa88c50ba116d64d4894103c626b22afc55f0b6a14fc02385488b6b010c02085b48abf14e42ad80450ac913be27781bd009603b402d85650182157a0c4c43d00aa26a40c4455f8b0615242a580bd0c2913be0de804b01da068402d84ef0abe14e42ad855902be05b425884b9097a13a4060854b112e225402a80710ace0acc1528b910ad1225e0af806d010626a40c484130565152e4e08899134a061407e89c903c22712277c1bd0096068427785af0afa056c0b684b908ca13a42a5461f8c3e01d40c289de8113022445181851139178e159807100ea22622a5c5430bce030417f80bd16de023c4e885e300260c4c2ee44ef837a012c07681a100b6152c31384ef018225044a183131346024444b806d1361268e2c386290bee02f400988989287250c048862905fe02f44e84943912e01d45c249419346250404f89a48c3f228c03a89e489df057c4a1816d096213bc4d48055030a187c04889b4935326a40e189a2928716e42db809100aa268a277c15f097a13040e480910c3e10f4277462782be14fc2a6816d012212c44d189b5098206140e4454b837a03b44a18b79065a0cbc1a082a102be012c0d080c113aa189c0b684b909d22dbc15982ff0a9527562a78a070c41250e0af804b03420cd406089430a9e16ec0b684b909d22e4431089cd85460bb4159494382be03b40d0862702da12e423284e916de23145c8854a918b068417f80bd011e0adc4e08943139a09b44ea81050b01189e2bc8a0d0a7d0dde02d85ef118a0ddc2ba80910c62189c199863b0c3a01342ab80c101da164c0218a0d817a270444c810513a9189e2f7805b118a0ddc2ba80910c62176c5bc832d065e189c1a082a1055218742ab8a07887a0154176804305a22c6c15943778bb60ddc0768a230c76281c5ce85aa940f0cdc318833d0c1e04a429280d9015614140f1864d12bf047c1308a07156d0dde2ed89f70b5603b44af844f06760cf419b861d0c1e18c431d82a5141a2eac01f8557037e0bfc0bd82b1084a07d40fe83770c852eae15282b305fe155a545c26114e528360af84e10982117c32783d30c9a047c13081c7140f282c0c28a8a92bf176c4fb85ab015e06fc31d84310092114430e895f16f218c422f864f07c20f8c1ec8643041e183c32681fd023e098455c495f8aae18ec30e82ff0c4e0c6c02a895f140e04bc5064b9588be193c1f083e307b2190c307864d167b0d4c08f82610799293e15282ff008a28fe159816d147312ec2754a35967a02aa518c131148127e64b18a33025a28d24abc2a9065d23164ab85750bb603b446285ab13ee288c227833d172a)) (q (ReplayFast.packedGroup 6 0xf4c31d8b3701f60f4c30e806b06d618ec2d5831500a2016c1f1840704f60cd419e86310aea02442ae815f023e292452189f5069a0604590440787c618741b585ab052e17fc17d80ed08121414326840705620acc0fa803f06e20de42128494880f047c0af84e709c2145426084070a8110262c985ff0c3a16ac321820d01b207ec2a4440787de047c2b5436b85420a945aa863080d703ec1e985ab062a01ac14e85330c9a047c307861d02be0144204840706d6053c09984a7098215060e384d183aa115a1b5c40d07c207a432181d503fa0d4c0e3836b09a2130a203c11f00a20fbc2038571026a007c2ba81e903aa114c0e38541098a18c428a8b06881303ec204855d8a661932204c0fb0c1e18742d5831500a2016c08f855d07c21024321820f03fa2a9c098898a8abb031c2d580ed0b26157406483730b8a16b6212817680d7016c02880fb062a0f4c2d5863b01da117c32785930aba14141f0864d0816103c08f814f0ae201ac099810d01f22a222b8c3ef094e14442b5c3c906aa0fe4324455d8b26183c30e85ab0c86083c06c81fd0a93032c53f8a05030629a22a0c33706591086210895d04d22562210c26b04da28521e9c05108950c5607d80510896176a07dc45d0ba201445c5845d062a03ec2b585b507a62e04299863687a718a40488540862b01445c5845d01f60c542b58615170214cc31b811f0a820244314832f084211441f083e30c66083c30381fd003e262a18ac0511716117407d844f00a215ac1e983350c5202442a083150c6d150608f8b8914850f4e0288b890ad6181c00f86151312047c5c685050c66083c0fe899681f7174407d86150ba2057c21b854f03560c141e9844f067a0cdc3038629054a150431b811f04c22ac22a0c50507aa18cc1a781fd0a6b1074249c4e905610f4e30a854f060a17440d5815f086e10fc057803f009e10c41e98633092618dc22883d91701124e30a811f06a62acc18d8b790c520a94159842389d210721e9cb8106ef0f8422840fb885e16d419d8629015e01242a781ab01f6141431b811f1562098426d860681f716ec31980dd08b6033c31c8a6f023e11441ec863680d72ad454680fb01ea04ca028c06b06ee01445c5825f82f62e0212ec369030b141c25b417b82aa2e8a0a3c15b02d90146035837700a21c6a053c25904ba11ca028c06b06ee016c0bd805107a6029c2ac81470ae601342da83390b0e1604048801f12cd051e2ac81e703c6051c04884230b0d029e09481850a4a03040534185830a03b4530825f14da03fc53b425f946603b40f081e70a8106160768ba9030a239c0878a8c830b03dc12f88af111607840f3890311a2061404f855c88470ccc02680c10ae5107e22e858887a701440358377023e113c5c6831587a62e02028c05b00d60ddc18a8050828f03b44fa8a3b148229144648185028d0c560bd80c084bf03dc07988fe828f03f42bd40e188b6192a028c05b00d60ddc0bd8129062a124c0288525014f15cc5bd4051970215c418a8423092603b402883e307c22e34053854914da107c539897d14c2295450181470aba14d42ac856304b6097c00d801d016600f407084728ae30c5424980ed025207840ab805107c20f8c05385490a83150420f855c8a93032c2ac85890a76160405e801f12e5029e07685d30ada029c2b944238252108a249c129023e15c424984238a92055c2114493823e2e32211c423092615261ec805089271414249854907ba01422a4c56301221812249c4930a9218aa211c32f065a108c1eb845303d915c606c850517190c5609485b7023e0c542d689f901b2149428285530ae218dc05e89ef1362019c46143158252055c02883e307b20f8430685710b1e036418a863e8b6f03b4094887912ce27d451d8a470b6e28cc0988a4103c2055c2978051148a0f8c524818504d6172a2dbca210a4a15cc4db80650a7116b6097812b12d1167e2cf80c9019e162a2cfc579019616f22cbc35306d1164608f8573972e15cc04f80a1138515ce5cb8949013a25ca20fc97d013e2952028c451084210c420f8051169e0cbc1ea85970ae616e431685910b0d165e5a784310ab615642b885918192047c43d4573812221c443980a310ed152624985690c5e161c00f8151019625fa249c493098f116c2b944938122007c4fc89690256259a18ac01f0196258a053c1290a4a01342da8549007e029c0f0815707c20f64304862b12be18fa053c54903da0754053850507b218242b6858b0c56190400f809102a225a2053c0a7023e15c42c7860d062a007c4fc896501ee2212053c15f038e131c24980a707c2116c2c840a78ada029c31545918ae618bc053c091014e28c44fc454982520f9c1ee83e302ae152c2a4856788b619022a5c45b0b21152606589f9062a047c53688db01fa298218acb930ae105ee0df843101da05ec044833d16ae288c0f381e308a20f9c22e85d10b1218cc065854882f706fc0768129062a113c19d8337014a152c05581e302f611742e8862912be18da0bdc50507aa0364212817a8a9700fc292845d0a9e17443148305086e057c1528b81056613841e984610c6e0d3c1a983730c650c560df843101da02b451181e703c6114422e85d10b121524065863307c22e02052c45d0c29022622e860680d7068402d842b037a03b40358a3503ce) (ReplayFast.packedGroup 6 0xbba088c111022e044c08188e886070c0c547810512190f560ae815b0f150c0e07f811511d50bb61ef83d485d31a7c17686a905d21a3a176c30305da1fd234fc82f0d3e0bdc3f6487790ee05aa171c05b05c50f1e1a983c690db0e7443649d987660ed41d6870e93af056c4db49c383fa275a249c04f015d04de4e1813683f707ec1d7849293af07ec3f148438d660be442146a785e20c2c35349d593aa05aa33cc1b30cf106ae33181ab0df1255e1878b5a912b07f44ab88948d4b0c1417586a493ab06145b944fb83fa07ec3ed446788ce1402211c42305690d1601584fb068927361a5845882db056c0d2804502d927260dc844a938f0f8c25f49c586a60f2209ac1350b2e270e256850a936f033c08e4481896612021c4c0e3071113b627683c68fcb056c0d28a4e81270a8c04942ef85de1f9417986848d331a643f982ed0d150c2618487f093630fbc1a0845489a30fbc268469985d20c0c35242ef85de0c2434c497d82b603244be49ad86820f1c1f7845484ab085c12a49ab86b60dd24d4c3e10c7123461f083788eff10b41ad842888d30d2423446718ce20bea180c2fd06020c14345467185fe0c0c40742fb8d721a4c17d86a285eb0bd446886870d46227441842f585ea1dfc33842f5905620ec17a87e68eff0bac18087f28ce3203c174884a8cdf19bc33882f90efd19be18582f10cdd269e1a589028d0f0c2c17883070d0d26964d282f9061a1fca4d2c68b05ea1a924d1c1dd03a11e7e21a84370f3d0dde216837693170d6c10d498984320e52496c3e712592576067895c894b10bc252498184ba05c2249c4130926142227ec4fd09ad25fe02282b292fb068c0b5495792ae142243dc0c703ea21ea4bac2e5163925c60ad816a92df06140b8496b86322c724b4c44306d1023e2758485011d259602a84eb090a022a4b1c0c90e41257e0d0844a92bb0334377495985fa210a4abc4e9056d25260fe8b16928b0bac423478d966a05b40ad878c92870efc1d3872892832504403830d0d652506183830b0d1924d649a845f08b620ea49ac83908ba20f2496c2010749243e29384b309c605b420d82b29207077422c48cf86a600e2257c2ff119d0856257821491c313942894859874e216232ac045008e195243dc87b056d234617d82fd05ce1fe2467c2fb05ce1a1a465c2f10d3122a61cc811a8ce7052c59342898512232a000c00f000118fe11a863e846708cc3394495885e1252298c39b16e913be0a5853088df0e645b84469866e2d2a011c02d00450f3e1ed83ce80b3033c09a4057808a273201cc0cd09dd00a618782c2804f077c22b4025873e2e6200ac35d07b60dca002c18300e6040401c8005004e015c014802500b211a400a4027800a040423f847d08c611bc02c80271151073e0b181ce81d30314074489795ae2b841e28ab4912b07f45b94713912e1c4c516407f80fe2252462c3af11890ee61d783a3077221a2465c22f0db91b561ad8392895f12bc5894215895e24ec10a893c8caf1dc43f480470da912be25786569193231440b83bb0e1123161de83b90e591c060fe81fb0e0122f61cc83af075a206a1d0c81707422042454c07d0029228e4528073135d11ce01e80b508e5227617682f305f220ea158c2a5056108a61148af0912f028c04e89708dbb1b7411d824115f50006062800091270ce415382c88c7f08b431f46dd8dba2b9a442c3e1074921ee27584bb02e121e605480c08ce719cc574824915d519ce11f8672846708a411a823315e521de0c2836c895f08cc11a822f1605039e0a480e6892f125c25746cd8d9a24b2439c3fb08ad21c649a826d11251b761238aea8d9b248c113893c8ce7090457e46578cae09141238afc8caf2be41248afa8c7f089c490463986b60dca079c0f311f518be2188b088c570ce45ad46278c4e289c05089748c4f028c04e896a8c3f0a9c19c8b5e8c37088c190461986a20d9a309c15503dd18260dd844a8c0306f422545e987d211422f1c045056d046e08d8b708bc322ac03b88d28bb301bc44a45d780ca22ca2e8c5d1010201b403c89aa8ba317444e3807313491746033807d13f903ce079890e8b9f03fc46e45cd808a2cd425c84e91399171e51c8b348b87055406a45b787d2034c2b8cb6302ed15ae1ad8394894b0f8c252455d808225022a4c04f0096150619d82c2801b02d401e800c8a6f078c0e640e9829203a2276c51509e5137628884b0898b131426e8657008a1b7226ec041008e1a72262c6730d9a010c3bd44a787f2115224ac2a70851094e110825288270d4c1b344098826105451f440783be11621d2c35b06e109c613884dd0a110dae1a98b67078d0d361a985010a220f1a18ac3eb027d0b4632483a50b25060600d817b00a2112c0c08b810c9d060622d80510896117c31d411d86a60da408dcb650a1503ee1f480d30281006e00d83d3014f1c6c2f7409389c213b4168406b8086273200dc31502be03ec028805b07a616ac31d806b085e16d4318834d0c1e006c326811f04c2282c4c68ab10302007c0e38575098a0cec22885151729006e07d83d300a20c54035834d0c1e16d431885ab0a6e1414321836b0aea0cec05780490aae171406e80cf034a28dc4c08a8114de024c04a801d0036046c08e80a686d70244299896e869b18ec19c842f08be146c327406b81f6))) (q (q (ReplayFast.packedGroup 6 0x7640ab80fb07d218240ed86390b2617142f780c70aae06b408c84a11645076601581cf02a2053c282842d07c222144d481f5018e05ec06a860903b606dc0b0864d0b5617bc0bc8133007e12a4228877f09060aec15082b50c3905460a889a902f6141406a89c9162a19342c985ef0b56047c47f8113036e24020a8c50503b603ac304864d0b26193c2f785ab02a2047c47f41d7920e0e0c47341cf934606020dcc2d10c9d03fe31388ba81e3083c078888702562232078c12d025e2372075c3e9027d030e025805b0b96180c2b185470b6601542ae40858156276c4f38365010a253a04cc94b04ee0262059c56f0ada0e7c2ac409993ba27844a8892f13d1018e17f861c805700ac19680b300c627e41bf838302fe112c0dc80ef01b6236447388c7111223f4061812f013223b40eb822b09dd02660c98453115a098c47c40638c121922018c5cf11b100ae19680b301e200ac01888e711e6161447e828103e60dfc0a683f30c7a191428b853309a6191c1d7821280630e0c31e86490baa2c7401882cd00c602642a88055115e22dc4608149050207cc1e283f309fa0a1a018c3830c7a189422483110bf6083411383af120a247c4938149050207cc1e280ea805700ac1c1863d0c9200c43128449039d00c61c185d5059a018c04c855100aa220c45788b7050207cc10984d709a6118c26f80e7076203fc32388b10a662d3445c803304d60a52015c0f1005619242ea8b1d0062189403188ad00aa15420e7c5fb01330edc2c6403188920c442fd820d044e23ba015c0f10056016c456402b81e223cc0f982811112231c4738011007a02d413188f908a623b40a581c3039e0b341a583230132123c2458477005609940188033078623a45a688f4839f239c46388ed0386052c05a803d11e608440e78223121a076426a41cf91ce231c47681c3039e0e7411882270c86188c47b88ef062208320e7c5ff0b9217d42ee8b1d039e0c442fc85450b621f942f9421191e607cc14088c70132122424784d308ee0842131c8c7016a23cc0f98281059e0c941a384f909ee134c26582118422098c111822704ce082c477458591ce0f1447e457b83a2277a196c32d165e0e4c22581bb03a201421c9c3930c850cb6196844b0af6077c2ed457b82fe0cb4225864303ba006c0bd8392865b0cb40dd81dd00a10e5e2d4864b023e17b2196c643065a0fe41c9ca250c9d0cb624c8396841f222c46d813111fd02ce4948907119a15ec2c28643065a113c28f85d30c9a0f144998453016618c42da8335041e1872196c32d0726114c2e9432d865a23322e9c8cd120e246c0e881c30bdd0e4e483892912660e4c1e2835f0c99083e307820f13ed1616225860901da0e5421281d300a115ee4fa89f90ba60e7c1ce857f0892161430480630af622d402a853a8ba7112c2c580ef11e203e407188e30ba606e406d49f98c860e7c2c9420f8c1e083c13085b50c6127de0fe891c865b0cb4059863093eb19242c6863d076e03bc2fd88f1089203e402e86250aa2238c45a805501b627242ea49f386760dda4f7c51d101917a621685e893cb0d2422a47a988ba116c3d449df82f6006a4eac6f30f06032c39c496392ba258c3a949cb883205aa359c69d05fa1aca24fc49f06cd27063f380470da526fe3f7845b0fe126e602386d88dbf117c40746cf8dbe011436749b585fa0c1435b495382ba047c0e5438988760e2224bc3fb07a1068e2178b3e830f03340d1815b0239054e0ce849500b905160ef8b2e820f0fa41b940f381c6057c0c340d181a203cc47240d181a203f407b8a7c81a329ac0838a90806f00dc0a280c3000e04ac0838153092e0342233c2a506a607f41b3826108cd1fd61af87f4929b0f9c1bc494786760b22014c2a7005124be097826d0b3900660168018917722ec4a648b39166251a48bc953137e027c4e848bb9396027c4dc48b3936a027c4e0465b876e21aa042c56d0b4a04bc2b9408382ea07ba038c083010a01c40378916810b020c45980851175020e041808100da283a059c92f064a24a200bc0b300da005a2ecc1bd161907260f98281042502ee0af81c880f701ec05d85d10bb213721f8c65d08b6196a1b8c3e906e103ae1bf80eb09fa0fc24d7c047028d26961998b7893270124592498f87ba12fa27ac1b716490e1e0db8b38865313d41944381870e0e045684983827615da486c28103e60842469cb3514722dba454c0cd13a900d606688a8802f00d400b446b88d60062452c3e502aa1032451c395084a067a1c8c39101dd1fd61ec87f484f30ccc5b6427784f2113c13b46cd96522c6459a4491854a010c1598491165108ce11986cc914308241bc483b90760c1c18585449077153c18685f88baf2a1c49e80f7154104ce08f813289bb174446985d711410f2626e83c8905f12ec29584468feb0fd41e847ed8f162ab44c9812f14f51e2e3c5812b0262263a3c5c983025a29d20e3c11f038d19ce1f08372891b058c0bc407d914601f403488ba80cb01944e888a500da26ba032c065117601e44ff406580ca019c46a413d82aa04f201dc03b0a52123433946878d0e269234fc0c916451a3e1168247122516b62d683728d0b0a6c20746718ce21a1418587e68ce30c1417e868a86132afc57281c314a50bee33882fb061220ea257c919158603f454b42ef895e) (ReplayFast.packedGroup 6 0xac38d80e701f600ac5c580b3010a02b419e80ab019200ac5c18089023e02cc04280e70156012401f802b04c22634523801d012a00bc2898483088211742908614805f02141308a57131a00bc05980e7015a0cf405589f1160e0f341f7834f06b20d5c2058373053605d448482231562002c08b846a81cf021451a80b3810a039c01580b30192044c2ad857302f616544d185af023e170428287f50b7a0e6c2df4113810a02cc06484f5022502ce08c80b302f6076608980d9070d066e01585a5076a15da07fc11f033502ce08c80b301ce0214015804b0b7a03fc1cd87f50b7d046605980e7010a141408c804b01fd046628280b3010a00ac07d811916f62c5404281d90b3a169c29e859904c2024451480bd0b45076658a808503b2084400f82130a8617ac1308977017a179a109c0850122047c4b08553017a084a108c5df023e18320eccb150336177c2a38091144202f4303419b803e26344b38261012217aa08ccb150a9a15a430285a1003e04644b980bd0c5103fe2dc855b0b661704130819a81330a5c04c40b3842208c411082770402088c1f1827b067201342058267010a0ffc015843f016608ac0cd824d063603fc1668281121a134c26f824f0a9e1854149804303b1093e22e802a81670fe40594221844200aa118c02b052e088622e822084571c4c48b4221805617e41df85888363163c282858a81cf06c4015811501ce05a404d804b010a0884113c45d04250886015819b0b6a11743148261094a181a109c02b042618cc1cd86370fea18d2109c5050c6d066e267819b1452028c4b641b1810a00ac0d880ab16f506c60738169010a132402540e782d20214015804f0156039c0d8856d076a15620d8c02b08820454299808502d2013c055855f122e066c0738115005610fc0d8832106360b34109845d0c6618dc30a889504c22e440bd80cf0ea1084e48b819b07fe022414b827703b2093413f80ff121a134c26f845d052507664e789bd013e25420d8c02b087e186a073c169010a013c055855f022a00ac21f8505036208440738223074e076419089168423110401541b1815605a40d08b7f0362184c0ed85390aa614f42c8854281cf00ac07383a9083d066e26789ba81cf05a4042804f0156157c08a802b01ce06bc0ec81690336185c4d4820f82f603520cdc02b035e05a40cd88b302f603e408280d51135039e1b18085022a0ffc01583c10a1e14b42218169009e02ac2af81d90ae6039c45985830337066c07741d98ade15940cdc88510f626a20acc339040a09f2090c203005103c62f285df04c217aa042c11501e200ac4d18b77005602140d781b10a7502160bd80f101aa0304042802b0242107c1da815188ba18ca090c42d07c226a4228833b024216242c3853b0afa160c099c15d149d048601583a908ba18d208acb81005503c608984f510f203c41c381b7162a2e1c06c83e10a0a00ac0ab854b00560eec2aa83970366240408a8aa481e303c40154113962a00ac00d80f182f603ec078858b07761902078cb8f005502160608063866e0cbc2138b7900ba16d40e9849302460602015c02b010a18ec03186310b6a044c09080c1066e2de4197849300ba109c58a80f10036048e0db81df033504862ab85b50c3a0bfc06480ab024202f42ba40c98b6a03240264121815627440218574822716d418d82d505ae0cc2064c3370159018e04280630aea155c31d89a30bde032407885ab003613d41c381b7007e0124063861d0796139c25580d90a0a19342c9811f0266044c08a890081e3021407d817b0725032604280630aea28d404289a30bde048c07881e7024216ac00d811f010a00ac01383910191048604281210c7503c6042863b024202144d1802b0b56006c0138593072203540dc80f0824702140a84063810a054404285570c7602f404d80c1024600ac130860f00c628841e28a2f1186164c1c88105143d018e2ab863b017a026c060812306460c9404885ef162a1714025804113a60d2c16b862b00c62742091c09b1452024426785ef162a012a061c26109da0c9a04cc20104ed021601580850436112411040858056021410c8609089603b458e81a1037a01440e981d105aa0b5c188815903c60784198804f146a048c2af80d5013206e444d8109113d02662bc85890a76160c5278586810b00ac10b860908962c7459581bd00a2074c0e8824f16a6013c21281e303c209dc05580c30246157c06a8375013202120a8c64d02a2164a0ebc3eb1611070611a86dc8057070401541cf8b6a0c441a541c18c12268c1e941b9820a04540878a6282472c54075c13b01d6036a015c1d70c7600ac090c17b166d00ae09180ef0056164c082811702a21934090863b021e04542d58133095212d459185c5070e03640e786d4824700ac2c98105022e05443268121021e048c0bd85ab023e298454481b701a9048e2c981b90c9e0ec42b586428243070400580ed00b6014454a8987147a2a4c5448a09005a000c14081f30246048423941d7934617ba0e7c3f9166d05462828643073e0ec432487f50c9d053e1f38b7d040209f208cc5e5023e18b2015c1cf0c12073c08c814f0232192401585050c9a03bc0e781db02f617bc2d5811f03ad03262d5859301aa17140648a6f020629820a7c609037104660e7802b06b60e5406f8151029e)) (q (ReplayFast.packedGroup 6 0xd6611081fd054a0d6440d879b06a2057c21d8229093d0d66110835906d70ed41cd870a86b30a941ac845d10110d660fe83510866127c22e815f0f290ac61d4870884b32cf43a74035806a1f8422f87da806b0ee40578259006a0ebc138c26103fa0a9458e82e50562139c2708515163e0f1c4d88326806b00d440e845f101509661db89bf006a0e9c12c8803103a04c4068c26103fa034212cc3ab006a0e9c12c83ad0dbd09660fe825904c2104c1b5840104e1096622d881e81a3119c4d8836a815f205422f8806806b02bc227851f03f200d43ec87af0fae112c0de868303861d9a01ac1f901a21ec43f787e90fd61c0c22581a10c1206f43c8876902be00d2068c1f904b207f41ac80d110050d661c281f904b207f41ac425983f21ee412c87fc83f307e4192c347104107e622f845b101d034640c8b1d05ca0ac427385070c320e7c06841858ff611744024147902e046622e8806815f02bc08c8147064a1f643d787e10fae1d1c3ee87df07320d441ac86830c0207e4067804503090c960a383250773200c1c2c45f0ff50c960578325070a0ebe3f7845f0fcd0e160fe83590e9a206458e82e50562139c28380250e1d0d6658e82e50562139c283835908be2022192c7b90fd2096630081c58ee21a340e1c045060105363b882e512fe1a3208cc3b7015e081c1d78119074e26fc1e182a503fa2aec1928a5115da09641df81c3038a2b8c22983d715ee0d3c0a6849f04362bac1c283b903910efe3e083bb88ba1eda1dcc4fd07e50ede3f1845b0fc10ebe40183ab88b62012192caf515da0c9452843a7902e116c40a43a38eee1da43b981f90ee20ad43b543a18fe2270c40b439d93721fc2068c0d10e1d0e5e19a87da849b09344474081917e0204500406f80e601bc46b439581a60fa42d6439382ba046a00bc04916b2109c4a34007800e005a1c8c3e3170d02a6054861283f70a8c0fd438f8092251a1c6c33316c10e261f481a286ff012416543758092251c1b3c42702f10d961f28b8686b30d441cc836686af140428584c1095a12ec02c434788ba2032114c229068e21a41db881a868f0eac1cf881684531c44396839d0e5d006600c893b04522bea1a2ca8d0202242a144c42516090066144801912610b2e19d82ca844f216c08f87ce821f258c4ea409d813a028404f89ce813b043c04e8978826304c44ec88c9102a0efc39541318262208432d87348263231446483b10e2104b60968130824f1084113895b04de2862010c00901420082062c0c50292049a198c46d088d0cb602e819e86571be437d82fd0ded0ca602382a303fa108a191c0cd0762093a180cb1d05ca0c0422543039472148217fc0bd05fe124205dc32901750a0e192828306890a161428b328603068417dc5c70a410bde17b86cf008601043be42f78d461974023867485df219417f883c85cf021c36b42b387ee2792116c45d08b62122057c35f0565006611680ae8007000c00c42e187b62c4201dc0b700750b561d98942856b0d441cd82eb05690a1e188828685a30f940d140f3887603ca09ec3e501b604f2167c33b00510ad615a8b168577085c15382e085730fac22842b786a20e2215acb9b09cd06161b4818505410ace1fd83d685570bbc34c87e70d360bdc415408b80aa022a150c15d02dd0a5e4b7846e852b03344b78038852703bc0ce419b83be066a143c2a704ff082c161426786920aac1954265819e140c25989cb06d103d617389488193032407a4263880a1142127c15d10ed0806100894c82370e6c08d424d924209ac48f42278842284a0fbc22703ee1c520fcc7710ece07f43b441f783f2089c0fb8708846305d402742278e0207e2110c3f7004d051e1ef84be811701040d2808b0902051a109c0cd076a2602068c21307320e8c38440c981a2040c06442138e160ebc394411982320ee410983b3074e219a109c3b9042621aa07ac0d10192040407a88e484270d8c1dc886c826f04dc1b4421183fa22a20ecc3f708ad06e65638ab5038629320d8c2170ad5066e2188161070e06dc0f481eb057206620acc043008a1b2a096c89d02b20c14185882a825704b44ca8985025626420acc89d1096227417f8830826304c435c86a305ce1ab2098c1310d4a1a6a098c2fd119501d60aa81e880e301c403a405982ba033c4a9811f00b202840b74087808e171c15b407f823e2afa03ec425033101de03e8077010e01fa096c12d155e04bc53e412d826204b453b4119874214c445e8820822b0e342144113871e10a2088c14b08e9043e00e8954812f003423d8096821b0bec3388301061a0c1c34d410b809a2c92084c305061620d203ac07511aa296c03989fe80eb178403a808713f9041608281090d92011436341098082010c39b41058cd61944023866881f3117439040e781b60502068c0d115062a5c07b891881a3034408280f911bd0346532810f11d503260648a6b022e2362064c10b021a23ea059c111060612ba018c0d1016606e401840b381a2042408780f911d101ee2e884dd00f6226403488aa815f08bc1128924813317ec04c860a815b012404ac33b015d022604482eb05fa1882044c61105e21852042c2a305d60aca017c0ab0ab215dc2c881b0803b007408a402b87ce056200ec02b044e039c00e802f02520762017c01d02f6066a00ec0e7162a) (ReplayFast.packedGroup 6 0x8d622e86d08423077459741e388ba21720a1c3e90285075e1f58b40839f0c3418386b68383070431f891d047224aa0e5c68f122a08d456741c58696101a034c01500d1070e0ef8068830b26d441c830b0d4105c6212805d052505be22e86c482bf1f1417887c6807300e44ac882c82b30ecc42c407385aa0dac16a8072829b1174087413b88ba153a099c44f0819046608c884905f21ada08cc30b05e21aaa01cc2f905d61a7201ac0350c12268c09940358bfe268c01c80350b6a0d6201cc11900720eec099817f0442009c1f7817b0276066c048845d0e9605c43b7880b06a205745d0413b807205ec09d81c30072009c01a842f0676098c06b801d0256166a09dc035015a1582099c9df0071022e22e868a80eb056c08d40738562204201cc073006a07e401c80750dae1a4440682110eea022c1a187f6811702f4179808a80eb117c2fc407380e607e4304879880e707e4304829480d30ff422b40598a0214444e2404980e601a44534039934607e458e81f9006a0cec0248039039e04ca024c03500ea012451a803503f20cec143813b161a01640f182a9139904ee09d81f9039e00d2093c127029a01cc0a3c14702b209ac134899682b32b241378998827700d403a804908b2079407a80db02750536126887104d209bc448414793362b541368aca8267101c00d40f583be006a04ac29f04ed021e49e8073143901d604a803480b30cec13f4035934600d402c8b9112d501661cc803501ea0cd45bc8035010e03d40a68533066a0f8c5c38133028e05643fc880f103e1b643bb82a306a6057402388d316de068427384e109d612ac26084610976016421e874f0f36077c03a415988ba1fcc405876f054610d41a9815d138210742748084829b021c07a83e3006a0cd4585832e81eb0e6401a8b9102be0534043813305ea05bc0a380f502fe077c0cd8b2f074605740ac845d09f61fcc15a817082df0f940aa868482bf05341038087006a0acc17a8317028e057c0c2845d0fc60e843a7816f0db106163ed84fb0da61d2c0b7c01f133d057e1fb88a4829b00d419b8b79006a021c299833702660bd40a3814d01ea066c24940f582de1fe440f80f50f360a8c1a984e902be10f420e416f88ba13ec3f9880b0f2a1e7c151835302be14d20a6c035010e0bd40a38317066e081c1f2814d08a103d63f187f901ea203a0acc7e30ff2206c36c843906a20ca20a6c87f0742117427d4087875e00d4043833503f204cc0a681f9089607e401a80870266117c0de81a10d16099c14b414d889606840de86910eea17345bc87f6815f064c0304087875e00d40a68b79010e0e5c22f87e0810f07e422581f9029a02bc0998035034206f4234897503fa021c0ac82e70ee905660fe832304b1021e37880870d8505364b581f8826700d41df8133029a0cd44e3414d82660efc37e80350f621ee43d786010ebe03340a6839f163a1eec1fc89e5063105363db81fd0dfa0db428085090a1a13a407a87b30692101c3c48455094e0fbc15b87ba826705343df403987d612fa01ac039006a18244ef4035873200d42fc82fd0bfd00d60c28035007204cc1df81cb02b200e409983bf006a072c0e281c308ba1d2c0b7876e8397075c0cd811903860244152827102be10dc22e874b0542202c1a9811f06fa130c0e542a1854a0a8429084e108c20d3c27f42a180861a2a138c45d0f29056640b874f0eee0e740678158838b1dc432b82fb035e1c2201ac03500720f8c19e8451026618bc0e288170e9e1ddc067832101ae21f20b8c809028a1e520b7c0cf008e148427384eb0a0e12ec0b78171083225a2099c035026600e20ebc6d90d260bfc40741c588ba17e20e1c45d0da504ce0aa831480730ebc0fc803910061efc348860103861dd201cc1d7006a07e41388211038a04cc3b687490d12057402280cf02de12dc283846f0ffe1c14467803910020d3c1ee8496826707e4099844a84b3117c3b7415986060a82099c03503f2075c1388211038a035c099805304b2024422f876f12ba1a2c0ac89b2826706ec0d0833d131e04cc22f876f0e0e202c1d88186852f1dbc2e687f282671d743ca81330ced07160e287fc852b117c3ca42718f721cf4300875f052a1ef41ee867b052a1ef4022844b019e06841388297069e125c3dd42958cf60d4c022844b04e3068414a86fc83af07e401a814d04220e1421581d708be1dbc4e0830084b3117c36942118c0207e20a6c45f0f6d034622d8346806b034401a87d90fae0534304878e829b112c0de87db0d061f943b340358be6034401a8533029a182412c827110021e4c0af8705089606840de82110ed909c613885fc829b1ff43dc8813054a09841aa8341064e13c4241844b163a06f40a64355894e101c408879706aa057c21d84e51676144c4d642598f6a09c43de40d181a21f8c22e87da81a300d410383bf028e03443fa81850732129c1a083f9054a0e6c40f8261064e13cc452851504b10e6e15281fd094e0d041fc802707360ed4452870d04c20d4c1938ab909e2047c39d837d82be10dc27240d181a206121acc45d0ff503460a3835907320a941d3881f10360d4c06883a907de0df401388a50f361d3c0af88e116790ea61a9826101860f1c1a08513080e1e6c0af843b09c90e9e1b5839b81a21174405435986b20e663f8845d0fcd)))) (q (q (q (ReplayFast.packedGroup 6 0x17e02f88be81030fe4452407b8532081c03d407f8532058a03bc35f0929005e0388017047e08dc49d4017924a091457840138c020c7c2ec8017002601fc19e814f00ee004c056820c80ff004c03b80ad041101de03b807f070e034c0cd407f80ee01442db803280ef004c1bf807680f700d4038c24700e208e411d893c80e324e41208b0280cb20843f1828f101d005e00b807106ee01941bb80170722081a038c01700260cec19e820700e2034c2914071833600ca00bc01700260c7c0de83750631005e03880130bb2005c1ba807a802f004c03885d906ee005c0ba82cb00ed005e0db801300e217641bb8017170e0f8c01a807f05ea091c0fb80ed058901fe1f1829a80f70ddc03bc103006901c6009833b063201c403b80d31346066c4ef4077889e01442b8407180260cec15582e280cb1294105401380a2004a02fca1b0476285a01bc05f0d6e0a3434a4033962a006a009c03300260e1c3a0801a8027019400984a5006600dc1058377058213d4246801a806f0194009844b063e00cc01b888501b101b62da8b15010100de01b817300ce05c4077815280cf2c540c0406580ca00cc03981e880cb055c019c013006605dc0a0844f07d20fac032842704fd00ce01980c10c2500ce01980d30026019c10e8035042a0a641f5833916f9019e225831e80cb180418f405f85160a4434b40338066010e06081ee8067034c0098155027200cc021805f09ea05e407684251311017e09c80d3058209ec1054043853209cc5be40338026112c0198299063e0aca01bc367058d00ce19c827c8027004c028817c802703040098431006e2da41ec804300f607bc099808303da103c18e82f507ea02bc24c821f00ca0ac417082330066197c49e80bf1541010e0098037008606f41fb83d908160bd418e83cf038200d2021c03700260fdc01b801307b20f442128258806f004c0b480430c020c7417a8015026224f4543805f14be01dc0f38ac5006e2afa02fc601063a010c17a8013002a04c449e8387045e017c50e806d00e1010e009850500fe01dc17a804303ce05d40db831d026224f456289ed00ce01c407e80ed154101de009850500fe0bd418e813115ba24f4043807102022a840fd80ec80e301dc333404380fe004c02181b702ea141417a831d026224f452f89ed00ce0fc405189a08087010c2828012808707ac08b807100fe0bd4098893d15ba05a408580ed0086040455041eb80fe0c720b1c019006901fe0de81ea80f706f40f7401380f601fc00981630a6e1d02081c2f505a9004e009807b070e277a03fc01300f6180418e82f50576148c03f810303da02bc11542e385aa00d2081c6010206004a03fc07b0c020c7417a838700260f844d4837906ee0874104805f04e6085403f801d14be24f40368a1c82070bd418e80350382040a123caf315de091c49141c1886214bc0e082d5843208ca162c01d0bad0aee1c380ed02d2045c0648071003a010a0e6c1e1039908ae3f6804d00ca08ac32842b38432022e10a803480f70304028807a80ff022c349407b8566004c08b861300f61234225831d05ea08ac32c86530ca2007403f42b382ea05cc12c42b184e60822114c08f112d0706139820681ff117437740818bfa17c42ee859b0ac203fc2fb406f80de0202009c01306320ba41148387003a0acc0e0822f81da175a114c01305d20c6400e893d045e06dc0ba82b313da019c114422f8bb208bc043c117010e2b72117c6bf0453116c35e41fb836e042a0e0c45b0e61060e1f481408207086410a406780ce08a205fc0fd1589004e5c0801280ef116c332404395ba28745508183017d004e081801303420c7417a811700860e5458a81c1009a01da0e0c6930d82199c3368681077a01fa021c1030086004c0d0811705ea0c740988086822f042c02f404385ea1a4c36080430d45040e4af8012811f045c04781030381045e08b8101068a2a8c1e28a9c83970d342cb41c18b0a23ca00cc1c10031023e49b890b078a24fa028c1b7162a0142046c2b1011a091c11c8910811b246411d8acc80d7072c48c8adb045e2b42030c71704c21c7a021c6ad03f61aea009c061036e06f400982ab0ff21b643f8880f0d261e6c05e806b00862592009c1bd011e0aac49a82bb037a06dc22f86b90dd21c9c16a806b0086004c275848501190aee22f884a811f0aac39a882110ca1b04376884d107a004c05e8043011e01aa0f5c31916190186155831905760b1403080c103d5018618c82ab05762c340ef81e500c2296c50782e308be0b52171c6ad109602f437042d58d7201543d542c595820a7c56c840315b90aee586864e856f0a2c41442b595a62a641c18ae085671804437845f10c508960e5822485632b6c48a824115950abe069817d809a05f20ffc2c503fe0e32154c2af08250a960b58415088d0a8e1ad84948453018450e40f588ba1e0a039c1dd01e900ce0398228804300cc010412382c2048a109c1af042508965668ad1044a2b6a0afc15f05d60c1433e41ff83fe0c7a150c06714390a5e183830d0a9d02fe55f8add017e2a8214ac6a710850a4e18782ba850f116c1434085808e0212143c45d0f0d09c621a84370f4109be07681b084db0c3c5ae426984062342133c43708661eb2084c1090d65098e10b830f054e0b8a12cc04d02f109363e482f90cfd) (ReplayFast.packedGroup 6 0x8842a5401f804e0fbc00e845d021e02e437987850e721de4365850108660d4400f850d166204da05cc10f16e21c8c0d7878480fb111422d87a90eb201f442f406d80da0092056c0b9050502ae0ef832c8123113c0a04087863604b4440406981de067a012cb810a4600bc00e80250202009c11089a307de0514045808700d2024420f80cd015a117406c815d0bcd02462ca85c10b3e0242034c02f00d1021e19b85b5092501a622e810f0ea6208c427885b044e2a2a02cc9a30035009602c854b004a009c02c808703b601a4066845b08ba1f4c0ae811b023a02ea043c059010d009602c854b00b2009404389a300d2033422d845d0f52061c1ea806f90c2046c1ef851f10bd01a605580598a460096045806900de009c0128059050e152c066845b08ba1d643e9815d136e046c05dc0e107f6217a02cc1db00dd00960458221028a076c01280bb01fe033c22e86ff02ba0362012c221028a101c1a0802707de022c02c80cd08ba032c06c8419083605743e187d1004a030c3e540d9936e046c42e40258206051411087c9086a01dc01240cb8e860e4c3aa40598b820364065805908ba047c3b240ad815a04740e5815d09b102b63a283930eb5024602c81cb023e1d84130876280df01a403780ab0a9610fc06680ad03aa077422d845d098e1ea441287d30eb203b4127849b05ca07d40fe8091126a09e442940ad819a116c22e87a9030e056c070811b10e6217a055c08b050d01be03489a301f601bc05580ff136e1174299872480df033422e83d5023a05ac25b84bb0a0e14ac1b4836d069e104420b81f5088e0b9408284a7015a0d2413c853300dd02b62538341165e07543fa88510fa21e9c05686e6820b13fc03a40fb811602ec045806913460364065845d0eca1de4365801f0a66170408f813480eb1e9c03a885c8157056c0ae86f480fb033c03a4069805e01a403e8087805e159a03ec1db0116088407c80f508ba1d4c08788230dca1f3c03e869e80d300bc4d18567005e022c299845d0ea6043c41186e500d201f6113801f0e7d016e02d82f106161aa2034c10f0f0625c43d2402f811600bc03e8069135618e42278203092501a607d81df005e01a407d81df00fa005407d808b011a009c1fe811703ce013c055407d81f6077c017807d040626ac034c26900d101f603e80fb087e04b4081833f06ee021a03ec02f01f6022c00e842d087e01f41ad89a9020e041418d81b1017e06340ab81e880fb005407d808b003a009c1fe84070ce6109429180ef033e1334082402f9076042c017807d13e60e240ab407d8306042c0ab820911a100be0c1802f1352055c085402f8306005407d81c30226042c07d808b003a10b41b183e103be234433980ef084a01f40e681e708a2012c15e85d7005d04160298abf150e26844f6812f0209044e00a80fb0226077c01383fd022f03bc08b41138216005407d81c303c203ec1bb80ef067e040c089832c822f01f43394113884a19ca085c10b13522e02085c113021627cc00a81c301f5044e07d81df174d042e085808b1142113c249410b8286022c029843f0642007456289ed0f160412081c349080d04064d189de81fb011c204890f088d03ee5c0852300e615ea076c437105e25f206cc45d0e7103260ee81d88177117437940ad812202ea04ac01904a200d2046c0ef011900be017857c8117025403380ad011605842188027080e048c16e8114817f115c22c82d30229023600e808c815b03bc045c08b00ce0584047817503be0662054c3350a350256033805d0245023e1c38066811b04ac018898280e301c40cf408b89ea019a02cc0590b2d021e22d818481072e045cf407780ee093203fc45b0fa501ee22e879c80ef0c2c178867c80df251441b406d88ba06ac0d48678804b007422385270a06032c012859703c50196032830b05e21982032c71d05f2198a02fc6ed08be1ba202dc84705f21ad2028c29d04ad01360a58149153501261ee8b40808716ac08f85ee8067209c032401785de1b02009c45f10a9001600b84f5000a0144009819b01520d92009c017070e004c0028051132600cc069820d053e182404381f88067066c00bc051006605ec1ca80510896001400980ad053e00d41068086800b005c0bd8067070e005c06980050086083404a4043802e0014218803786720ae200bc067070e0014028810b00560362002c01300a202fc14c800509ea00dc026816108620a9c24a898b04360074105807702262d140ce82db002e15fc11485fc806f001427a804d017e0a64002838709ea00dc01a80d30a0a01b2002c0510896001201bc01901060852002c005017e01ea002c051000a12340c04005817e010c0288005072a055a002c005043602fc14c807f0106022a002c051008603b405f801306f6016c0bc828901f60a64098803504162d7404682db00be012401b89eb153e001449d405b80a2010c0768013054e02fc14c8431019205cc03b82a3003a016c10580350182023400c806f168a154c047853a81930144076829901f60324105853b0b02016c09340fb81f6055a03dc0510642043403d82af006502fe02181550336010c0aa8032808701440214087810e0c8400b40af93da0a8449e40a388ba1d5a043c2a7071d020e15f804c80e3133422c406180c21cca00bc01700e2092411e82431241)) (q (ReplayFast.packedGroup 6 0x113c105838b0585000e0c18007092a0dbc0698015016601b41c480030c3e0e344c581db02f60a6c00c804280072c3c0018007092a01b42f4833907d205044c5829b06de00f2003c007004610941b8400780460584015800704da0b3c025402b8046058415383110a922d72003c05f02c201b406d802500e2017c035802302c2036c04d803b0056063c2918299026200cc00c8a5d150a24ec0038a1a80e301ac15380230a820b5c203406b82c2036c0118161054e024402582c880af027c02b405f80460ce45a4402b85a201b414c806a8047008c0b0802b0076082c51a804b00ca255a011c023007605940b0806d040600742da80010166132441d86310aae18ec2f785c5017615d2015c3eb0056039a011c42f057a0c3c188803b057e02c4011845102c21192011c1410a460fac011801f006601f402f403b83ae16d40b28161001601b407581e503ce00ea032c44f01cd0136187802703be0ff4049804a80870344026400b87be0504021842501161414005405b804a05540198299150a24ec54f89eb15b603dc0f3853b00f22972021c08b092a0d74021404d900a15143bb87c1101e02ec36c404387be039a002c17b028a18240ef8005005600741f08015011603bc06a8373084a01c40868000800b005428283e10d0a1824002802f008500f60a382250be100560ef8014807700740dc80f115ad00560458027007602e40bd80d5002900ee21681b10076000c0c680be807706c4496800304aa0644597829c805b011c084402384ea0a62010c02101120b9434382950406116c08c888504a5008602d8047003a022c337806d03b601dc0ae811d019a0192006cb350bcd002622f85ba800301b456e82cd02fe294c55f89a1000228740c98ae5001227b4050803a801301b456e82cd000228740c78abf032a064c0268309134205fc0048b0f04620cec153849505860dbc5a8400995422a1c2eb81b5024900064d08abf14a601b456e817f001a00f423c84a3090e00044f6800903222b9418485290296049404d8b0f150d0026529800d08fe118c23c8471094602d401e8b0113422afc550814901ca175c2928129127a0314016802304b62cca000c17f14a6003423f846308f211c401e8b0113422afc0368add01420024010809716060c240c88aa1000203a40f981f106f62bf41258af2816706ec22640ad831213440e3407f80fe18243ea409388ae024c2da851d0695024e0568b0d0676068c59783fb03d216d404983ed027201b40128b9e815b13240f3833b03462cbc1fd808b0b6a024c07583ec80d701ac01a4099838a277a049c1210695023e063801e80af1bac37182610db5001600285c2801f024c02b400b85da0372001c00b00da02f40bf82cd044600744ce8919156a2b5c526802d0292000c00780b314222b8405a803d0509000e24e8002801f088c00581b100da026405e801d156a052448c899d005a293456b8505001e112416680b30192023c11482db05be154c56e8adf061602b2059c00b0362005405c808b041d026600e8ad7133a14142c686450166225c1fe8b4d013209ac56d400b859a088c077837b042e09bc0bf806d001600744ce8919156a2b5c5688a4d005a072414084d509a611f40068a11032e2b1c05b8110802b03641f08201005e005422480cb00870074326860f172218c40ed814104c2010c55e40cb81b219cc21280ca81b31124100802f030600740ab812b0b55032e0e9818081930e0415a40c385ae0c7a00bc185002d02f600e8a96817314141fe4061898a011c17b4045804a0182020c3250082268c3df40418e1e00143ba815d006a112c0d081bb0f321a4402084b1097a01143f783430bea10f402a818b01be038c10c856b1031011601a80050eea112c0dd87990e1e1a4402084b909d212c425e81a1163a0b94406815d055a0114527831912fe178c401841703ea27941a482e107de116440e80b903aa1d3407983e9074a2062020c1a502da1fbc34f8b350e9a01041c486d68177010405e86cc8173047c1e48b3480d3109403440a3800a06fa008c0ef022a0634144400b80160044489409d805e08144a6404380861932047c01d0c9a08a42c9407d813a28ac04e897b137901ee06a89a880eb10d4219884480db022c4af806d0b2617140d68556806700cc43282b7104101be28e803480db04ec0d9841e80cf0fac09c801e808f022c5bf804700ce0cf4036842f05720162036c04700ce0cf4249406786c6036c012404981ae0092023c06716fe0074033806d008e10bc19c82b9008e0124036806f094a116c22e87a913ae1d62037c04700da1294143404780922ddc023806f08ba061c38c815b086e0d4c4d780fd096e12c428382a908c101be0c3816e808f2ddc024823500f60d4c21f804701fa084c195404984be01bc03a80e1009201b203ac06d094a01be037807500da10fc070845d098e24d41ee80fd0a3e01f203ac28700df006c03780c90146033c22e821100e901be06485c080db0d8c045801d16fe007c0638b7708ba116c06b806d0f52152c0ad818700dd01b60bd80d6803f007c017802500da0e1c04781af01e9023e01780f9003f00940368387011e06bc00f8286811f152c00fc01f028a01b200fc01f00da148c013851907f9007e012802f011e0074036801f08ba06bc4d180b90d8a1bbc37f83570e4a) (ReplayFast.packedGroup 5 0x2c01780630a66022c1a48021087e02a4029831b007621d201bc08b0279002e0178349087e002c00e8037066a075c04382b8806f018c007808b002b036c00f400b801e006403189a30116003c0368049005e0d2421f80250a4e12cc00a800b03fd005604580150049002e01f800a8063077c00c402f880e011c007815080571e9401585e680532cbc2b340158a4e131c271843f045a24d40428286801f003c21f808b005e00dc19b8015003a268c0278469063601740188029015e14fa018c037003a003c21f8337002a11a418d808b087e01b40184037801e10fc01b8b91063500de045800f00a610fc020803d00da278c0df802503b600da01ec00f0079010621f8b91025900f6045803b88ba16ec32a8614805f10b4017833509b5003e04e83330bd2003a01bc5270966002e22e800a806705ec0024031837e2b72002c00500b100ae0d38330800b00ac002808b01aa03bc3398425015500ae045807a805301b401285270966031c591815f00da009429384b3018e2c8c271816b0a86106c4bf80a4804b2e0422e801d00da08840a28025004201d4223402582f6117400280238b460034319401383ba277a004c0091706004c42b804101161e0459584490d6220cc420806d0b9a269c3e640139706004c01a8631089218244d389de802705ec009801b000a0262009c07303a1003e04580d48013002422d80128013022c0048023070a003c22f86ae801f01b422f8615163a0b94189883f0c1217343d185e7087a01544818341001d008e5958384802f022c06b401596f204b2006c45d008e0d8c094808b00da16ec00e80cf04ca149c00680150442008406b80250a9e0c14186806f0c29005622d808b087e035c00b8119039e27bc012400d803a01b422382a508220972005c00d0b75000e217800307be022c00540038686097c00a82d10676022c0038003085e17a415c8299006604c403681bf15b5005600380030146075c00389a502f60304019829900da292c56a801500ae266a00ac29900662962003c00304c6001c1ef808b085e002e0058450800f0a9c2178003002a080c4d18006802b00a42278015027d00660238566802b1474187815500a1002e2828064800f2d0c04581668007001c001808b01b5001e00580150006001c00c4015802a008c00a8293070e000c005813d0099008e0488956802b000c059800700160a9c2178015004600ac4a38893071a007c03680370a460a64098803300b62bfc0188044806f0454013402b800610bc01b820a8047000c003800b00330d8424a4015802a05041f283eb000600d414c8095057e085200ac2a7000e000c0a0849507d6))) (q (q (ReplayFast.packedGroup 4 0x41118009008e099c0088007002e007c28e814d0029001e023800f04ce268c000808b000d0046023806d087e00b403084470a4e12cc271878d0021001e00381d7011e0052010c02502f6149c259801b88ba043c2dd8b230bcd005600e802100550046290877a801f00440ef800f00620042006c45d08b6159c0068758802703ac06d8067028100465978b808003000401380470026159a000c01100260ff4045801500020f7c00d808b00ca09ea00dc29f002700dc000c08b0002011c00880351282117402382670b7605643a987a5034e111c29384b312fa1c82000c027080e077c00e8011006a002c045802301ba0714183801f00020b640468b4704ee08340348339165a09ec1f183fc8023004400980470102159a009c0110026077400d40138022011c0144011806a10fc0ef8407028a268c0088297018600ba008c9a3006a00e42038145004e077c01a829711460074036843f005e0c8401d842f002206e4009402f803a00ba01dc2d3063d00e6203814503be007400581db06960b6414b802f8612004e22e807e801f004c597400b8b6a018c01d801f018e002c00e802f0692268c045800f07ee0fe4010845d0b76179c03a806d0661003e00780630076007c04580c7003a00bc1a489a3004e011c13880390057117401585ba8077) (ReplayFast.packedGroup 2 0x602000c25f000200145c040018002011c0a840018002022c001800700ca124a003c0250a4e12cc036808b000d000e0128527096601b40458003000f268c00d40038016000c0e240018002001c110808b00260032003c0010a660062000c0010032003c0e180019346022c03680210116002c007801d1346)) (q (ReplayFast.packedGroup 1 0x1b4299803302f6022c0028001000e029c00480cf164612dc25885150982057405640018002190a004c0010b89001e00085aa800b000432640038c12) (ReplayFast.packedGroup 0 0x4d180030106268c4ef86091346)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16110 : (runProg 6 (evenMask 217) (s16110,get4 s16110 0) p16110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h84 h94 h96 h112 h116 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u32 := (R u96 Z1606 96)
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
  have u68 := (R (R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76) u84 84)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16110 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5683,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1750,(R Z7200 u116 116),Z1750,Z1750⟩,(R u64 Z2886 64),(R u69 Z4516 69)⟩,⟨⟨Z563,(R Z6694 u116 116),Z563,Z563⟩,⟨(R u7 Z1990 7),(R Z7525 u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3433,(R Z4824 u76 76)⟩,⟨⟨Z978,(R (R Z6819 u68 68) u85 85),Z978,Z978⟩,⟨Z2256,(R (R Z7838 u101 101) u116 116),Z2256,Z2256⟩,Z3775,(R Z5127 u84 84)⟩,⟨⟨Z1347,(R Z6949 u70 70),Z1347,Z1347⟩,Z2620,(R (R u69 Z4148 69) u84 84),Z5394⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5705,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z7295 u77 77) u85 85),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u121 Z2952 121),(R (R u69 Z4596 69) u112 112)⟩,⟨⟨Z657,(R Z6738 u68 68),Z657,Z657⟩,⟨Z2083,(R Z7628 u116 116),Z2083,Z2083⟩,Z3512,(R Z4865 u76 76)⟩,⟨⟨Z1038,(R Z6858 u68 68),Z1038,Z1038⟩,(R (R Z2294 u76 76) u112 112),Z3837,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨Z1394,(R (R Z7032 u70 70) u116 116),Z1394,Z1394⟩,Z2671,(R u69 Z4224 69),Z5475⟩⟩,⟨⟨⟨Z452,Z5793,Z452,Z452⟩,⟨Z1834,(R (R Z7332 u77 77) u85 85),Z1834,Z1834⟩,(R u64 Z3088 64),(R u69 Z4684 69)⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R Z6763 u68 68),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z2180,Z7693,Z2180,Z2180⟩,Z3589,(R Z4901 u76 76)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R Z6884 u70 70),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,Z2401,(R (R u69 Z3992 69) u76 76),Z5227⟩,⟨⟨Z1447,Z7069,Z1447,Z1447⟩,Z2689,(R u69 Z4300 69),Z5530⟩⟩,⟨⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5847 u112 112),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1879,(R Z7489 u85 85),Z1879,Z1879⟩,Z3319,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨Z919,(R Z6797 u68 68),Z919,Z919⟩,⟨(R Z2236 u123 123),(R Z7768 u116 116),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3707,Z5027⟩,⟨⟨(R u121 Z1265 121),(R (R Z6917 u70 70) u77 77),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2556 u81 81) u97 97),(R u69 Z4076 69),Z5329⟩,⟨⟨(R u96 Z1637 96),(R Z7113 u85 85),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u126 Z2809 126),(R u69 Z4384 69),Z5660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5688 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7217,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2920,(R u69 Z4532 69)⟩,⟨⟨Z567,(R (R Z6718 u68 68) u70 70),Z567,Z567⟩,⟨Z2030,(R Z7568 u85 85),Z2030,Z2030⟩,Z3445,(R Z4841 u76 76)⟩,⟨⟨Z983,(R (R (R Z6823 u68 68) u85 85) u101 101),Z983,Z983⟩,Z2260,Z3782,(R Z5132 u84 84)⟩,⟨⟨Z1364,(R (R Z6972 u70 70) u85 85),Z1364,Z1364⟩,Z2635,(R (R (R u69 Z4164 69) u84 84) u112 112),Z5419⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5750,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1822,(R (R Z7301 u77 77) u101 101),Z1822,Z1822⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R u69 Z4624 69) u112 112)⟩,⟨⟨Z691,(R (R Z6748 u68 68) u77 77),Z691,Z691⟩,⟨(R u121 Z2115 121),(R (R Z7637 u85 85) u101 101),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3530,(R Z4872 u76 76)⟩,⟨⟨Z1076,(R (R Z6863 u68 68) u101 101),Z1076,Z1076⟩,(R (R Z2318 u46 46) u61 61),Z3861,(R Z5178 u84 84)⟩,⟨⟨Z1403,(R Z7041 u85 85),Z1403,Z1403⟩,Z2675,(R u69 Z4244 69),(R Z5491 u112 112)⟩⟩,⟨⟨⟨Z485,(R Z5799 u112 112),Z485,Z485⟩,⟨Z1838,(R (R Z7338 u77 77) u85 85),Z1838,Z1838⟩,(R (R (R Z3118 u116 116) u123 123) u128 128),(R u69 Z4704 69)⟩,⟨⟨Z875,(R (R (R Z6767 u68 68) u77 77) u85 85),Z875,Z875⟩,⟨Z2187,(R Z7742 u101 101),Z2187,Z2187⟩,Z3608,Z4927⟩,⟨⟨(R u7 Z1141 7),(R (R Z6889 u70 70) u85 85),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u127 Z2439 127),(R (R u69 Z4012 69) u76 76),Z5250⟩,⟨⟨(R (R Z1470 u30 30) u61 61),Z7073,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2741 u54 54) u61 61),(R u69 Z4324 69),(R Z5552 u112 112)⟩⟩,⟨⟨⟨Z549,Z5855,Z549,Z549⟩,⟨Z1925,Z7493,Z1925,Z1925⟩,Z3351,(R Z4768 u76 76)⟩,⟨⟨Z942,(R Z6807 u68 68),Z942,Z942⟩,⟨Z2244,Z7799,Z2244,Z2244⟩,Z3713,(R Z5040 u112 112)⟩,⟨⟨Z1288,(R (R Z6921 u70 70) u77 77),Z1288,Z1288⟩,(R (R Z2582 u54 54) u58 58),(R u69 Z4092 69),Z5353⟩,⟨⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z7147,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u126 Z2816 126),(R u69 Z4400 69),Z5666⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5693,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1787,(R Z7255 u116 116),Z1787,Z1787⟩,(R u57 Z2939 57),(R u69 Z4556 69)⟩,⟨⟨Z609,(R (R (R Z6725 u68 68) u70 70) u101 101),Z609,Z609⟩,⟨Z2047,(R Z7586 u116 116),Z2047,Z2047⟩,Z3454,(R Z4846 u76 76)⟩,⟨⟨Z987,(R Z6840 u68 68),Z987,Z987⟩,Z2271,Z3801,(R Z5136 u84 84)⟩,⟨⟨Z1372,(R (R (R Z6980 u70 70) u85 85) u116 116),Z1372,Z1372⟩,Z2658,(R (R u69 Z4180 69) u84 84),Z5444⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5759,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1826,(R Z7307 u77 77),Z1826,Z1826⟩,(R u126 (R u121 Z2998 121) 126),(R u69 Z4644 69)⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R Z6753 u68 68),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7646 u85 85) u101 101),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3563,(R Z4880 u76 76)⟩,⟨⟨Z1088,(R (R Z6867 u68 68) u116 116),Z1088,Z1088⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),Z3875,(R Z5187 u84 84)⟩,⟨⟨Z1410,(R Z7053 u77 77),Z1410,Z1410⟩,Z2679,(R u69 Z4268 69),Z5522⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R Z5819 u112 112),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R (R Z1867 u68 68) u116 116),(R (R Z7375 u77 77) u116 116),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4734 u76 76)⟩,⟨⟨Z885,(R (R Z6781 u68 68) u85 85),Z885,Z885⟩,⟨Z2212,(R Z7752 u116 116),Z2212,Z2212⟩,Z3620,(R Z4959 u112 112)⟩,⟨⟨Z1195,(R Z6896 u70 70),Z1195,Z1195⟩,(R u57 Z2509 57),(R (R u69 Z4032 69) u76 76),(R Z5285 u112 112)⟩,⟨⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),Z7078,(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,(R (R Z2767 u85 85) u125 125),(R (R u69 Z4344 69) u112 112),(R Z5568 u112 112)⟩⟩,⟨⟨⟨Z553,(R (R Z6038 u70 70) u77 77),Z553,Z553⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7503 u85 85),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3373,(R (R Z4792 u76 76) u112 112)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z6811 u68 68),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2248,(R Z7810 u116 116),Z2248,Z2248⟩,Z3737,(R Z5076 u84 84)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R (R Z6928 u70 70) u77 77),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2607 u116 116),(R u69 Z4108 69),Z5357⟩,⟨⟨(R u1 Z1666 1),(R Z7174 u77 77),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2848,(R u69 Z4472 69),Z5670⟩⟩⟩,⟨⟨⟨⟨Z164,Z5699,Z164,Z164⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z7278 u101 101),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,(R u57 Z2946 57),(R u69 Z4576 69)⟩,⟨⟨(R Z625 u5 5),(R Z6733 u68 68),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z2077 u103 103) u112 112),Z7596,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3498,(R Z4859 u76 76)⟩,⟨⟨Z991,(R (R Z6846 u68 68) u116 116),Z991,Z991⟩,(R (R Z2290 u76 76) u112 112),Z3823,(R (R Z5150 u84 84) u112 112)⟩,⟨⟨(R Z1389 u123 123),(R (R Z6995 u70 70) u101 101),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2667,(R u69 Z4200 69),Z5451⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5771 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1830,(R Z7311 u77 77),Z1830,Z1830⟩,(R u57 Z3032 57),(R (R u69 Z4664 69) u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z6759 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2167,(R (R Z7661 u85 85) u101 101),Z2167,Z2167⟩,Z3569,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨Z1115,(R Z6874 u68 68),Z1115,Z1115⟩,(R u126 Z2391 126),(R (R u69 Z3976 69) u76 76),(R Z5201 u112 112)⟩,⟨⟨Z1424,(R Z7061 u77 77),Z1424,Z1424⟩,Z2683,(R u69 Z4284 69),Z5526⟩⟩,⟨⟨⟨Z519,(R Z5838 u112 112),Z519,Z519⟩,⟨Z1873,Z7448,Z1873,Z1873⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z4747 u76 76)⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R Z6793 u68 68),(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨Z2222,Z7759,Z2222,Z2222⟩,Z3663,Z5000⟩,⟨⟨Z1235,(R Z6909 u70 70),Z1235,Z1235⟩,(R u57 Z2525 57),(R (R u69 Z4052 69) u84 84),(R Z5295 u112 112)⟩,⟨⟨(R (R Z1577 u32 32) u63 63),Z7086,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u126 Z2800 126),(R u69 Z4360 69),Z5655⟩⟩,⟨⟨⟨Z557,(R (R Z6246 u77 77) u85 85),Z557,Z557⟩,⟨(R (R Z1973 u70 70) u101 101),Z7513,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,Z3424,(R (R Z4806 u76 76) u112 112)⟩,⟨⟨Z974,(R Z6815 u68 68),Z974,Z974⟩,⟨Z2252,Z7823,Z2252,Z2252⟩,Z3753,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨(R Z1337 u94 94),(R Z6941 u70 70),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2612 u116 116),(R (R u69 Z4128 69) u84 84),(R Z5366 u112 112)⟩,⟨⟨Z1724,(R Z7183 u77 77),Z1724,Z1724⟩,(R u127 Z2856 127),(R (R u69 Z4488 69) u112 112),Z5678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1752,(R Z7203 u85 85),Z1752,Z1752⟩,Z2897,(R u69 Z4520 69)⟩,⟨⟨Z564,(R (R Z6714 u68 68) u70 70),Z564,Z564⟩,⟨(R u7 Z1992 7),(R Z7529 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3437,(R Z4838 u76 76)⟩,⟨⟨Z979,(R (R Z6820 u68 68) u85 85),Z979,Z979⟩,⟨Z2257,(R Z7844 u116 116),Z2257,Z2257⟩,Z3776,(R Z5128 u84 84)⟩,⟨⟨Z1349,(R Z6955 u70 70),Z1349,Z1349⟩,Z2623,(R (R u69 Z4152 69) u84 84),(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5732 u112 112),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1818,(R Z7296 u77 77),Z1818,Z1818⟩,(R u121 Z2961 121),(R u69 Z4600 69)⟩,⟨⟨Z663,(R Z6739 u68 68),Z663,Z663⟩,⟨(R u57 Z2086 57),(R Z7632 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3519,(R Z4866 u76 76)⟩,⟨⟨Z1041,(R Z6859 u68 68),Z1041,Z1041⟩,Z2295,Z3840,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨Z1396,(R Z7037 u77 77),Z1396,Z1396⟩,Z2672,(R (R u69 Z4228 69) u112 112),(R Z5481 u112 112)⟩⟩,⟨⟨⟨Z453,(R Z5796 u112 112),Z453,Z453⟩,⟨Z1835,(R (R Z7333 u77 77) u85 85),Z1835,Z1835⟩,(R u64 Z3089 64),(R u69 Z4688 69)⟩,⟨⟨(R u1 Z817 1),(R (R Z6764 u68 68) u77 77),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2183,(R Z7695 u116 116),Z2183,Z2183⟩,Z3593,(R Z4909 u84 84)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z6886 u70 70),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,Z2402,(R (R u69 Z3996 69) u76 76),(R Z5228 u112 112)⟩,⟨⟨Z1461,(R Z7070 u85 85),Z1461,Z1461⟩,Z2719,(R u69 Z4304 69),(R Z5535 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z5848 u112 112),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R Z1893 u5 5),Z7490,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z3326,(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨Z926,(R Z6799 u68 68),Z926,Z926⟩,⟨(R Z2239 u123 123),(R Z7774 u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3708,Z5034⟩,⟨⟨(R u121 Z1268 121),(R (R Z6918 u70 70) u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2560,(R u69 Z4080 69),Z5332⟩,⟨⟨(R u96 Z1638 96),Z7133,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u126 Z2812 126),(R u69 Z4388 69),Z5661⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5689 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7232 u85 85) u101 101),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R (R Z2925 u116 116) u128 128),(R u69 Z4536 69)⟩,⟨⟨Z569,(R (R (R Z6719 u68 68) u70 70) u85 85),Z569,Z569⟩,⟨Z2041,(R (R Z7572 u85 85) u101 101),Z2041,Z2041⟩,Z3446,(R (R Z4842 u76 76) u112 112)⟩,⟨⟨Z984,(R (R (R Z6827 u68 68) u85 85) u116 116),Z984,Z984⟩,Z2261,Z3783,(R Z5133 u84 84)⟩,⟨⟨Z1365,(R (R Z6974 u70 70) u85 85),Z1365,Z1365⟩,Z2651,(R (R u69 Z4168 69) u84 84),(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z5754 u112 112),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1823,(R Z7302 u77 77),Z1823,Z1823⟩,(R u126 (R u121 Z2992 121) 126),(R u69 Z4628 69)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R Z6749 u68 68),(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u121 Z2121 121),(R Z7638 u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3531,(R Z4873 u76 76)⟩,⟨⟨Z1077,(R Z6864 u68 68),Z1077,Z1077⟩,(R (R Z2342 u101 101) u125 125),Z3864,(R Z5180 u84 84)⟩,⟨⟨Z1404,Z7043,Z1404,Z1404⟩,Z2676,(R u69 Z4248 69),(R Z5492 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),(R Z5800 u112 112),(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨Z1845,(R Z7357 u77 77),Z1845,Z1845⟩,(R (R (R Z3119 u116 116) u123 123) u128 128),(R u69 Z4712 69)⟩,⟨⟨Z877,(R (R Z6770 u68 68) u77 77),Z877,Z877⟩,⟨Z2188,Z7743,Z2188,Z2188⟩,Z3610,(R Z4945 u112 112)⟩,⟨⟨(R u7 Z1143 7),(R Z6893 u70 70),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R u69 Z4016 69) u76 76),(R Z5251 u112 112)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),Z7075,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2743 u54 54) u61 61),(R u69 Z4328 69),(R Z5559 u112 112)⟩⟩,⟨⟨⟨Z550,Z5860,Z550,Z550⟩,⟨Z1928,(R Z7499 u116 116),Z1928,Z1928⟩,Z3352,(R Z4774 u76 76)⟩,⟨⟨Z943,(R Z6808 u68 68),Z943,Z943⟩,⟨Z2245,(R Z7801 u116 116),Z2245,Z2245⟩,Z3715,Z5052⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z6925 u70 70) u77 77),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2585 u54 54) u58 58),(R (R u69 Z4096 69) u112 112),Z5354⟩,⟨⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z7165 u116 116),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R u126 Z2818 126),(R u69 Z4408 69),Z5667⟩⟩⟩,⟨⟨⟨⟨Z161,Z5694,Z161,Z161⟩,⟨Z1788,(R Z7266 u101 101),Z1788,Z1788⟩,(R u57 Z2940 57),(R u69 Z4560 69)⟩,⟨⟨Z615,(R (R Z6726 u68 68) u70 70),Z615,Z615⟩,⟨Z2051,Z7590,Z2051,Z2051⟩,Z3456,(R Z4847 u76 76)⟩,⟨⟨Z988,(R Z6841 u68 68),Z988,Z988⟩,Z2276,Z3805,(R Z5138 u84 84)⟩,⟨⟨Z1373,(R Z6988 u70 70),Z1373,Z1373⟩,(R (R Z2660 u116 116) u123 123),(R (R u69 Z4184 69) u84 84),Z5446⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5765,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1827,(R (R Z7308 u77 77) u85 85),Z1827,Z1827⟩,(R u57 Z3020 57),(R (R u69 Z4652 69) u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z6754 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7648 u85 85),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3564,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6868 u68 68),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u126 Z2380 126),Z3881,(R Z5188 u84 84)⟩,⟨⟨Z1414,(R Z7054 u77 77),Z1414,Z1414⟩,Z2680,(R u69 Z4272 69),Z5523⟩⟩,⟨⟨⟨(R (R Z492 u66 66) u76 76),(R Z5820 u112 112),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z7393 u77 77) u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u127 Z3257 127),(R Z4737 u76 76)⟩,⟨⟨Z908,(R Z6783 u68 68),Z908,Z908⟩,⟨Z2216,Z7753,Z2216,Z2216⟩,Z3645,(R Z4995 u112 112)⟩,⟨⟨(R Z1203 u32 32),(R Z6897 u70 70),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u57 Z2512 57),(R (R u69 Z4036 69) u76 76),(R Z5292 u112 112)⟩,⟨⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z7079,(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,(R (R (R Z2769 u85 85) u101 101) u125 125),(R u69 Z4348 69),(R Z5569 u112 112)⟩⟩,⟨⟨⟨Z554,(R Z6106 u77 77),Z554,Z554⟩,⟨Z1961,(R (R Z7506 u85 85) u101 101),Z1961,Z1961⟩,Z3384,(R Z4793 u76 76)⟩,⟨⟨Z971,(R (R Z6812 u68 68) u101 101),Z971,Z971⟩,⟨Z2249,(R Z7813 u116 116),Z2249,Z2249⟩,Z3738,(R (R Z5081 u84 84) u112 112)⟩,⟨⟨Z1322,(R (R Z6934 u70 70) u85 85),Z1322,Z1322⟩,(R Z2608 u116 116),(R u69 Z4112 69),Z5358⟩,⟨⟨(R u1 Z1672 1),(R Z7175 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2851 u63 63),(R u69 Z4476 69),(R Z5673 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z263,Z5700,Z263,Z263⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z7285 u116 116),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,(R u57 Z2947 57),(R u69 Z4580 69)⟩,⟨⟨Z652,(R Z6734 u68 68),Z652,Z652⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7601,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3501,(R (R Z4861 u76 76) u112 112)⟩,⟨⟨Z1025,(R Z6849 u68 68),Z1025,Z1025⟩,(R (R Z2291 u76 76) u112 112),Z3824,(R Z5151 u84 84)⟩,⟨⟨(R Z1390 u123 123),(R Z6996 u70 70),(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2668,(R u69 Z4208 69),Z5452⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5772 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1831,(R (R Z7320 u77 77) u85 85),Z1831,Z1831⟩,(R u57 Z3033 57),(R (R u69 Z4668 69) u112 112)⟩,⟨⟨Z758,(R Z6760 u68 68),Z758,Z758⟩,⟨Z2169,(R (R Z7665 u85 85) u116 116),Z2169,Z2169⟩,Z3570,(R Z4892 u76 76)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R Z6876 u68 68) u116 116),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,(R u126 Z2393 126),(R (R (R u69 Z3980 69) u76 76) u84 84),Z5210⟩,⟨⟨(R u96 Z1427 96),(R (R Z7062 u77 77) u101 101),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2684,(R (R u69 Z4288 69) u112 112),Z5527⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R Z5839 u112 112),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1874,Z7449,Z1874,Z1874⟩,(R u64 (R u62 Z3275 62) 64),(R Z4748 u76 76)⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u84 84),(R (R Z6794 u68 68) u85 85),(R (R (R Z914 u66 66) u81 81) u84 84),(R (R (R Z914 u66 66) u81 81) u84 84)⟩,⟨Z2224,(R Z7761 u116 116),Z2224,Z2224⟩,Z3670,Z5010⟩,⟨⟨(R u57 Z1239 57),(R (R Z6911 u70 70) u101 101),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2535 121),(R u69 Z4060 69),Z5303⟩,⟨⟨(R u96 Z1580 96),(R Z7089 u101 101),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u126 Z2803 126),(R u69 Z4364 69),(R Z5656 u112 112)⟩⟩,⟨⟨⟨Z558,(R Z6354 u85 85),Z558,Z558⟩,⟨(R (R Z1974 u70 70) u101 101),Z7518,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,Z3425,(R Z4814 u76 76)⟩,⟨⟨Z975,(R (R Z6816 u68 68) u116 116),Z975,Z975⟩,⟨Z2253,(R Z7825 u116 116),Z2253,Z2253⟩,Z3754,(R Z5100 u84 84)⟩,⟨⟨(R Z1339 u94 94),(R Z6942 u70 70),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2613,(R (R u69 Z4132 69) u84 84),Z5376⟩,⟨⟨Z1726,(R (R Z7186 u77 77) u116 116),Z1726,Z1726⟩,(R u127 Z2862 127),(R u69 Z4496 69),(R Z5680 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5685,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1755,Z7207,Z1755,Z1755⟩,Z2908,(R u69 Z4524 69)⟩,⟨⟨Z565,(R (R (R Z6715 u68 68) u70 70) u77 77),Z565,Z565⟩,⟨(R u7 Z1993 7),(R Z7559 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3439,(R Z4839 u76 76)⟩,⟨⟨Z980,(R (R Z6821 u68 68) u85 85),Z980,Z980⟩,Z2258,Z3778,(R Z5130 u84 84)⟩,⟨⟨Z1358,(R (R Z6957 u70 70) u116 116),Z1358,Z1358⟩,Z2630,(R (R u69 Z4156 69) u84 84),(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5735 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1819,(R Z7298 u77 77),Z1819,Z1819⟩,(R u121 Z2962 121),(R u69 Z4604 69)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6744 u68 68),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u57 Z2089 57),(R Z7633 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521,(R (R Z4869 u76 76) u112 112)⟩,⟨⟨(R Z1044 u5 5),(R (R Z6861 u68 68) u116 116),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2310,Z3854,(R (R Z5174 u84 84) u112 112)⟩,⟨⟨Z1397,Z7038,Z1397,Z1397⟩,Z2673,(R u69 Z4232 69),(R Z5488 u112 112)⟩⟩,⟨⟨⟨Z456,(R Z5797 u112 112),Z456,Z456⟩,⟨Z1836,(R (R Z7334 u77 77) u85 85),Z1836,Z1836⟩,(R u64 Z3090 64),(R u69 Z4696 69)⟩,⟨⟨(R u1 Z823 1),(R (R Z6765 u68 68) u77 77),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2185,(R Z7728 u116 116),Z2185,Z2185⟩,Z3594,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R u7 Z1132 7),(R Z6887 u70 70),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2423,(R (R u69 Z4004 69) u76 76),Z5231⟩,⟨⟨Z1464,Z7071,Z1464,Z1464⟩,Z2735,(R u69 Z4308 69),Z5542⟩⟩,⟨⟨⟨Z547,(R Z5850 u112 112),Z547,Z547⟩,⟨(R Z1897 u5 5),Z7491,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z3337,(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z938,(R (R Z6804 u68 68) u116 116),Z938,Z938⟩,⟨Z2242,(R Z7792 u116 116),Z2242,Z2242⟩,Z3710,(R Z5036 u112 112)⟩,⟨⟨(R u121 Z1274 121),(R (R Z6919 u70 70) u77 77),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2576,(R u69 Z4084 69),(R Z5333 u112 112)⟩,⟨⟨(R u96 Z1640 96),Z7141,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u126 Z2813 126),(R u69 Z4392 69),Z5663⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5690 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7234 u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R (R Z2926 u116 116) u128 128),(R u69 Z4540 69)⟩,⟨⟨Z570,(R (R Z6720 u68 68) u70 70),Z570,Z570⟩,⟨Z2042,(R (R Z7576 u85 85) u116 116),Z2042,Z2042⟩,Z3447,(R Z4843 u76 76)⟩,⟨⟨Z985,(R Z6829 u68 68),Z985,Z985⟩,Z2262,Z3784,(R Z5134 u84 84)⟩,⟨⟨Z1369,(R (R (R Z6976 u70 70) u85 85) u101 101),Z1369,Z1369⟩,Z2652,(R (R u69 Z4172 69) u84 84),Z5425⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5755,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1824,(R Z7303 u77 77),Z1824,Z1824⟩,(R u126 (R u121 Z2996 121) 126),(R u69 Z4636 69)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R Z6751 u68 68),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z2136,(R Z7639 u85 85),Z2136,Z2136⟩,Z3534,(R Z4874 u76 76)⟩,⟨⟨Z1079,(R Z6865 u68 68),Z1079,Z1079⟩,(R (R (R Z2345 u77 77) u101 101) u125 125),Z3866,(R Z5181 u84 84)⟩,⟨⟨Z1408,Z7044,Z1408,Z1408⟩,Z2677,(R u69 Z4256 69),Z5494⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z5814,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨Z1846,(R (R Z7360 u77 77) u116 116),Z1846,Z1846⟩,(R (R Z3120 u123 123) u128 128),(R u69 Z4716 69)⟩,⟨⟨Z879,(R (R Z6772 u68 68) u77 77),Z879,Z879⟩,⟨Z2189,(R Z7746 u116 116),Z2189,Z2189⟩,Z3611,Z4946⟩,⟨⟨(R u7 Z1145 7),(R Z6894 u70 70),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u64 Z2462 64),(R (R u69 Z4020 69) u76 76),Z5255⟩,⟨⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z7076 u101 101),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,(R (R Z2744 u54 54) u61 61),(R u69 Z4332 69),Z5563⟩⟩,⟨⟨⟨Z551,Z5866,Z551,Z551⟩,⟨Z1931,(R Z7501 u85 85),Z1931,Z1931⟩,Z3353,(R Z4782 u76 76)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z6809 u68 68),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2246,(R (R Z7806 u101 101) u116 116),Z2246,Z2246⟩,Z3716,Z5054⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2586 u54 54) u58 58),(R u69 Z4100 69),Z5355⟩,⟨⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z7168 u116 116),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2821,(R u69 Z4412 69),Z5668⟩⟩⟩,⟨⟨⟨⟨Z162,Z5695,Z162,Z162⟩,⟨Z1791,Z7267,Z1791,Z1791⟩,(R u57 Z2941 57),(R (R u69 Z4564 69) u112 112)⟩,⟨⟨Z618,(R Z6731 u68 68),Z618,Z618⟩,⟨Z2053,(R Z7591 u101 101),Z2053,Z2053⟩,Z3471,(R (R Z4852 u76 76) u112 112)⟩,⟨⟨Z989,(R Z6843 u68 68),Z989,Z989⟩,Z2282,Z3806,(R Z5142 u84 84)⟩,⟨⟨Z1375,(R (R Z6990 u70 70) u116 116),Z1375,Z1375⟩,(R (R Z2663 u116 116) u123 123),(R u69 Z4192 69),(R Z5447 u112 112)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5768 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1828,(R Z7309 u77 77),Z1828,Z1828⟩,(R u57 Z3021 57),(R (R u69 Z4656 69) u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z6757 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7650 u85 85) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3566,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6869 u68 68) u101 101),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u126 Z2382 126),(R u69 Z3898 69),(R Z5190 u84 84)⟩,⟨⟨(R Z1415 u32 32),(R Z7055 u77 77),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2681,(R u69 Z4276 69),Z5524⟩⟩,⟨⟨⟨Z503,(R Z5821 u112 112),Z503,Z503⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z7399 u85 85),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z4744 u76 76) u112 112)⟩,⟨⟨(R (R (R Z911 u66 66) u81 81) u84 84),(R Z6789 u68 68),(R (R (R Z911 u66 66) u81 81) u84 84),(R (R (R Z911 u66 66) u81 81) u84 84)⟩,⟨Z2217,(R Z7754 u101 101),Z2217,Z2217⟩,Z3647,Z4996⟩,⟨⟨(R u96 Z1223 96),(R (R Z6899 u70 70) u116 116),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u57 Z2518 57),(R (R u69 Z4040 69) u76 76),(R Z5293 u112 112)⟩,⟨⟨Z1553,(R Z7080 u116 116),Z1553,Z1553⟩,(R (R (R Z2770 u85 85) u101 101) u125 125),(R u69 Z4352 69),(R Z5570 u112 112)⟩⟩,⟨⟨⟨Z555,Z6154,Z555,Z555⟩,⟨Z1962,(R Z7508 u85 85),Z1962,Z1962⟩,Z3385,(R Z4797 u76 76)⟩,⟨⟨Z972,(R Z6813 u68 68),Z972,Z972⟩,⟨Z2250,(R Z7815 u116 116),Z2250,Z2250⟩,Z3739,(R Z5088 u84 84)⟩,⟨⟨Z1328,(R Z6939 u70 70),Z1328,Z1328⟩,(R Z2610 u116 116),(R u69 Z4116 69),Z5360⟩,⟨⟨Z1712,(R (R Z7176 u77 77) u85 85),Z1712,Z1712⟩,Z2852,(R u69 Z4480 69),Z5676⟩⟩⟩,⟨⟨⟨⟨Z266,Z5702,Z266,Z266⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7288 u116 116),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u69 Z4584 69)⟩,⟨⟨Z653,(R Z6735 u68 68),Z653,Z653⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z7621 u101 101) u116 116),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z3503,(R Z4862 u76 76)⟩,⟨⟨Z1028,(R Z6856 u68 68),Z1028,Z1028⟩,(R Z2292 u76 76),Z3830,(R (R Z5158 u84 84) u112 112)⟩,⟨⟨(R Z1391 u123 123),(R (R Z6999 u70 70) u116 116),(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2669,(R u69 Z4212 69),(R Z5466 u112 112)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1832,(R Z7322 u77 77),Z1832,Z1832⟩,(R u57 Z3034 57),(R u69 Z4676 69)⟩,⟨⟨Z771,(R Z6761 u68 68),Z771,Z771⟩,⟨Z2173,(R (R (R Z7676 u85 85) u101 101) u116 116),Z2173,Z2173⟩,Z3572,(R Z4898 u76 76)⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R (R Z6879 u68 68) u116 116),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R u126 Z2394 126),(R (R u69 Z3984 69) u76 76),Z5223⟩,⟨⟨(R u96 Z1433 96),(R Z7063 u77 77),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2685,(R u69 Z4292 69),Z5528⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R Z5843 u112 112),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1876,(R Z7481 u116 116),Z1876,Z1876⟩,(R u64 (R u62 Z3276 62) 64),(R Z4749 u76 76)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z6795 u68 68),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2228,(R Z7764 u116 116),Z2228,Z2228⟩,Z3677,Z5015⟩,⟨⟨(R u57 Z1242 57),(R Z6912 u70 70),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2538 121),(R u69 Z4064 69),Z5315⟩,⟨⟨(R u127 (R u96 Z1583 96) 127),Z7090,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,(R u126 Z2806 126),(R u69 Z4376 69),Z5657⟩⟩,⟨⟨⟨Z560,Z6386,Z560,Z560⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z7520 u116 116),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,Z3427,(R Z4817 u76 76)⟩,⟨⟨Z976,(R Z6817 u68 68),Z976,Z976⟩,⟨Z2254,(R Z7828 u116 116),Z2254,Z2254⟩,Z3756,(R Z5103 u84 84)⟩,⟨⟨(R Z1340 u94 94),(R (R Z6947 u70 70) u85 85),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2618,(R (R u69 Z4136 69) u84 84),Z5380⟩,⟨⟨Z1729,Z7192,Z1729,Z1729⟩,(R (R Z2874 u87 87) u103 103),(R u69 Z4500 69),Z5681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z5687 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1759 u97 97),Z7211,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2914,(R (R u69 Z4528 69) u112 112)⟩,⟨⟨Z566,(R (R Z6717 u68 68) u70 70),Z566,Z566⟩,⟨(R u7 Z1996 7),(R Z7562 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443,(R Z4840 u76 76)⟩,⟨⟨Z982,(R (R Z6822 u68 68) u85 85),Z982,Z982⟩,Z2259,Z3780,(R (R Z5131 u84 84) u112 112)⟩,⟨⟨Z1363,(R Z6961 u70 70),Z1363,Z1363⟩,Z2632,(R (R u69 Z4160 69) u84 84),(R Z5400 u112 112)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5736 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1821,(R Z7300 u77 77),Z1821,Z1821⟩,(R u121 Z2963 121),(R u69 Z4616 69)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z6746 u68 68) u116 116),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u121 Z2112 121),(R Z7635 u85 85),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3527,(R Z4870 u76 76)⟩,⟨⟨(R Z1046 u5 5),(R Z6862 u68 68),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R (R Z2316 u46 46) u61 61),Z3859,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨Z1398,Z7039,Z1398,Z1398⟩,Z2674,(R u69 Z4240 69),(R Z5490 u112 112)⟩⟩,⟨⟨⟨Z459,(R Z5798 u112 112),Z459,Z459⟩,⟨Z1837,(R (R (R Z7337 u77 77) u85 85) u101 101),Z1837,Z1837⟩,(R Z3095 u58 58),(R u69 Z4700 69)⟩,⟨⟨Z864,(R (R Z6766 u68 68) u77 77),Z864,Z864⟩,⟨Z2186,(R Z7739 u116 116),Z2186,Z2186⟩,Z3595,Z4921⟩,⟨⟨(R u7 Z1135 7),(R Z6888 u70 70),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2427 u63 63),(R (R u69 Z4008 69) u76 76),Z5247⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z7072,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2740 u54 54) u61 61),(R u69 Z4316 69),(R Z5544 u112 112)⟩⟩,⟨⟨⟨Z548,Z5854,Z548,Z548⟩,⟨Z1924,Z7492,Z1924,Z1924⟩,Z3341,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z940,(R (R Z6806 u68 68) u85 85),Z940,Z940⟩,⟨Z2243,Z7798,Z2243,Z2243⟩,Z3712,(R Z5038 u112 112)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R (R Z2581 u54 54) u58 58),(R u69 Z4088 69),Z5352⟩,⟨⟨(R u96 Z1649 96),(R Z7146 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u126 Z2815 126),(R (R u69 Z4396 69) u112 112),(R Z5665 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5691 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7253,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R (R Z2930 u116 116) u128 128),(R u69 Z4548 69)⟩,⟨⟨Z572,(R (R Z6723 u68 68) u70 70),Z572,Z572⟩,⟨Z2044,Z7578,Z2044,Z2044⟩,Z3449,(R Z4845 u76 76)⟩,⟨⟨Z986,(R (R Z6837 u68 68) u116 116),Z986,Z986⟩,Z2270,Z3793,(R Z5135 u84 84)⟩,⟨⟨Z1370,(R (R Z6978 u70 70) u85 85),Z1370,Z1370⟩,Z2655,(R (R u69 Z4176 69) u84 84),Z5443⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5757,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1825,(R Z7306 u77 77),Z1825,Z1825⟩,(R u126 (R u121 Z2997 121) 126),(R u69 Z4640 69)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R (R Z6752 u68 68) u85 85),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z2138,(R (R Z7641 u85 85) u116 116),Z2138,Z2138⟩,Z3546,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z1082,(R Z6866 u68 68),Z1082,Z1082⟩,(R (R (R Z2346 u77 77) u101 101) u125 125),Z3868,(R Z5185 u84 84)⟩,⟨⟨Z1409,Z7049,Z1409,Z1409⟩,Z2678,(R u69 Z4260 69),Z5521⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),(R Z5817 u112 112),(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,⟨Z1849,(R Z7365 u77 77),Z1849,Z1849⟩,(R u126 Z3207 126),(R u69 Z4724 69)⟩,⟨⟨Z882,(R (R Z6775 u68 68) u77 77),Z882,Z882⟩,⟨Z2207,Z7749,Z2207,Z2207⟩,Z3613,Z4950⟩,⟨⟨Z1182,(R (R Z6895 u70 70) u101 101),Z1182,Z1182⟩,Z2507,(R (R (R u69 Z4024 69) u76 76) u112 112),Z5256⟩,⟨⟨(R (R (R Z1496 u77 77) u94 94) u125 125),Z7077,(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,(R (R Z2766 u101 101) u125 125),(R u69 Z4340 69),(R Z5566 u112 112)⟩⟩,⟨⟨⟨Z552,Z5869,Z552,Z552⟩,⟨Z1937,(R Z7502 u85 85),Z1937,Z1937⟩,Z3355,(R Z4790 u76 76)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z6810 u68 68),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2247,Z7808,Z2247,Z2247⟩,Z3733,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z6927 u70 70) u77 77),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2596,(R u69 Z4104 69),(R Z5356 u112 112)⟩,⟨⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z7173 u77 77),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2825,(R u69 Z4416 69),Z5669⟩⟩⟩,⟨⟨⟨⟨Z163,Z5696,Z163,Z163⟩,⟨Z1799,(R Z7270 u116 116),Z1799,Z1799⟩,(R u57 Z2945 57),(R u69 Z4572 69)⟩,⟨⟨(R Z620 u5 5),(R (R Z6732 u68 68) u77 77),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z2068,(R Z7595 u116 116),Z2068,Z2068⟩,Z3489,(R Z4856 u76 76)⟩,⟨⟨Z990,(R Z6844 u68 68),Z990,Z990⟩,(R Z2289 u112 112),Z3821,(R Z5146 u84 84)⟩,⟨⟨Z1384,(R Z6993 u70 70),Z1384,Z1384⟩,(R (R Z2664 u116 116) u123 123),(R u69 Z4196 69),Z5448⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5770 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1829,(R Z7310 u77 77),Z1829,Z1829⟩,(R u57 Z3022 57),(R (R u69 Z4660 69) u112 112)⟩,⟨⟨(R u7 Z719 7),(R (R Z6758 u68 68) u101 101),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7654 u85 85) u101 101),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3568,(R (R Z4886 u76 76) u112 112)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z6872 u68 68) u101 101) u116 116),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u126 Z2384 126),(R u69 Z3966 69),Z5198⟩,⟨⟨(R u96 Z1421 96),(R (R Z7056 u77 77) u85 85),(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2682,(R u69 Z4280 69),(R Z5525 u112 112)⟩⟩,⟨⟨⟨Z514,Z5835,Z514,Z514⟩,⟨(R (R Z1870 u68 68) u116 116),(R (R Z7428 u85 85) u101 101),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z4745 u76 76)⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R (R Z6791 u68 68) u116 116),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨Z2220,(R (R Z7757 u101 101) u116 116),Z2220,Z2220⟩,Z3649,Z4999⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z6901 u70 70) u77 77),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R u57 Z2524 57),(R (R u69 Z4044 69) u76 76),(R Z5294 u112 112)⟩,⟨⟨(R Z1574 u32 32),Z7082,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2771 u85 85) u101 101) u125 125),(R u69 Z4356 69),Z5653⟩⟩,⟨⟨⟨Z556,(R Z6234 u77 77),Z556,Z556⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z7510 u85 85) u116 116),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,Z3386,(R Z4801 u76 76)⟩,⟨⟨Z973,(R Z6814 u68 68),Z973,Z973⟩,⟨Z2251,(R Z7817 u116 116),Z2251,Z2251⟩,Z3752,(R Z5092 u84 84)⟩,⟨⟨(R Z1336 u94 94),(R (R Z6940 u70 70) u101 101),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2611,(R (R u69 Z4124 69) u84 84),Z5361⟩,⟨⟨Z1723,(R Z7179 u77 77),Z1723,Z1723⟩,(R u127 Z2853 127),(R u69 Z4484 69),Z5677⟩⟩⟩,⟨⟨⟨⟨Z267,Z5703,Z267,Z267⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z7294 u77 77),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u121 Z2951 121),(R u69 Z4592 69)⟩,⟨⟨Z654,(R Z6737 u68 68),Z654,Z654⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z7625 u116 116),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3505,(R Z4864 u76 76)⟩,⟨⟨Z1032,(R (R Z6857 u68 68) u101 101),Z1032,Z1032⟩,(R (R Z2293 u76 76) u112 112),Z3833,(R Z5170 u84 84)⟩,⟨⟨(R Z1393 u123 123),(R Z7012 u70 70),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2670,(R u69 Z4216 69),(R Z5474 u112 112)⟩⟩,⟨⟨⟨Z440,(R Z5789 u112 112),Z440,Z440⟩,⟨Z1833,(R Z7327 u77 77),Z1833,Z1833⟩,Z3071,(R u69 Z4680 69)⟩,⟨⟨(R Z779 u32 32),(R (R Z6762 u68 68) u116 116),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2177,(R (R Z7683 u85 85) u116 116),Z2177,Z2177⟩,Z3585,(R Z4899 u76 76)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R Z6883 u68 68) u116 116),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,(R Z2396 u112 112),(R (R u69 Z3988 69) u76 76),Z5224⟩,⟨⟨(R (R Z1444 u76 76) u84 84),(R Z7064 u77 77),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2686,(R u69 Z4296 69),Z5529⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z5844 u112 112),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨Z1877,(R Z7484 u116 116),Z1877,Z1877⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z4756 u76 76) u84 84)⟩,⟨⟨Z917,(R Z6796 u68 68),Z917,Z917⟩,⟨Z2233,(R Z7766 u116 116),Z2233,Z2233⟩,Z3691,Z5019⟩,⟨⟨(R u57 Z1248 57),(R Z6913 u70 70),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2544 121),(R u69 Z4068 69),Z5328⟩,⟨⟨(R u127 (R u96 Z1586 96) 127),Z7103,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,(R u126 Z2807 126),(R u69 Z4380 69),Z5658⟩⟩,⟨⟨⟨Z562,Z6614,Z562,Z562⟩,⟨(R u7 Z1981 7),Z7523,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3428,(R (R Z4819 u76 76) u112 112)⟩,⟨⟨Z977,(R (R Z6818 u68 68) u85 85),Z977,Z977⟩,⟨Z2255,(R (R Z7835 u101 101) u116 116),Z2255,Z2255⟩,Z3763,(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z1341,(R Z6948 u70 70),Z1341,Z1341⟩,Z2619,(R (R u69 Z4144 69) u84 84),(R Z5383 u112 112)⟩,⟨⟨Z1749,Z7198,Z1749,Z1749⟩,Z2878,(R u69 Z4508 69),Z5682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16110 ok16110)
