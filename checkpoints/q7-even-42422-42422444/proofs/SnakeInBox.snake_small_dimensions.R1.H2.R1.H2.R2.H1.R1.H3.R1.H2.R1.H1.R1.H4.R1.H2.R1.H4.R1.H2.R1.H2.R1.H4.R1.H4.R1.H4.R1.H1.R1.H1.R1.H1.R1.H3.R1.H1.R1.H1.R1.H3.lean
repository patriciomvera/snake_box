import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25273 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 85765799706652) (lf 155659) (lf 155659)) (node (lf 12101532535098123534404) (lf 117653516009524) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9224444023324234498218) (lf 1080983764853276744) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375473) (lf 82466593603606) (lf 3375473) (lf 3375473))) (node (node (lf 14765236378) (lf 819749693805658152) (lf 14765236378) (lf 14765236378)) (node (lf 1098999269854716114) (lf 1117012562409111604) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1859795) (lf 8855473108646722584676) (lf 1859795) (lf 1859795)) (node (lf 112155286732811) (lf 972870983906312228) (lf 112155286732811) (lf 112155286732811))) (node (node (lf 3288703013) (lf 1008918473160097832) (lf 3288703013) (lf 3288703013)) (node (lf 15101305051) (lf 918839882200645690) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 138004682096688) (lf 3482023) (lf 3482023)) (node (lf 1080949679992307736) (lf 118753162035248) (lf 1080949679992307736) (lf 1080949679992307736))) (node (node (lf 11584834533905444192282) (lf 1080958476085575724) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 61029942616103) (lf 1144046255204073530) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 108857020432396) (lf 3227975) (lf 3227975)) (lf 112155286896664))) (node (node (node (lf 1207006483456303114) (lf 7527091322972686172188) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 42336231399437) (lf 1035933474257109044) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 1080992560946430024) (lf 69826572574827) (lf 69826572574827)) (node (lf 3449251) (lf 101165136740374) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652056) (lf 105557411659816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9076798002144061571222) (lf 1080992560946430004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 138000118136844) (lf 7986798647) (lf 7986798647)) (node (lf 112155286781963) (lf 972886377069330468) (lf 112155286781963) (lf 112155286781963))) (node (node (lf 7449468967) (lf 1008926169741606952) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701855) (lf 125351037042746) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 82464848642060) (lf 3162391) (lf 3162391)) (node (lf 94562832187416) (lf 1044953867785797700) (lf 94562832187416) (lf 94562832187416))) (node (node (lf 96111964126363120197550110) (lf 963864884029227052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8781695141208057757862) (lf 8855355995265201438784) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 1044919782924828692) (lf 3244369) (lf 3244369)) (lf 981901273039798296))) (node (node (node (lf 84023517438318590189256710) (lf 1144000075715264540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5302214727) (lf 954875276826345524) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 8265105231896812109908) (lf 1974385) (lf 1974385)) (node (lf 3892510731) (lf 84667764310042) (lf 3892510731) (lf 3892510731))) (node (node (lf 56628540153895) (lf 1026920777309929512) (lf 56628540153895) (lf 56628540153895)) (node (lf 53332287332377) (lf 864791188845625398) (lf 53332287332377) (lf 53332287332377)) (node (lf 206716307046488) (lf 137999044444186) (lf 206716307046488) (lf 206716307046488)) (node (lf 125351037042699) (lf 972878685722574886) (lf 125351037042699) (lf 125351037042699))) (node (node (lf 3557072917) (lf 1117024657037197352) (lf 3557072917) (lf 3557072917)) (node (lf 53332690018385) (lf 1080980466318344250) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 130849265844236) (lf 3309863) (lf 3309863)) (node (lf 123151745187864) (lf 1071984262045827152) (lf 123151745187864) (lf 123151745187864))) (node (node (lf 4765294659) (lf 9150539918246993887276) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 9150593972437638709312) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 101166210138132) (lf 3440987) (lf 3440987)) (lf 1035947767908483096))) (node (node (node (lf 85231410240267290920763402) (lf 8633995046589074866204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1728595) (lf 1080980466318344244) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 9150593984532266614870) (lf 974899) (lf 974899)) (node (lf 131948911853579) (lf 127550328537120) (lf 131948911853579) (lf 131948911853579))) (node (node (lf 1400875) (lf 918839882200645672) (lf 1400875) (lf 1400875)) (node (lf 136354476007636) (lf 1144014369366540342) (lf 136354476007636) (lf 136354476007636)) (node (lf 69826438225983) (lf 138004682096672) (lf 69826438225983) (lf 69826438225983)) (node (lf 1080992560946429963) (lf 8560262118987189125158) (lf 1080992560946429963) (lf 1080992560946429963))) (node (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 1026943867054456890) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 5368971276) (lf 3326257) (lf 3326257)) (lf 117653516009496)) (node (node (lf 1753287) (lf 100059450884148) (lf 1753287) (lf 1753287)) (node (lf 136355549880550) (lf 1053958868151468104) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506533) (lf 118753161936916) (lf 3506533) (lf 3506533)) (lf 1008892084880736284)))) (node (node (node (node (lf 548883) (lf 954848888547082268) (lf 548883) (lf 548883)) (node (lf 50033081294923) (lf 126450682773556) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177963) (lf 1053965465221333064) (lf 16175177963) (lf 16175177963)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 918828887084204072) (lf 4228128799) (lf 4228128799)) (node (lf 1761367) (lf 1053965465221333044) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 9150639029324633423974) (lf 2040053) (lf 2040053)) (node (lf 123151745187851) (lf 5369102372) (lf 123151745187851) (lf 123151745187851))) (node (node (lf 1417386) (lf 1080976068271767592) (lf 1417386) (lf 1417386)) (node (lf 15101305045) (lf 1008911876090232890) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 138001460625470) (lf 3178765) (lf 3178765)) (node (lf 3489988632) (lf 12348686404) (lf 3489988632) (lf 3489988632))) (node (node (lf 483357) (lf 7527136367765052981292) (lf 483357) (lf 483357)) (node (lf 108203214782563847118798918) (lf 963875879145504832) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408201) (lf 1071975465952673804) (lf 3408201) (lf 3408201)) (lf 123151745351704))) (node (node (node (lf 647215) (lf 8855256896282189807644) (lf 647215) (lf 647215)) (node (lf 1495237412451287052) (lf 1144019866924613684) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 8043735291414593568844) (lf 69826438324327) (lf 69826438324327)) (node (lf 3187075) (lf 82468741349398) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 117653515960360) (lf 2886000675) (lf 2886000675)) (node (lf 53332287348821) (lf 1144046255204073524) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 137999044263956) (lf 16712130775) (lf 16712130775)) (node (lf 123151745237003) (lf 127550328799268) (lf 123151745237003) (lf 123151745237003))) (node (node (lf 62126769446957) (lf 1026943867054456872) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825364418591) (lf 136347495497786) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 91262015406092) (lf 3162395) (lf 3162395)) (node (lf 981879282806915096) (lf 8781560015069509140550) (lf 981879282806915096) (lf 981879282806915096))) (node (node (lf 17047224511) (lf 1035922479140896812) (lf 17047224511) (lf 17047224511)) (node (lf 1908841) (lf 8412670166292385923136) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 5368971284) (lf 3391829) (lf 3391829)) (lf 1053958868151468056))) (node (node (node (lf 1753239) (lf 8412580074508629049372) (lf 1753239) (lf 1753239)) (node (lf 7449862223) (lf 1026932871938015284) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 8412697198885266473044) (lf 62129454063665) (lf 62129454063665)) (node (lf 954848888546885643) (lf 1044919782925172762) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 88859811120685952352403462) (lf 112155286781992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526963769417) (lf 8633941017687197483062) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933496) (lf 137999044706330) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 1053954470104891403) (lf 909818389160558630) (lf 1053954470104891403) (lf 1053954470104891403))) (node (node (lf 11437512784544503578662) (lf 94562832252972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457315872) (lf 1026938369496236090) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522857) (lf 82466593488908) (lf 3522857) (lf 3522857)) (lf 131948911951896)) (node (node (lf 46734412161093) (lf 8265123224305089069100) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139051561) (lf 9371999937318829768768) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 972868784883023892) (lf 3318163) (lf 3318163)) (lf 1080987063388209176))) (node (node (node (lf 14631010459) (lf 8634031075386093895708) (lf 14631010459) (lf 14631010459)) (node (lf 6107586579) (lf 1008923970718318644) (lf 6107586579) (lf 6107586579)) (node (lf 1666396739890462770) (lf 9372026971011221946454) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94561892663307) (lf 118753161936928) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 90068884478223274941366282) (lf 112155286896680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033349713947) (lf 8043735279319965663286) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388959) (lf 137999849750566) (lf 140204310388959) (lf 140204310388959)) (node (lf 85765396856856) (lf 972870983906361386) (lf 85765396856856) (lf 85765396856856))) (node (node (lf 12886417590) (lf 8264961094718503436332) (lf 12886417590) (lf 12886417590)) (node (lf 1876069) (lf 1117015860944044090) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 127550328438796) (lf 3522869) (lf 3522869)) (lf 126450682773528)) (node (node (lf 15436792007) (lf 954863182198259764) (lf 15436792007) (lf 15436792007)) (node (lf 1630363545429098570) (lf 981902372551442504) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424615) (lf 1044943972181000212) (lf 3424615) (lf 3424615)) (lf 1080949679992406044)))) (node (node (node (node (lf 319495) (lf 1026906483658752028) (lf 319495) (lf 319495)) (node (lf 129207314784459) (lf 139646432919604) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177957) (lf 1035953265466703944) (lf 16175177957) (lf 16175177957)) (node (lf 3391859) (lf 7969759134248457289750) (lf 3391859) (lf 3391859))) (node (node (lf 4228112407) (lf 1026915279751708712) (lf 4228112407) (lf 4228112407)) (node (lf 103367511432038939215151126) (lf 1035953265466703924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 9372063010803357253738) (lf 8523817079) (lf 8523817079)) (node (lf 128649974415371) (lf 12348686372) (lf 128649974415371) (lf 128649974415371))) (node (node (lf 1933485) (lf 1035944469373550632) (lf 1933485) (lf 1933485)) (node (lf 14832803997) (lf 1080969471201902650) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 134704670638148) (lf 3293453) (lf 3293453)) (node (lf 116553870016536) (lf 1044939574134472766) (lf 116553870016536) (lf 116553870016536))) (node (node (lf 434221) (lf 8265006130714777223212) (lf 434221) (lf 434221)) (node (lf 131407277777095) (lf 1035933474257174592) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 891795194289242132) (lf 3195211) (lf 3195211)) (lf 139646433034264))) (node (node (node (lf 1812127763) (lf 954848888547131420) (lf 1812127763) (lf 1812127763)) (node (lf 15839371466) (lf 119852807815220) (lf 15839371466) (lf 15839371466)) (node (lf 140203907735787) (lf 8265123241897275113548) (lf 140203907735787) (lf 140203907735787)) (node (lf 3383707) (lf 8560181045397803286550) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 126450682724392) (lf 55528357437477) (lf 55528357437477)) (node (lf 53332287348809) (lf 918834384642457654) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783927) (lf 134700240994326) (lf 17114783927) (lf 17114783927)) (node (lf 131948912001035) (lf 765703200681836582) (lf 131948912001035) (lf 131948912001035))) (node (node (lf 11216124835161333678124) (lf 1053967664244621352) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 140202833862871) (lf 1026932871938015290) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211553) (lf 104457765552140) (lf 3211553) (lf 3211553)) (node (lf 100059182432280) (lf 8560262136579375169606) (lf 100059182432280) (lf 100059182432280))) (node (node (lf 4362592289) (lf 8265060173910305767468) (lf 4362592289) (lf 4362592289)) (node (lf 57731273498665) (lf 9371900858127027437632) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539285) (lf 3221520404) (lf 3539285) (lf 3539285)) (lf 981902372551442456))) (node (node (node (lf 18143619768341) (lf 954848888547246108) (lf 18143619768341) (lf 18143619768341)) (node (lf 62127843418185) (lf 1117004865827602484) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 9150593983432754987092) (lf 132507192107241) (lf 132507192107241)) (node (lf 94560953106443) (lf 127550328438816) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 15436529831) (lf 123151745237032) (lf 15436529831) (lf 15436529831)) (node (lf 123709622509781) (lf 963870381587365942) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056411) (lf 1130531060154433562) (lf 2056411) (lf 2056411)) (node (lf 1008926169741606923) (lf 891803991053746214) (lf 1008926169741606923) (lf 1008926169741606923))) (node (node (lf 101717107957927) (lf 981879282806980652) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709958095064) (lf 1117010363385823290) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375405) (lf 84666958954508) (lf 3375405) (lf 3375405)) (lf 864791188308672536)) (node (node (lf 11953868503918762827842) (lf 8855419034664868462636) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 66527500509225) (lf 1008918473160097864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 5369102356) (lf 3440993) (lf 3440993)) (lf 1117024657037197336))) (node (node (node (lf 18143888236565) (lf 8265105201110486532124) (lf 18143888236565) (lf 18143888236565)) (node (lf 119861130461395) (lf 1080981565829988404) (lf 119861130461395) (lf 119861130461395)) (node (lf 2007251) (lf 8634112174264247173210) (lf 2007251) (lf 2007251)) (node (lf 1053936877918584843) (lf 118753162035232) (lf 1053936877918584843) (lf 1053936877918584843))) (node (node (lf 15704883371) (lf 125351037042728) (lf 15704883371) (lf 15704883371)) (node (lf 1558295504352788506) (lf 8855401025763917086774) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148555360443547838) (lf 138000118186026) (lf 1148555360443547838) (lf 1148555360443547838)) (node (lf 85766739034136) (lf 1044928579018194986) (lf 85766739034136) (lf 85766739034136))) (node (node (lf 16644571321) (lf 918828887084318764) (lf 16644571321) (lf 16644571321)) (node (lf 1603338648727093284) (lf 1080989262411497530) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391803) (lf 972870983906312204) (lf 3391803) (lf 3391803)) (lf 139646432919576)) (node (node (lf 48933703852103) (lf 1026920777309929524) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164155175485482) (lf 1053959967663112264) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3441003) (lf 122052099571732) (lf 3441003) (lf 3441003)) (lf 7084324429206577840156)))) (node (node (node (node (lf 352267) (lf 1116978477548339228) (lf 352267) (lf 352267)) (node (lf 15705260235) (lf 963875879145439284) (lf 15705260235) (lf 15705260235)) (node (lf 15906676909) (lf 1144039658134208584) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 972859988790083606) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777241) (lf 1116987273641295912) (lf 53328528777241) (lf 53328528777241)) (node (lf 119311441649815) (lf 1144039658134208564) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 137998775795724) (lf 8523800679) (lf 8523800679)) (node (lf 100059450884107) (lf 5369266212) (lf 100059450884107) (lf 100059450884107))) (node (node (lf 7449485359) (lf 981902372551442472) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701915) (lf 116553870278714) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 138003608223824) (lf 3244303) (lf 3244303)) (node (lf 136347495235608) (lf 1044946171204288580) (lf 136347495235608) (lf 136347495235608))) (node (node (lf 35738356244535) (lf 9150449846254446313516) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526567) (lf 1144019866924679232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 84666958954516) (lf 3457357) (lf 3457357)) (lf 1008918473160097816))) (node (node (node (lf 46732801187861) (lf 1026906483658801180) (lf 46732801187861) (lf 46732801187861)) (node (lf 5436465227) (lf 128649974579252) (lf 5436465227) (lf 5436465227)) (node (lf 131957436268774) (lf 9150593979034708475980) (lf 131957436268774) (lf 131957436268774)) (node (lf 3506559) (lf 8560289131788860375062) (lf 3506559) (lf 3506559))) (node (node (lf 10773348923201055662114) (lf 139646432870440) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 48934106505241) (lf 1026920777309962294) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039929) (lf 137999044313114) (lf 2039929) (lf 2039929)) (node (lf 116553870278667) (lf 101166210383910) (lf 116553870278667) (lf 116553870278667))) (node (node (lf 3959873587) (lf 1053968763756265512) (lf 3959873587) (lf 3959873587)) (node (lf 139653010940122) (lf 1144026463994478650) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162407) (lf 5368872972) (lf 3162407) (lf 3162407)) (node (lf 112155286732824) (lf 1044946171204337738) (lf 112155286732824) (lf 112155286732824))) (node (node (lf 12953567416) (lf 9150503889449974857772) (lf 12953567416) (lf 12953567416)) (node (lf 66527500755017) (lf 8412697187890150195264) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473751) (lf 5369004052) (lf 3473751) (lf 3473751)) (lf 1080981565829988376))) (node (node (node (lf 1261056275853262868) (lf 1035913683047874588) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12396716465226540220488) (lf 1008922871206674484) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175186152) (lf 9372062998708729348180) (lf 16175186152) (lf 16175186152)) (node (lf 112155286634507) (lf 4563796000) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 57727649128485) (lf 131948912001064) (lf 57727649128485) (lf 57727649128485)) (node (lf 1117015867454570708) (lf 1035927976699035702) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007261) (lf 16443179040) (lf 2007261) (lf 2007261)) (node (lf 1117015860944044043) (lf 8781559997477323096102) (lf 1117015860944044043) (lf 1117015860944044043))) (node (node (lf 105015642841255) (lf 1053936877918650412) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 1053962166686400570) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 2416181260) (lf 3178801) (lf 3178801)) (lf 105557411708952)) (node (node (lf 98530627489893313900199942) (lf 9150593961442522431532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 981901273039798344) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375461) (lf 12348686356) (lf 3375461) (lf 3375461)) (lf 85765799608348))) (node (node (node (lf 18143888187405) (lf 8855491083462813499420) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531272257522516036) (lf 1026940568519524404) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023603) (lf 9150621011627589025888) (lf 2023603) (lf 2023603)) (node (lf 3892740107) (lf 1071984262045827104) (lf 3892740107) (lf 3892740107))) (node (node (lf 3288703019) (lf 136347495497768) (lf 3288703019) (lf 3288703019)) (node (lf 122610245001371) (lf 8855473083357955145782) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 1130525563669954602) (lf 3318163) (lf 3318163)) (node (lf 1008892084880637976) (lf 108857020432432) (lf 1008892084880637976) (lf 1008892084880637976))) (node (node (lf 3959775259) (lf 1008900880973905964) (lf 3959775259) (lf 3959775259)) (node (lf 134156258181349) (lf 1117019159478976570) (lf 134156258181349) (lf 134156258181349)) (node (lf 3195205) (lf 127550328537100) (lf 3195205) (lf 3195205)) (lf 1026926274868150296)) (node (node (lf 57729796874309) (lf 105557411708980) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962059) (lf 1008926169741606984) (lf 131407411962059) (lf 131407411962059)) (node (lf 3162479) (lf 8559982887014198624278) (lf 3162479) (lf 3162479)) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 286731) (lf 864776894657495068) (lf 286731) (lf 286731)) (node (lf 12101532535098593321030) (lf 119852807700532) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9224444023324234301610) (lf 1117012562409111624) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408241) (lf 972859988789985302) (lf 3408241) (lf 3408241))) (node (node (lf 1802397) (lf 94561892663336) (lf 1802397) (lf 1802397)) (node (lf 134154915848402) (lf 1144034160575987764) (lf 134154915848402) (lf 134154915848402)) (node (lf 1859763) (lf 9150621013826612281444) (lf 1859763) (lf 1859763)) (node (lf 116553870114827) (lf 1044928579017981988) (lf 116553870114827) (lf 116553870114827))) (node (node (lf 26941055082509) (lf 1026932871938015272) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832853205) (lf 954868679756480570) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 138001461477438) (lf 3514795) (lf 3514795)) (node (lf 1116978477548142616) (lf 127550328799280) (lf 1116978477548142616) (lf 1116978477548142616))) (node (node (lf 532539) (lf 1116987273641410604) (lf 532539) (lf 532539)) (node (lf 57731273252903) (lf 1144050653250650170) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 1044943972181000204) (lf 3260743) (lf 3260743)) (lf 116553870278680))) (node (node (node (lf 1207006484530044938) (lf 7822239228152575868956) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 44535388872717) (lf 1053947873035026484) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 1117021358502264904) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473785) (lf 999900282413105174) (lf 3473785) (lf 3473785))) (node (node (lf 10625756967207516225564) (lf 4832264232) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9076770979996205891734) (lf 1117021358502264884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 138001460477964) (lf 7986667575) (lf 7986667575)) (node (lf 116553870163979) (lf 1044943972181000228) (lf 116553870163979) (lf 116553870163979))) (node (node (lf 7449600047) (lf 1026940568519524392) (lf 7449600047) (lf 7449600047)) (node (lf 69825364451415) (lf 126450682888250) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 84664140333068) (lf 3227927) (lf 3227927)) (node (lf 918828887084204056) (lf 1044957166320730180) (lf 918828887084204056) (lf 918828887084204056))) (node (node (lf 140200686117047) (lf 981879282807144492) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076843046387410583718) (lf 9371864829330008408128) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293521) (lf 2416181268) (lf 3293521) (lf 3293521)) (lf 1008922871206674456))) (node (node (node (lf 84023517546408279848181766) (lf 864776895194464284) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6375989323) (lf 963882476215304244) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913489) (lf 8634040113371674230868) (lf 62129856913489) (lf 62129856913489)) (node (lf 119852807421963) (lf 972862187813208090) (lf 119852807421963) (lf 119852807421963))) (node (node (lf 88858040197222780681601030) (lf 1035927976698888232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526426865737) (lf 7527136373262611120182) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 138001058578458) (lf 136905775456473) (lf 136905775456473)) (node (lf 131948912115723) (lf 999900283486847014) (lf 131948912115723) (lf 131948912115723))) (node (node (lf 1387137825643986964) (lf 819749693805723692) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 1117009263874179130) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 82465788182540) (lf 3326247) (lf 3326247)) (node (lf 125351036878872) (lf 8781695136252470034526) (lf 125351036878872) (lf 125351036878872))) (node (node (lf 5033730115) (lf 8043744281021662281772) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227497) (lf 8855464081656258527296) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473755) (lf 91264028819476) (lf 3473755) (lf 3473755)) (lf 1053962166686400536))) (node (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5839167571) (lf 1117009263874179124) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 9371954913417183887446) (lf 811091) (lf 811091)) (node (lf 139646432772107) (lf 130849266073632) (lf 139646432772107) (lf 139646432772107))) (node (node (lf 58827831877675) (lf 981890277923356712) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794139) (lf 8043699250522946633782) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640414) (lf 138004279394340) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 1144042956669141003) (lf 8560289140584953397286) (lf 1144042956669141003) (lf 1144042956669141003))) (node (node (lf 9076653869361651826838) (lf 819749695013699628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772459235) (lf 1035951066443415610) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 118753161641996) (lf 3391797) (lf 3391797)) (lf 119852807700504)) (node (node (lf 1884359) (lf 864791188308672564) (lf 1884359) (lf 1884359)) (node (lf 136355549880548) (lf 1080980466318344264) (lf 136355549880548) (lf 136355549880548)) (node (lf 3539301) (lf 127550328700948) (lf 3539301) (lf 3539301)) (lf 1026906483658653724)))) (node (node (node (node (lf 548899) (lf 963856087936040988) (lf 548899) (lf 548899)) (node (lf 58829979623499) (lf 128649974464564) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 1080987063388209224) (lf 15906726117) (lf 15906726117)) (node (lf 3506545) (lf 747680006884605974) (lf 3506545) (lf 3506545))) (node (node (lf 6375612447) (lf 954857684640038952) (lf 6375612447) (lf 6375612447)) (node (lf 48934106488855) (lf 1080987063388209204) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 9150666050922397696102) (lf 2007269) (lf 2007269)) (node (lf 125351036878859) (lf 118753161773092) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 15839109290) (lf 1117004865827602472) (lf 15839109290) (lf 15839109290)) (node (lf 15101305037) (lf 1026926274868150330) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149)) (node (lf 3892641816) (lf 1044943977549987910) (lf 3892641816) (lf 3892641816))) (node (node (lf 532533) (lf 7822284272944942678060) (lf 532533) (lf 532533)) (node (lf 108203214782563847118798886) (lf 981890277923422272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424585) (lf 82465788182548) (lf 3424585) (lf 3424585)) (lf 125351037042712))) (node (node (node (lf 9961593105864873558022) (lf 864776894657544220) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1495239061920055308) (lf 112155286896692) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110620845065368920025317422) (lf 9150539935839179931724) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3219847) (lf 972859988790247446) (lf 3219847) (lf 3219847))) (node (node (lf 3422904355) (lf 119852807651368) (lf 3422904355) (lf 3422904355)) (node (lf 48934106603593) (lf 1144050653250650164) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 16844587028) (lf 16712130743) (lf 16712130743)) (node (lf 125351036928011) (lf 1071975465952673828) (lf 125351036928011) (lf 125351036928011))) (node (node (lf 62126769446953) (lf 1035951066443415592) (lf 62126769446953) (lf 62126769446953)) (node (lf 105784551419033653416149022) (lf 139646433034298) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 93461307097100) (lf 3195163) (lf 3195163)) (node (lf 1026915279751708696) (lf 972886377069412422) (lf 1026915279751708696) (lf 1026915279751708696))) (node (node (lf 17047216310) (lf 1053936877918814252) (lf 17047216310) (lf 17047216310)) (node (lf 62129454243941) (lf 8486457142587358347328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424597) (lf 118753161642004) (lf 3424597) (lf 3424597)) (lf 1080980466318344216))) (node (node (node (lf 14362787991) (lf 8633941003393546321948) (lf 14362787991) (lf 14362787991)) (node (lf 53331750412361) (lf 1035940071326974004) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662138960) (lf 8486484175180238897236) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 981870486713761803) (lf 1044919782925271066) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 1491111) (lf 116553870164008) (lf 1491111) (lf 1491111)) (node (lf 53332287234073) (lf 8855301946572114755638) (lf 53332287234073) (lf 53332287234073)) (node (lf 1121531563521802424) (lf 1130522264061280282) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1080976068271767563) (lf 91264834371622) (lf 1080976068271767563) (lf 1080976068271767563))) (node (node (lf 11437512784544503578646) (lf 918828887084269612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457250336) (lf 1035945568885194810) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 972859988789870604) (lf 3195179) (lf 3195179)) (lf 136347495333912)) (node (node (lf 55530505183301) (lf 8412697176895033917484) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 9372026958916594040896) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342687) (lf 1044926379994693652) (lf 3342687) (lf 3342687)) (lf 1117015860944044056))) (node (node (node (lf 14631010459) (lf 8855392004271011168284) (lf 14631010459) (lf 14631010459)) (node (lf 14430150867) (lf 1026938369496236084) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 9372062999808240975958) (lf 2023669) (lf 2023669)) (node (lf 94562832187403) (lf 122052099473440) (lf 94562832187403) (lf 94562832187403))) (node (node (lf 1409195) (lf 116553870278696) (lf 1409195) (lf 1409195)) (node (lf 1558297154224275530) (lf 8855392018564662329398) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203773386943) (lf 134702523793446) (lf 140203773386943) (lf 140203773386943)) (node (lf 819740897712504856) (lf 1044928579018031146) (lf 819740897712504856) (lf 819740897712504856))) (node (node (lf 136352328261814) (lf 8412535047308448284716) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603338648727339076) (lf 1144037459110920250) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359031) (lf 101166210138124) (lf 3359031) (lf 3359031)) (lf 128649974464536)) (node (node (lf 44535120453701) (lf 963870381587218484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 1008923970718318664) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457383) (lf 111056043720724) (lf 3457383) (lf 3457383)) (lf 774704901304713244)))) (node (node (node (node (lf 581639) (lf 1035913683047710748) (lf 581639) (lf 581639)) (node (lf 14631403723) (lf 105557948629044) (lf 14631403723) (lf 14631403723)) (node (lf 16175177933) (lf 1053967664244621384) (lf 16175177933) (lf 16175177933)) (node (lf 3424627) (lf 82467935879190) (lf 3424627) (lf 3424627))) (node (node (lf 6375596055) (lf 1035922479140667432) (lf 6375596055) (lf 6375596055)) (node (lf 122610110882003) (lf 1053967664244621364) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 9372063014101892137072) (lf 8121147495) (lf 8121147495)) (node (lf 131948911951883) (lf 127555697704996) (lf 131948911951883) (lf 131948911951883))) (node (node (lf 3288719403) (lf 1053958868151468072) (lf 3288719403) (lf 3288719403)) (node (lf 14832738461) (lf 1116998268757737530) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 134705744511044) (lf 3326221) (lf 3326221)) (node (lf 119852807553048) (lf 108857020432452) (lf 119852807553048) (lf 119852807553048))) (node (node (lf 434205) (lf 8412580083304722071596) (lf 434205) (lf 434205)) (node (lf 131407277777063) (lf 1053947873035092032) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 972859988789870612) (lf 3244363) (lf 3244363)) (lf 954875276826345496))) (node (node (node (lf 29139004497941) (lf 963856087936090140) (lf 29139004497941) (lf 29139004497941)) (node (lf 129757137707210) (lf 123151745351732) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203907735783) (lf 8412697194487219961932) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408255) (lf 8560199059796312801302) (lf 3408255) (lf 3408255))) (node (node (lf 55528894308389) (lf 128649974415400) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526963769431) (lf 954863182198292534) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 137998775877654) (lf 16577781975) (lf 16577781975)) (node (lf 136347495383051) (lf 101166210220070) (lf 136347495383051) (lf 136347495383051))) (node (node (lf 11216124835161333678120) (lf 1080989262411497512) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 140202699612375) (lf 1053954470104891450) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277089) (lf 4563566604) (lf 3277089) (lf 3277089)) (node (lf 3892740120) (lf 8560289158177139441734) (lf 3892740120) (lf 3892740120))) (node (node (lf 35738356162593) (lf 8412634126500250615852) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642343) (lf 8412679173491640680512) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359063) (lf 12348325908) (lf 3359063) (lf 3359063)) (lf 1008923970718318616))) (node (node (node (lf 48929945346069) (lf 963856087936204828) (lf 48929945346069) (lf 48929945346069)) (node (lf 62128917192781) (lf 1144026463994478644) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 9371954912317672259668) (lf 132507124990184) (lf 132507124990184)) (node (lf 3489988619) (lf 91262686642208) (lf 3489988619) (lf 3489988619))) (node (node (lf 26940786663461) (lf 125351036928040) (lf 26940786663461) (lf 26940786663461)) (node (lf 136903762043093) (lf 981884780365283382) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 1130534358689366042) (lf 2056429) (lf 2056429)) (node (lf 1026940568519524363) (lf 7969885243834116915238) (lf 1026940568519524363) (lf 1026940568519524363))) (node (node (lf 101717107957911) (lf 1008900880973856812) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101313244) (lf 1144031961552699450) (lf 15101313244) (lf 15101313244)) (node (lf 3391789) (lf 891797393312530444) (lf 3391789) (lf 3391789)) (lf 954863182198259736)) (node (node (lf 11953940561512800755778) (lf 9150566939844758159404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 132506789404901) (lf 1080976068271767624) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473761) (lf 118753161773076) (lf 3473761) (lf 3473761)) (lf 774704900767809564))) (node (node (node (lf 18143888236557) (lf 8412679153700431380508) (lf 18143888236557) (lf 18143888236557)) (node (lf 1744981) (lf 1117010363385823284) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 8855473103149164445786) (lf 2056439) (lf 2056439)) (node (lf 1080958476085461003) (lf 127550328799264) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 1917099) (lf 126450682888232) (lf 1917099) (lf 1917099)) (node (lf 12765570287405265141786) (lf 9150548930943806783542) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1148555359906676926) (lf 1130507971483648042) (lf 1148555359906676926) (lf 1148555359906676926)) (node (lf 954848888546885656) (lf 108856349327408) (lf 954848888546885656) (lf 954848888546885656))) (node (node (lf 4228341803) (lf 954857684640153644) (lf 4228341803) (lf 4228341803)) (node (lf 1099008067021611234) (lf 1117018059967332410) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3277119) (lf 1044928579017981964) (lf 3277119) (lf 3277119)) (lf 963875879145439256)) (node (node (lf 57729796874311) (lf 1035927976698888244) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407546245323) (lf 1080981565829988424) (lf 131407546245323) (lf 131407546245323)) (node (lf 3457387) (lf 127550328799252) (lf 3457387) (lf 3457387)) (lf 7527046286976412385308)))) (node (node (node (node (lf 614411) (lf 1144000075715215388) (lf 614411) (lf 614411)) (node (lf 1679437) (lf 981890277923356724) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1053968763756265544) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 855785094336987158) (lf 3375481) (lf 3375481))) (node (node (lf 53330676293661) (lf 1144008871808172072) (lf 53330676293661) (lf 53330676293661)) (node (lf 118211661586583) (lf 1053968763756265524) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 137999044263948) (lf 8523800663) (lf 8523800663)) (node (lf 1026920777309929483) (lf 118753161936932) (lf 1026920777309929483) (lf 1026920777309929483))) (node (node (lf 4228243499) (lf 1026938369496236072) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701911) (lf 117653516124218) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 138004682096720) (lf 3260687) (lf 3260687)) (node (lf 94561490010136) (lf 118753162035268) (lf 94561490010136) (lf 94561490010136))) (node (node (lf 69823350956091) (lf 9371810775139363586092) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143297191) (lf 7822338327135587500096) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 891797393312530452) (lf 3490125) (lf 3490125)) (lf 1026932871938015256))) (node (node (node (lf 47830433718291) (lf 1053928081825677340) (lf 47830433718291) (lf 47830433718291)) (node (lf 5436465223) (lf 131948912115764) (lf 5436465223) (lf 5436465223)) (node (lf 139654084813034) (lf 9150611993433217990732) (lf 139654084813034) (lf 139654084813034)) (node (lf 85763786211339) (lf 84664811520026) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 1368103) (lf 100059450884136) (lf 1368103) (lf 1368103)) (node (lf 66526426882073) (lf 1053942375476838454) (lf 66526426882073) (lf 66526426882073)) (node (lf 1693419988264484952) (lf 137999044345882) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 117653516124167) (lf 891813892429758502) (lf 117653516124167) (lf 117653516124167))) (node (node (lf 1491123) (lf 1080990361923141672) (lf 1491123) (lf 1491123)) (node (lf 139653010940118) (lf 981901273039798330) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211559) (lf 118753161543692) (lf 3211559) (lf 3211559)) (node (lf 116553870114840) (lf 8781695125257353756746) (lf 116553870114840) (lf 116553870114840))) (node (node (lf 12953567416) (lf 8043735273822407524396) (lf 12953567416) (lf 12953567416)) (node (lf 66527500754985) (lf 8855419045659984740416) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490135) (lf 118753161674772) (lf 3490135) (lf 3490135)) (lf 1144031961552699416))) (node (node (node (lf 1261056276323049492) (lf 1053928081825792028) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12396716473473078771788) (lf 1026937269984591924) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175169768) (lf 8412697199984778100822) (lf 16175169768) (lf 16175169768)) (node (lf 119852807553035) (lf 108856349163552) (lf 119852807553035) (lf 119852807553035))) (node (node (lf 10920940892388331929636) (lf 136347495383080) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123159866687700) (lf 1053942375476953142) (lf 123159866687700) (lf 123159866687700)) (node (lf 1941725) (lf 138001460477984) (lf 1941725) (lf 1941725)) (node (lf 1144037459110920203) (lf 972868784883367974) (lf 1144037459110920203) (lf 1144037459110920203))) (node (node (lf 105015642841239) (lf 1080958476085526572) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 1080983764853276730) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 3221487628) (lf 3211569) (lf 3211569)) (lf 4832313368)) (node (node (lf 98531217785703672605851654) (lf 8855464070661142249516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 1008922871206674504) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391845) (lf 108856349327380) (lf 3391845) (lf 3391845)) (lf 864776894657396764))) (node (node (node (lf 2214830093) (lf 9371999917527620468764) (lf 2214830093) (lf 2214830093)) (node (lf 1531272257522515988) (lf 1035947767908483124) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056419) (lf 9150639026026098540640) (lf 2056419) (lf 2056419)) (node (lf 105557411659787) (lf 101166210138148) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 26941055131661) (lf 139646433034280) (lf 26941055131661) (lf 26941055131661)) (node (lf 9224371956933029675210) (lf 8855491097756464660534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 1130534359763107882) (lf 3326211) (lf 3326211)) (node (lf 1026906483658555416) (lf 972886377069330480) (lf 1026906483658555416) (lf 1026906483658555416))) (node (node (lf 34638576115755) (lf 1026915279751823404) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 1117021358502264890) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 108856349327372) (lf 3227973) (lf 3227973)) (lf 1053947873035026456)) (node (node (lf 57730333745221) (lf 4832313396) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 1026940568519524424) (lf 131407411962027) (lf 131407411962027)) (node (lf 3285391) (lf 747680004065984534) (lf 3285391) (lf 3285391)) (lf 8855211860285916020764))))) (node (node (node (node (node (lf 548875) (lf 85766739230748) (lf 548875) (lf 548875)) (node (lf 12101532535098593321028) (lf 123151745237044) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9224435015574619766954) (lf 1026943867054456904) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441009) (lf 828753600967917590) (lf 3441009) (lf 3441009))) (node (node (lf 2214846491) (lf 864785690750451752) (lf 2214846491) (lf 2214846491)) (node (lf 134155184283858) (lf 1026943867054456884) (lf 134155184283858) (lf 134155184283858)) (node (lf 1728691) (lf 9150639028225121796196) (lf 1728691) (lf 1728691)) (node (lf 117653515960331) (lf 12348424228) (lf 117653515960331) (lf 117653515960331))) (node (node (lf 3020201997) (lf 1035940071326973992) (lf 3020201997) (lf 3020201997)) (node (lf 14832853197) (lf 963875879145439290) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 138004682702958) (lf 3547567) (lf 3547567)) (node (lf 1144000075715018776) (lf 104465953226814) (lf 1144000075715018776) (lf 1144000075715018776))) (node (node (lf 483381) (lf 1144008871808286764) (lf 483381) (lf 483381)) (node (lf 65428391780423) (lf 918839882200711232) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 118753162035212) (lf 3293511) (lf 3293511)) (lf 117653516124184))) (node (node (node (lf 647179) (lf 7896026204447548293148) (lf 647179) (lf 647179)) (node (lf 1495239061920104516) (lf 1080969471201902644) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574799) (lf 1117024657037197384) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506553) (lf 1044936278686892054) (lf 3506553) (lf 3506553))) (node (node (lf 2617548835) (lf 112155286732840) (lf 2617548835) (lf 2617548835)) (node (lf 9076798001593970114710) (lf 1144042956669141044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 138002265882636) (lf 17114800375) (lf 17114800375)) (node (lf 117653516009483) (lf 118753162035236) (lf 117653516009483) (lf 117653516009483))) (node (node (lf 35737416605737) (lf 1035947767908483112) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825364451359) (lf 128649974579258) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277079) (lf 2147647500) (lf 3277079) (lf 3277079)) (node (lf 954857684640038936) (lf 1071984262045827140) (lf 954857684640038936) (lf 954857684640038936))) (node (node (lf 12886466742) (lf 1008900880974020652) (lf 12886466742) (lf 12886466742)) (node (lf 9076870068535266164902) (lf 7896161332227578953792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342673) (lf 4563664916) (lf 3342673) (lf 3342673)) (lf 1026937269984591896))) (node (node (node (lf 84023517546408279781031942) (lf 7822284264148849655836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6375989319) (lf 981896874993221684) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 9150548947436481200212) (lf 62129856913457) (lf 62129856913457)) (node (lf 85765396856843) (lf 828753601236353050) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 88859811084653856798556166) (lf 105557411708968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933972287513) (lf 7822284278442500816950) (lf 48933972287513) (lf 48933972287513)) (node (lf 136904835801273) (lf 1130507970409906202) (lf 136904835801273) (lf 136904835801273)) (node (lf 139646433034251) (lf 1044936279760633894) (lf 139646433034251) (lf 139646433034251))) (node (node (lf 1499191) (lf 94561892728876) (lf 1499191) (lf 1499191)) (node (lf 53332287299617) (lf 1144030862041055290) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408169) (lf 747680004065902604) (lf 3408169) (lf 3408169)) (lf 126450682724376)) (node (node (lf 5033746499) (lf 9150548925446248644652) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 8855473088855513284672) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 891803990382395412) (lf 3490139) (lf 3490139)) (lf 1080983764853276696))) (node (node (node (lf 1278107) (lf 8412670146501176623132) (lf 1278107) (lf 1278107)) (node (lf 6107603027) (lf 1144030862041055284) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 9150611998930776129622) (lf 811059) (lf 811059)) (node (lf 94561490010119) (lf 12348686368) (lf 94561490010119) (lf 94561490010119))) (node (node (lf 58827831894059) (lf 1008911876090232872) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232909905995) (lf 8486421108292781178934) (lf 52232909905995) (lf 52232909905995)) (node (lf 1720444884563640382) (lf 138004682096676) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 85764591550488) (lf 8781650069469870669862) (lf 85764591550488) (lf 85764591550488))) (node (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 1053965465221333050) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 12348325900) (lf 3473717) (lf 3473717)) (lf 123151745237016)) (node (node (lf 15436792007) (lf 100060390408244) (lf 15436792007) (lf 15436792007)) (node (lf 1925227) (lf 1117009263874179144) (lf 1925227) (lf 1925227)) (node (lf 3359079) (lf 108857020432404) (lf 3359079) (lf 3359079)) (lf 1035913683047612444)))) (node (node (node (node (lf 9518817198302440800262) (lf 981870486713958428) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 99739700883462732043010058) (lf 131948912001076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 1117015860944044104) (lf 15906726093) (lf 15906726093)) (node (lf 3539313) (lf 7969741119849947774998) (lf 3539313) (lf 3539313))) (node (node (lf 2080595991) (lf 981879282806915112) (lf 2080595991) (lf 2080595991)) (node (lf 52232641372183) (lf 1117015860944044084) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 9372063008604333998182) (lf 2007253) (lf 2007253)) (node (lf 126450682724363) (lf 127550328537124) (lf 126450682724363) (lf 126450682724363))) (node (node (lf 15839109290) (lf 981901273039798312) (lf 15839109290) (lf 15839109290)) (node (lf 15101304989) (lf 1035933474257109050) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 1103509464806129726) (lf 3244301) (lf 3244301)) (node (lf 105557411561496) (lf 122058139484240) (lf 105557411561496) (lf 105557411561496))) (node (node (lf 532525) (lf 7896071249239915102252) (lf 532525) (lf 532525)) (node (lf 108203214755541699262988326) (lf 1008911876090298432) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457353) (lf 747680004065902612) (lf 3457353) (lf 3457353)) (lf 131948912115736))) (node (node (node (lf 1543675923) (lf 85766739279900) (lf 1543675923) (lf 1543675923)) (node (lf 129757137707210) (lf 116553870278708) (lf 129757137707210) (lf 129757137707210)) (node (lf 110621361574202983892762670) (lf 8043744298613848326220) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3416479) (lf 1044917583901917206) (lf 3416479) (lf 3416479))) (node (node (lf 55528088969251) (lf 123151745187880) (lf 55528088969251) (lf 55528088969251)) (node (lf 66526426882133) (lf 864791188308705334) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 16441966612) (lf 17114783975) (lf 17114783975)) (node (lf 126450682773515) (lf 1071984262045827108) (lf 126450682773515) (lf 126450682773515))) (node (node (lf 11215908654132681343016) (lf 1053965465221333032) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123710025195735) (lf 981896874993221690) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 3221389324) (lf 3277083) (lf 3277083)) (node (lf 1053936877918584856) (lf 1044943972181082182) (lf 1053936877918584856) (lf 1053936877918584856))) (node (node (lf 1581121) (lf 1080958476085690412) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 8855392024062220468288) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 91262015537172) (lf 3473749) (lf 3473749)) (lf 1117009263874179096))) (node (node (node (lf 14362787991) (lf 8855301932278463594524) (lf 14362787991) (lf 14362787991)) (node (lf 62128917192783) (lf 1053954470104891444) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138928) (lf 8855419056655101018196) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 1026906483658555403) (lf 91262015537184) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 1884327) (lf 117653516009512) (lf 1884327) (lf 1884327)) (node (lf 66526963769369) (lf 9371810780636921724982) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 1130525562596212762) (lf 2089211) (lf 2089211)) (node (lf 1008922871206674443) (lf 972868784883269670) (lf 1008922871206674443) (lf 1008922871206674443))) (node (node (lf 11437512780695877238806) (lf 954857684640104492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401054597152) (lf 1053959967663112250) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260715) (lf 1044917583901540364) (lf 3260715) (lf 3260715)) (lf 139646432870424)) (node (node (lf 55531042054213) (lf 8486484153190006341676) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642281) (lf 963882476215304264) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375457) (lf 93461709930516) (lf 3375457) (lf 3375457)) (lf 1144037459110920216))) (node (node (node (lf 1786011) (lf 9150539909450900865052) (lf 1786011) (lf 1786011)) (node (lf 14698586323) (lf 1035945568885194804) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 9150593986731289870426) (lf 2056437) (lf 2056437)) (node (lf 918828887084204043) (lf 127550328700960) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 15704883371) (lf 119852807815208) (lf 15704883371) (lf 15704883371)) (node (lf 1558297154224275482) (lf 9150539923744552026166) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1148555360443678942) (lf 137999850012710) (lf 1148555360443678942) (lf 1148555360443678942)) (node (lf 85765799510040) (lf 1044936280029069354) (lf 85765799510040) (lf 85765799510040))) (node (node (lf 16644513974) (lf 864785690750566444) (lf 16644513974) (lf 16644513974)) (node (lf 1603338648727339044) (lf 1035953265466703930) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424567) (lf 1044926379994693644) (lf 3424567) (lf 3424567)) (lf 131948912001048)) (node (node (lf 48933166964805) (lf 981884780365135924) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 1026938369496236104) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 1044946171204288532) (lf 3359083) (lf 3359083)) (lf 6715389547731715719196)))) (node (node (node (node (lf 106507) (lf 1053928081825628188) (lf 106507) (lf 106507)) (node (lf 15705145547) (lf 918839882200645684) (lf 15705145547) (lf 15705145547)) (node (lf 16175177901) (lf 1080989262411497544) (lf 16175177901) (lf 16175177901)) (node (lf 3473779) (lf 891795194289455126) (lf 3473779) (lf 3473779))) (node (node (lf 6375858207) (lf 1053936877918584872) (lf 6375858207) (lf 6375858207)) (node (lf 122610110881991) (lf 1080989262411497524) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 16441835532) (lf 8121147479) (lf 8121147479)) (node (lf 136347495333899) (lf 108856349327396) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 3288719399) (lf 1080980466318344232) (lf 3288719399) (lf 3288719399)) (node (lf 1826911) (lf 1144019866924613690) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1103509465611436106) (lf 3162383) (lf 3162383)) (node (lf 123151745089560) (lf 972886377069330500) (lf 123151745089560) (lf 123151745089560))) (node (node (lf 368669) (lf 8486367059599694495788) (lf 368669) (lf 368669)) (node (lf 135805324288199) (lf 1080969471201968192) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375437) (lf 1044917583901540372) (lf 3375437) (lf 3375437)) (lf 963882476215304216))) (node (node (node (lf 46731190542357) (lf 981870486714007580) (lf 46731190542357) (lf 46731190542357)) (node (lf 129757137707210) (lf 125351037042740) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203773485287) (lf 8486484170782192386124) (lf 140203773485287) (lf 140203773485287)) (node (lf 3441023) (lf 1044917583902015510) (lf 3441023) (lf 3441023))) (node (node (lf 55528894341157) (lf 131948911951912) (lf 55528894341157) (lf 55528894341157)) (node (lf 53332287348761) (lf 981884780365168694) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 1130496975025029142) (lf 16577781943) (lf 16577781943)) (node (lf 139646432919563) (lf 91264834207782) (lf 139646432919563) (lf 139646432919563))) (node (node (lf 3691421747) (lf 1117018059967332392) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373654) (lf 1080976068271767610) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195173) (lf 108856348934156) (lf 3195173) (lf 3195173)) (node (lf 105557411659800) (lf 8781650087062056714310) (lf 105557411659800) (lf 105557411659800))) (node (node (lf 4362477601) (lf 8486421102795223040044) (lf 4362477601) (lf 4362477601)) (node (lf 62129454243913) (lf 8855401031261475225664) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408215) (lf 4563697684) (lf 3408215) (lf 3408215)) (lf 1026938369496236056))) (node (node (node (lf 48930482233367) (lf 981870486714122268) (lf 48930482233367) (lf 48930482233367)) (node (lf 62128917192777) (lf 963886874261880884) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990184) (lf 8855464092651374805076) (lf 132507124990184) (lf 132507124990184)) (node (lf 4832165899) (lf 101166210138144) (lf 4832165899) (lf 4832165899))) (node (node (lf 57727112241189) (lf 126450682773544) (lf 57727112241189) (lf 57727112241189)) (node (lf 136904298930391) (lf 1008906378532159542) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056413) (lf 137999849668640) (lf 2056413) (lf 2056413)) (node (lf 1117012562409111563) (lf 8191246172719034187814) (lf 1117012562409111563) (lf 1117012562409111563))) (node (node (lf 105015777091751) (lf 1026915279751774252) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101313240) (lf 1008926169741606970) (lf 15101313240) (lf 15101313240)) (node (lf 3440941) (lf 84667764260876) (lf 3440941) (lf 3440941)) (lf 981884780365135896)) (node (node (lf 1630279) (lf 8412724198492798189612) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 1117004865827602504) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 12348588052) (lf 3490145) (lf 3490145)) (lf 85765396955164))) (node (node (node (lf 15944730714125) (lf 8486466129995403804700) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933972369429) (lf 1144031961552699444) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 9372063002007264231514) (lf 2023651) (lf 2023651)) (node (lf 1144008871808172043) (lf 130849266335776) (lf 1144008871808172043) (lf 1144008871808172043))) (node (node (lf 1417261) (lf 128649974579240) (lf 1417261) (lf 1417261)) (node (lf 122610379350171) (lf 8855419040162426601526) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 1130514568553513002) (lf 3187075) (lf 3187075)) (node (lf 963856087935844376) (lf 5369266224) (lf 963856087935844376) (lf 963856087935844376))) (node (node (lf 4228341787) (lf 963864884029112364) (lf 4228341787) (lf 4228341787)) (node (lf 134155989721314) (lf 1144039658134208570) (lf 134155989721314) (lf 134155989721314)) (node (lf 3350935) (lf 12348424204) (lf 3350935) (lf 3350935)) (lf 981890277923356696)) (node (node (lf 57730333745223) (lf 1053942375476805684) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407546245291) (lf 1117010363385823304) (lf 131407546245291) (lf 131407546245291)) (node (lf 3506539) (lf 999917870841004052) (lf 3506539) (lf 3506539)) (lf 7822194192156302082076)))) (node (node (node (node (lf 42334217805837) (lf 819740897981153308) (lf 42334217805837) (lf 42334217805837)) (node (lf 44535388921925) (lf 1008911876090232884) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1080990361923141704) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 101165136642070) (lf 3408249) (lf 3408249))) (node (node (lf 53330676293657) (lf 100059182432296) (lf 53330676293657) (lf 53330676293657)) (node (lf 122609976533143) (lf 1080990361923141684) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 16844587020) (lf 8523800631) (lf 8523800631)) (node (lf 1080963973643681803) (lf 127550328700964) (lf 1080963973643681803) (lf 1080963973643681803))) (node (node (lf 7449468971) (lf 1035945568885194792) (lf 7449468971) (lf 7449468971)) (node (lf 53332690001951) (lf 119852807815226) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 1103509466953613406) (lf 3293455) (lf 3293455)) (node (lf 819749693805658136) (lf 127550328799300) (lf 819749693805658136) (lf 819749693805658136))) (node (node (lf 69823350956087) (lf 918828887084433452) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870068535266394310) (lf 8265060184905422045248) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 84667764260884) (lf 3178833) (lf 3178833)) (lf 1080976068271767576))) (node (node (node (lf 47830836387863) (lf 1080949679992553500) (lf 47830836387863) (lf 47830836387863)) (node (lf 6376005711) (lf 136347495497780) (lf 6376005711) (lf 6376005711)) (node (lf 139654084813030) (lf 9150666036628746534988) (lf 139654084813030) (lf 139654084813030)) (node (lf 3489857543) (lf 84666959003674) (lf 3489857543) (lf 3489857543))) (node (node (lf 56627600613411) (lf 100060390408232) (lf 56627600613411) (lf 56627600613411)) (node (lf 53332287332425) (lf 1080963973643714614) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716307161192) (lf 1130494776270176282) (lf 206716307161192) (lf 206716307161192)) (node (lf 123151745351687) (lf 909828290939273254) (lf 123151745351687) (lf 123151745351687))) (node (node (lf 3557187621) (lf 1117019159478976552) (lf 3557187621) (lf 3557187621)) (node (lf 139652943790294) (lf 1008922871206674490) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227943) (lf 122052099080204) (lf 3227943) (lf 3227943)) (node (lf 117653515960344) (lf 999917870841004112) (lf 117653515960344) (lf 117653515960344))) (node (node (lf 1581246) (lf 8265096202707324796972) (lf 1581246) (lf 1581246)) (node (lf 57731273269289) (lf 8412724209487914467392) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 127550328438804) (lf 3359067) (lf 3359067)) (lf 1008926169741606936))) (node (node (node (lf 1269787) (lf 1080949679992668188) (lf 1269787) (lf 1269787)) (node (lf 12396716473473078771784) (lf 1035944469373550644) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 974947) (lf 9150566962934502342742) (lf 974947) (lf 974947)) (node (lf 123151745089547) (lf 5369102368) (lf 123151745089547) (lf 123151745089547))) (node (node (lf 1333122667058085924) (lf 139646432919592) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 136354006221012) (lf 1080963973643829302) (lf 136354006221012) (lf 136354006221012)) (node (lf 137455329968348) (lf 138002265882656) (lf 137455329968348) (lf 137455329968348)) (node (lf 1080989262411497483) (lf 1044926379995037734) (lf 1080989262411497483) (lf 1080989262411497483))) (node (node (lf 105015642742935) (lf 1116987273641361452) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 1117012562409111610) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 4563664908) (lf 3244337) (lf 3244337)) (lf 112155286781976)) (node (node (lf 98531217821735768226848774) (lf 9150611975841031946284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957033582820) (lf 1026937269984591944) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424613) (lf 111055641018388) (lf 3424613) (lf 3424613)) (lf 85766739132444))) (node (node (node (lf 1286298) (lf 9150666010240467468316) (lf 1286298) (lf 1286298)) (node (lf 1531270608053633044) (lf 1053962166686400564) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056403) (lf 9150666047623862812768) (lf 2056403) (lf 2056403)) (node (lf 4832264203) (lf 93461709930532) (lf 4832264203) (lf 4832264203))) (node (node (lf 3020251173) (lf 954875276826345512) (lf 3020251173) (lf 3020251173)) (node (lf 9224371956933029609626) (lf 9371999931821271629878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 138001460478000) (lf 3350935) (lf 3350935)) (node (lf 1035913683047514136) (lf 1044943972181000240) (lf 1035913683047514136) (lf 1035913683047514136))) (node (node (lf 34638576050203) (lf 1035922479140782124) (lf 34638576050203) (lf 34638576050203)) (node (lf 65428391796839) (lf 1144042956669141050) (lf 65428391796839) (lf 65428391796839)) (node (lf 3162439) (lf 5369266188) (lf 3162439) (lf 3162439)) (lf 1080969471201902616)) (node (node (lf 57730333810761) (lf 112155286782004) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411765419) (lf 1035947767908483144) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309935) (lf 972859988789952534) (lf 3309935) (lf 3309935)) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286739) (lf 918820090991247388) (lf 286739) (lf 286739)) (node (lf 1663051) (lf 125351036928052) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 1035951066443415624) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457393) (lf 747680006079299606) (lf 3457393) (lf 3457393))) (node (node (lf 2214846487) (lf 94562832187432) (lf 2214846487) (lf 2214846487)) (node (lf 134155184308437) (lf 1035951066443415604) (lf 134155184308437) (lf 134155184308437)) (node (lf 9224480056518695862450) (lf 9150666049822886068324) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119852807651339) (lf 111055640854564) (lf 119852807651339) (lf 119852807651339))) (node (node (lf 11068262641749675245580) (lf 1053954470104891432) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832853149) (lf 981890277923356730) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 1130514569895690302) (lf 3383707) (lf 3383707)) (node (lf 94560953106456) (lf 891817192172601406) (lf 94560953106456) (lf 94560953106456))) (node (node (lf 483373) (lf 864785691287486508) (lf 483373) (lf 483373)) (node (lf 61029808136231) (lf 954868679756546112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 127550328799244) (lf 3342663) (lf 3342663)) (lf 119852807815192))) (node (node (node (lf 647199) (lf 8412535038512355262492) (lf 647199) (lf 647199)) (node (lf 1495239061920104460) (lf 1116998268757737524) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574767) (lf 1144050653250650184) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539321) (lf 891795194289618966) (lf 3539321) (lf 3539321))) (node (node (lf 2885984291) (lf 116553870114856) (lf 2885984291) (lf 2885984291)) (node (lf 1777753) (lf 1117024657037197364) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 138003608223756) (lf 16712130791) (lf 16712130791)) (node (lf 119852807700491) (lf 122052099571748) (lf 119852807700491) (lf 119852807700491))) (node (node (lf 62125695672361) (lf 1080983764853276712) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825364418639) (lf 131948912115770) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522841) (lf 2416082956) (lf 3522841) (lf 3522841)) (node (lf 963864884028997656) (lf 8560199086184591867974) (lf 963864884028997656) (lf 963864884028997656))) (node (node (lf 139650863194294) (lf 1026915279751938092) (lf 139650863194294) (lf 139650863194294)) (node (lf 9076870067985174806694) (lf 8265096213702441074752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 108856349032468) (lf 3375445) (lf 3375445)) (lf 1035944469373550616))) (node (node (node (lf 1491095) (lf 7896071240443822080028) (lf 1491095) (lf 1491095)) (node (lf 7449731143) (lf 1008918473160097844) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 9371909876321398472788) (lf 62129856716849) (lf 62129856716849)) (node (lf 85765799510027) (lf 8560036932408750424090) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 88859811120685952419553286) (lf 4832313384) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 66526426865689) (lf 7896071254737473241142) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531563521933528) (lf 1130514567479771162) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 1026932871938015243) (lf 1071957877524906022) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 34638307581975) (lf 864785690750517292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315920) (lf 1008923970718318650) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457321) (lf 765694402843820044) (lf 3457321) (lf 3457321)) (lf 128649974415384)) (node (node (lf 55530505150531) (lf 9371909854331165917228) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738601) (lf 8855491103254022799424) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 91264834125844) (lf 3277151) (lf 3277151)) (lf 1144034160575987736))) (node (node (node (lf 14631010459) (lf 8486457122796149047324) (lf 14631010459) (lf 14631010459)) (node (lf 6107619411) (lf 981902372551442484) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 9150639020528540401750) (lf 679987) (lf 679987)) (node (lf 94561490010123) (lf 127555697704992) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 90067113590792198824411146) (lf 1026926274868150312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232909840411) (lf 8855355989767643299894) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563509310) (lf 1130496976098770982) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 774704900767711256) (lf 101166478655530) (lf 774704900767711256) (lf 774704900767711256))) (node (node (lf 136902151184567) (lf 8043600165833586163756) (lf 136902151184567) (lf 136902151184567)) (node (lf 128658297356515) (lf 1080987063388209210) (lf 128658297356515) (lf 128658297356515)) (node (lf 3506485) (lf 118753161674764) (lf 3506485) (lf 3506485)) (lf 125351036928024)) (node (node (lf 15436792007) (lf 918834384642424884) (lf 15436792007) (lf 15436792007)) (node (lf 61030076604459) (lf 1144030862041055304) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 972886377069330452) (lf 3408231) (lf 3408231)) (lf 1053928081825529884)))) (node (node (node (node (lf 188423) (lf 1008892084880834588) (lf 188423) (lf 188423)) (node (lf 99740291233317385788735498) (lf 136347495383092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 1144037459110920264) (lf 15906726061) (lf 15906726061)) (node (lf 3359091) (lf 765694403246637078) (lf 3359091) (lf 3359091))) (node (node (lf 6375596059) (lf 1008900880973791272) (lf 6375596059) (lf 6375596059)) (node (lf 103367511432038939215151174) (lf 1144037459110920244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 9150666053121420951658) (lf 2023543) (lf 2023543)) (node (lf 128649974415367) (lf 12348588068) (lf 128649974415367) (lf 128649974415367))) (node (node (lf 15839109290) (lf 1026937269984591912) (lf 15839109290) (lf 15839109290)) (node (lf 14832804045) (lf 1053947873035026490) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 1130534361105285182) (lf 3260685) (lf 3260685)) (node (lf 4832165912) (lf 1044953873154637912) (lf 4832165912) (lf 4832165912))) (node (node (lf 532509) (lf 8043645201829859950636) (lf 532509) (lf 532509)) (node (lf 128108608643271) (lf 1026926274868215872) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490121) (lf 82466593488916) (lf 3490121) (lf 3490121)) (lf 136347495497752))) (node (node (node (lf 1812111379) (lf 918820090991296540) (lf 1812111379) (lf 1812111379)) (node (lf 14765629642) (lf 117653516124212) (lf 14765629642) (lf 14765629642)) (node (lf 132507192090855) (lf 9150548943038434689100) (lf 132507192090855) (lf 132507192090855)) (node (lf 3359103) (lf 891795194960723990) (lf 3359103) (lf 3359103))) (node (node (lf 29140078370853) (lf 125351036878888) (lf 29140078370853) (lf 29140078370853)) (node (lf 48934106603545) (lf 100060390441014) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 1130488178931875862) (lf 17114783959) (lf 17114783959)) (node (lf 128649974464523) (lf 828755801064947750) (lf 128649974464523) (lf 128649974464523))) (node (node (lf 11216124826914795126824) (lf 1035953265466703912) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 140202833862875) (lf 1008918473160097850) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 12348194828) (lf 3178785) (lf 3178785)) (node (lf 1144008871808172056) (lf 1071965570347958342) (lf 1144008871808172056) (lf 1144008871808172056))) (node (node (lf 4362592305) (lf 1116987273641525292) (lf 4362592305) (lf 4362592305)) (node (lf 57731273498697) (lf 9150539929242110165056) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 93461307228180) (lf 3490133) (lf 3490133)) (lf 1144030862041055256))) (node (node (node (lf 14362787991) (lf 918820090991411228) (lf 14362787991) (lf 14362787991)) (node (lf 53331750395977) (lf 1080976068271767604) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792259289136) (lf 9150566961834990714964) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 94560953106439) (lf 3221520416) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 15436529831) (lf 119852807700520) (lf 15436529831) (lf 15436529831)) (node (lf 66526426767385) (lf 954863182198407222) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056427) (lf 1103509462390210586) (lf 2056427) (lf 2056427)) (node (lf 1117010363385823243) (lf 7453376409769309945894) (lf 1117010363385823243) (lf 1117010363385823243))) (node (node (lf 105015777091763) (lf 963864884029063212) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025212121) (lf 1080981565829988410) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309867) (lf 84664811470860) (lf 3309867) (lf 3309867)) (lf 100059450884120)) (node (node (lf 55531042086981) (lf 8634058105779951190060) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129453998121) (lf 981896874993221704) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 4563795988) (lf 3408225) (lf 3408225)) (lf 1117018059967332376))) (node (node (node (lf 1286173) (lf 9371900838335818137628) (lf 1286173) (lf 1286173)) (node (lf 14698602707) (lf 1053959967663112244) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 8855464095949909688410) (lf 2007267) (lf 2007267)) (node (lf 1026915279751708683) (lf 1044943972181000224) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 15704883371) (lf 123151745351720) (lf 15704883371) (lf 15704883371)) (node (lf 1558297154224209946) (lf 8265105215404137693238) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1148555360443678910) (lf 1130534359494672422) (lf 1148555360443678910) (lf 1148555360443678910)) (node (lf 864776894657298456) (lf 909820588183814186) (lf 864776894657298456) (lf 864776894657298456))) (node (node (lf 136352328261814) (lf 94562832302124) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 1053967664244621370) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 101166478606348) (lf 3522871) (lf 3522871)) (lf 136347495383064)) (node (node (lf 57729259987013) (lf 1008906378532012084) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630361895557480490) (lf 1035945568885194824) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 118753162035220) (lf 3391851) (lf 3391851)) (lf 774704901707366428)))) (node (node (node (node (lf 221195) (lf 1080949679992504348) (lf 221195) (lf 221195)) (node (lf 128657491853515) (lf 954868679756480564) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906676941) (lf 1117018059967332424) (lf 15906676941) (lf 15906676941)) (node (lf 3506547) (lf 82468741185558) (lf 3506547) (lf 3506547))) (node (node (lf 35736342732825) (lf 1080958476085461032) (lf 35736342732825) (lf 35736342732825)) (node (lf 122610110881943) (lf 1117018059967332404) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 16844488716) (lf 8121147447) (lf 8121147447)) (node (lf 139646432870411) (lf 111055641018404) (lf 139646432870411) (lf 139646432870411))) (node (node (lf 4228259887) (lf 1117009263874179112) (lf 4228259887) (lf 4228259887)) (node (lf 53332690034775) (lf 112155286896698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 1130534361910591562) (lf 3211535) (lf 3211535)) (node (lf 125351036780568) (lf 1044943972181000260) (lf 125351036780568) (lf 125351036780568))) (node (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 1116998268757803072) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391821) (lf 84664811470868) (lf 3391821) (lf 3391821)) (lf 981896874993221656))) (node (node (node (lf 46732801155093) (lf 1008892084880883740) (lf 46732801155093) (lf 46732801155093)) (node (lf 15839494349) (lf 126450682888244) (lf 15839494349) (lf 15839494349)) (node (lf 1144046262788374758) (lf 8412724216084984234060) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3473791) (lf 8191327228716233981974) (lf 3473791) (lf 3473791))) (node (node (lf 10773132750418941878306) (lf 136347495333928) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 66526426882121) (lf 1008906378532044854) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 137998776270870) (lf 16577650871) (lf 16577650871)) (node (lf 116553870278663) (lf 855785095410728998) (lf 116553870278663) (lf 116553870278663))) (node (node (lf 3959857203) (lf 1144039658134208552) (lf 3959857203) (lf 3959857203)) (node (lf 1144037465621479638) (lf 1117004865827602490) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227941) (lf 111055640625164) (lf 3227941) (lf 3227941)) (node (lf 4832264216) (lf 8781695123058330501190) (lf 4832264216) (lf 4832264216))) (node (node (lf 12953567416) (lf 8855355984270085161004) (lf 12953567416) (lf 12953567416)) (node (lf 62129454243881) (lf 8265123235300205346880) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424599) (lf 108856349065236) (lf 3424599) (lf 3424599)) (lf 1053959967663112216))) (node (node (node (lf 48930482233365) (lf 1026906483658915868) (lf 48930482233365) (lf 48930482233365)) (node (lf 12396644407632502292552) (lf 981901273039798324) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16175186156) (lf 9150611997831264501844) (lf 16175186156) (lf 16175186156)) (node (lf 112155286634503) (lf 1044926379994693664) (lf 112155286634503) (lf 112155286634503))) (node (node (lf 57727649128487) (lf 128649974464552) (lf 57727649128487) (lf 57727649128487)) (node (lf 136904298930389) (lf 1026920777310076982) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007277) (lf 138000118136864) (lf 2007277) (lf 2007277)) (node (lf 1026943867054456843) (lf 8560199068592405823526) (lf 1026943867054456843) (lf 1026943867054456843))) (node (node (lf 105015777091735) (lf 1035922479140732972) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101296856) (lf 1026940568519524410) (lf 15101296856) (lf 15101296856)) (node (lf 3522861) (lf 972862187813158924) (lf 3522861) (lf 3522861)) (lf 1144014369366392856)) (node (node (lf 56630687899719) (lf 8855446056262632734764) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 963886874261880904) (lf 136905372803303) (lf 136905372803303)) (node (lf 3514795) (lf 108863999754260) (lf 3514795) (lf 3514795)) (lf 819740897712603164))) (node (node (node (lf 1946378261) (lf 8855464061865049227292) (lf 1946378261) (lf 1946378261)) (node (lf 48933972254741) (lf 1008926169741606964) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 8855464099248444571744) (lf 2023635) (lf 2023635)) (node (lf 100059182432267) (lf 999917870841004064) (lf 100059182432267) (lf 100059182432267))) (node (node (lf 26941055131685) (lf 131948912115752) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610245066907) (lf 9150611981338590085174) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 138000118448170) (lf 3195139) (lf 3195139)) (node (lf 981870486713761816) (lf 127550328700976) (lf 981870486713761816) (lf 981870486713761816))) (node (node (lf 3959840795) (lf 981879282807029804) (lf 3959840795) (lf 3959840795)) (node (lf 134156258156770) (lf 1080990361923141690) (lf 134156258156770) (lf 134156258156770)) (node (lf 3547567) (lf 118753161773068) (lf 3547567) (lf 3547567)) (lf 1008911876090232856)) (node (node (lf 48933703852101) (lf 1116992771199516724) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900137643) (lf 1144031961552699464) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539307) (lf 1044957166320730132) (lf 3539307) (lf 3539307)) (lf 7895981168451274506268)))) (node (node (node (node (lf 1206988891270258698) (lf 7084369465202851627036) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 44535388921869) (lf 1026926274868150324) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 1117019159478976584) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424633) (lf 909828289865531414) (lf 3424633) (lf 3424633))) (node (node (lf 10625612834976808796184) (lf 3892740136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9076798002144061571270) (lf 1117019159478976564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 137999849668620) (lf 7986798679) (lf 7986798679)) (node (lf 105557411708939) (lf 108857020432420) (lf 105557411708939) (lf 105557411708939))) (node (node (lf 4228243495) (lf 1117010363385823272) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701903) (lf 123151745351738) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 1130531064717836382) (lf 3326223) (lf 3326223)) (node (lf 94561892663320) (lf 999917870841004100) (lf 94561892663320) (lf 94561892663320))) (node (node (lf 69823216705591) (lf 954857684640268332) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 8412634137495366893632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 972862187813158932) (lf 3211601) (lf 3211601)) (lf 963886874261880856))) (node (node (node (lf 47832447000599) (lf 1116978477548388380) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449747535) (lf 139646433034292) (lf 7449747535) (lf 7449747535)) (node (lf 139654017663206) (lf 9372062994310682837068) (lf 139654017663206) (lf 139654017663206)) (node (lf 3892510727) (lf 891797393312579610) (lf 3892510727) (lf 3892510727))) (node (node (lf 56628003282983) (lf 981884780365135912) (lf 56628003282983) (lf 56628003282983)) (node (lf 66526963769429) (lf 1116992771199549494) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161176) (lf 1130496975293464602) (lf 206716307161176) (lf 206716307161176)) (node (lf 123151745351691) (lf 101166210482214) (lf 123151745351691) (lf 123151745351691))) (node (node (lf 29140480991253) (lf 1144040757645852712) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 1053958868151468090) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 127550328307724) (lf 3260711) (lf 3260711)) (node (lf 119852807651352) (lf 1044953867785797712) (lf 119852807651352) (lf 119852807651352))) (node (node (lf 1581240) (lf 8855392013067104190508) (lf 1581240) (lf 1581240)) (node (lf 66528037642341) (lf 8855446067257749012544) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 91262686642196) (lf 3391835) (lf 3391835)) (lf 1026940568519524376))) (node (node (node (lf 50031738724379) (lf 7822338307344378200092) (lf 50031738724379) (lf 50031738724379)) (node (lf 12396716473473078755400) (lf 1053958868151468084) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 974931) (lf 8855446079352376918102) (lf 974931) (lf 974931)) (node (lf 131948911853575) (lf 118753161773088) (lf 131948911853575) (lf 131948911853575))) (node (node (lf 1333122667527872548) (lf 105557948629032) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 136354476007638) (lf 1116992771199664182) (lf 136354476007638) (lf 136354476007638)) (node (lf 2089087) (lf 138003608223776) (lf 2089087) (lf 2089087)) (node (lf 1144039658134208523) (lf 1071947978161913894) (lf 1144039658134208523) (lf 1144039658134208523))) (node (node (lf 7010591510958326464662) (lf 1144008871808237612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 1144034160575987770) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 108856349032460) (lf 3309873) (lf 3309873)) (lf 116553870163992)) (node (node (lf 98531217821735768159698950) (lf 9371972904725949218860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 1035944469373550664) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 5369266196) (lf 3457381) (lf 3457381)) (lf 954848888546983964))) (node (node (node (lf 14765236378) (lf 94561490010152) (lf 14765236378) (lf 14765236378)) (node (lf 1531272257522401300) (lf 1080983764853276724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056371) (lf 9372063005305799114848) (lf 2056371) (lf 2056371)) (node (lf 112155286732807) (lf 101166478606372) (lf 112155286732807) (lf 112155286732807))) (node (node (lf 24741897609229) (lf 981896874993221672) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956382669815962) (lf 105557948629050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 138002265882672) (lf 3449251) (lf 3449251)) (node (lf 1053928081825431576) (lf 999910174259494960) (lf 1053928081825431576) (lf 1053928081825431576))) (node (node (lf 32439015923739) (lf 1053936877918699564) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029942616135) (lf 1117024657037197370) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 127550328700940) (lf 3211591) (lf 3211591)) (lf 1144019866924613656)) (node (node (lf 99135754527527676485877828) (lf 116553870164020) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234498250) (lf 1053962166686400584) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342703) (lf 765694402843934742) (lf 3342703) (lf 3342703)) (lf 819740897712701468))))))
set_option maxRecDepth 524288 in
private def p25273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ea5aac01d198a06f46608cb90366333465c8cc708da135426884d319920d4c1a18bb7041608cc5ce401d803a341c6818b55037a1354268847f08e6133419c833d06ae0b5414b816502dd2d5666d8cfd1a160b9c0de84d509a234241a98343036a2eda565c4cd16222f2c0cf8aca956b0444077401d899e03cc00e81bd0a37146c66e4821876a3dea28dccf519fe134c652402b8a3600aa086c239005500760de84d509a211fc23984cd09a608cc03f801d06720cf41ab829702ca208200ec4d3021a13542688353156a05f465382e7106a2cb45aa8b0712ee007404d8c9c956b13541a98cf11942335c67c8cf7043e06cc1a18b9c90c3342468384d509a6133c651823300fe087c039886090431354269823300fe20840be8ab51932051c6768cd51ff6327a64cccb3196e3fec64c482199ee335c6738ca1196a087c03981471041329e6538cdf1a323fee039821f105d2ad626884cf15762ad41058ab09f873f0c0114fd39fa611b27fcc23919913fde22382589fe718442f34d0f8afe164631585909a0b00ac6828040825b133426984cf087610fc1c9845a816f02dc0c5812c99d3045c08f8ce881cb03946874ca5994a043407d8ff28a3f147c0154fd39fa6334a7afc3431ebd3fd628a802a9fe706cc0be896c9f8b3f14062416b898a05aa308c62d0c2211a2677c1b3026515ce2fd857289ef00340158cef09ed153e2e4854e9fe30a5c024457b8c3215ea2c3c5750b0d3fbe0c2882c9f873f0c01545178a2e00aa7afc02b04ba3d7c28a4fed830a2dc27f5ca75030a2d4a7f4c267062e0bb27f3c26504f1039e00c80e69fcb062c4fd4fd983062e4a06dcfdf01b6151c3114b7d830a2df2661ccc31415332e0c38a0a9987060c5114caf830a062c5874ca9899e03ca2b8c62d0ae11dee3b581830ef511b62368ca8979313140b84ac98b4a15d428946ff830a20ea236c46d197513f627e85a488db2b2426a846d099e11f47de82850dfd2b267ec8ac9179213342678a0b154a288c3a38cc3033605c4662815502ae32f465780d500a633442628cca9fb3330c5648bc9197633040698cbd10d305540de47a9830a1daa37fc6ff006600dc43446ff8f5200e437f45478c12151a7d7c08300d53dd613282c71f5d140e28185ae95fb3dd41a44ac99fb22b2457e8fe3832e06f27ecc6071fb13f860c289f49fbf124425e45bf8c5a16fa7eec41d073d3f6e7ba84be8c3f188430f451d8a3a00aa7eccfb519893d8e2dd85d70c7116a631685a89793133c46b818511652b260d684cf15923f647b14afd899e2c3c564c4cd099e2b240cc819f17912b2626684cf15fa066c5644fd9833a2aea7ebc49b0636139a7eac3ad1eb518be318862f1f4d3f4e65f83e7198d3f460c2887e8fdf06143f74cab99563f4464b807119353f4603c8073195132ae6558cb900ea32722a5c97f030a2562074c0e9005633bc2a54fcf830a257a29ec6190a793f36007802b1a0a0112285c62b0a153f2e7df812e9f933d442ec454188d215042ec4fc38a2a18a42844fbd89aa020227ec02b09fa147a28cc5190055160630c85809a371344266829d0679157e2af802a8ab7007c096850b0c56156a291c6190a45345e26784cd17962f1c2148bc49a0b148c30c85188abf147409884f989f2157a290c6290a4114b62fd852c81cb3404072452b8c5614aa680c4d3022115f6314857c99df18ac28b44f589ea339629780a099c3027c0158fbd0a5d03966808fc319f6039407b8ce48a4b14942fd853e81cb341468080e5099a33940698cef02aa06aa2a0c6310c1d06a627c854081cb133407281a88c9f18cc2f7c62d0bdd03960d684cf112a220c7e18cfb01ca193c3288ce11a02345c68d4fc782ae011a7e2c541005613e428e4fc3899e03ba670cce109a202140368cd29f8304b47dfc02b0ab23ef631485149a2f1344267812d0ab213d428a802b0472086468b4607899a06aa280c5010c0d3eee23d846d06ed3ee624884e51f6f3d4c25d4fb589a201b27aac4911ea93ece26784cd087d15be164825507963de2282c5050add3ec624682d309953ebe13d8fad8b5e12fc281c5030c49141e283862e9f5702641a44fa989260ee425d4fa78922139a7d2c61d0ac718b42b145078a0e186c25f4fa3893e075c1474fa1895612240b384ca8adb12242b64f9f892212fa7cec5ab04f53e6e24e84e68ad718c42b54f99868e3e5e2d4862d0b9d3e560c589549f27099413d4f91807e052a309c61308d116ae31085aa9f1f133425284ee9f1b0f5c22c4f8b8b4e16f631885bc8adb0f5c26344ff89fe15b40a54f89851e3e1e2d385b38c6216ca7c2c45109b93e0e25182b51f0300fc1484f7f881a3df6182821104593dee271844b0c5e18c43004f7989763dde1a38f758c3e18842e84f7385563dc613182788a7304bc29c86290ab13dbe26684dc9edb17ec292439583c60e3c1ca84869ed7131c25384a903d13da6185823286970c641a54f67883613727b2c489094a132a7b1c4cd099e2df27b0c57d1ebf18a42ce4f5d862613727adc4bd06da3d6630e85db8c5a176a7abc47d08e2106c18584dc9eab12f42728f538c363d46318862e8747120423b80cb07453d3e24b84be9e9b3d340c1818f10793d36426818916213d2e18b8f4984ce0baa7a2c2b1049e3d127a3c25104aa30e27a2c1d703fd) (q (ReplayFast.packedGroup 6 0x17827b5c35d1ed60fa2832c31905d5418e1ae85d90b960fa2830c41f06be0fa282fc5dd0c0941762d98290a0b700d48194d6f820635ba82cc0b106e132f60608cbca0af09442255055894e1322711c03f1c45414e09d8486a0a33d44272446988d2413e2d78278a09b104426e4233862608ca825c42f08a941262ef8564a08f0c241688c9ca08b368c0398d26a087067c7aa5041816240fe1ae836ca07b0f3425e503b84160fa281cc3c306d940de10582eaa06b0b047c94f9189463e42819c263055e09ea7c3c4a3007e0abc01a82911f0e09ea818c35d01c640be10583ee8a0b0f64263414b8296141425e4627892e189a27fc4ff0c69189e0a584bf0a0b1414313502d86320bb2815c50304f5355603c80711aa940a621884569ac701d46b148fd921e23f40e588ea9cd70064089851c83bf09040e281df1a1e083a734c0311a09047e08f80950a310d067348341068a39aa734cf1f068639a2813c49909c918be317861aa04b099417650239eb212f2810c35d06dd407e24b84baa03b087c10e8d32a037113480cc5010c45132e0b484caa02f0b9c106452d8a5a143c0104d05801e341280ac4eb0875404e123837f03b540462238132a01f0a540f3500d8b8a18e42e185eb08420fa422e84e2a0170c4c0415009a012402c45b83c3152d402e1e683bf115d402655388b5078e2a52803c3b7089940162d390039ea2138a4c2ca1103222612800ca051fff06444bc4ffd9062063c5814ffb86b60db27fcc263055209ea7fac5c90bb13fce2ed836c9fa7175431c4fc5861213727e1c30905013ef621084e49f6312246854f9d881213727b5c36b1a3717742f84d1989a2137268bc41108b516562ca822895970f645654d0b899e1372684c3190691341e181826d0501340e2d485db06d6118c13c4cff839e08a267ec32305e533ee13185a904f133e624584dc99ef09b4142428384d60a0a67ac42107d933ce1b183fe99e30c1410882fa8b2b172c2ca4cef8b9e0d1a676c31905dd33a631284be99cf005c00d8cc504ca3e742e04ce58abe167a66fc61d097d337604e834c99b709b417d46ad803600641f6468d8d1a06143564cd78b32170a66ac01b002a3332669c01b0032331a668c61f0be13336129822699933fa42e0861f097d331e1ae83ee998b09941784cc1802216142c081a90a32000c0624cbd9fe60e2a318c09f0c62007a65dc50b0afd32e61b283fe996f0c340414235883608d265ac44306fe10aa659c4af09dd32ae1378301065a0bea653c223004532961878ca3891a1372650c31109b9327e1988350993b09ac1404c9b8bda17041754c99847a175a5e5c4af066213c25aac40d080914862908ce495970d8c1b94403881210c4201453188261372295c52b0a62027a087c415021d21861a28256907707040ec46318a1614c2316c0c50016076a063c525018d18ae11180208c530c3c14040a1868a0282310c48909b914e608a8381088a14e4062461985120cd230bc37b03d118560e081da8c2712bc276460f881a1372304c5bd05d515ce257833109d9156e2ea83468a9b045406981030ab511e61328163839209e20afc15f08f2058a0d0c54d0ae606822adc0150ab517fe00a8fc28bfb00447e245fb822e33ba2fcc4891ed5030e00880c2804700540114063802e018a0edc01303b5007e00a801e83b3004c0ec41df8026077a0eec01303b9032600880c8818b004406240c78022031a022c00f0089010600780408087003c021420d80360832010c015004117ce1298224841f006c10745ed8c42184a2f4c6210bd116de31085b68b1718842c545dd8c4217722cbc62d0b2d154e31685528a6f186429b45d78c523fd22bbc6290bf115a62bb85688aaf15dc2ab45498aee1522293c5770a4d17562eb85d48b8b175c2e245bb8bae16ea2d7c5d70b5d166e2eb859a8b1f175c2c745eb8c1217ca2f2c6090bd5166630485988b1b18242c645df8c12177a27dc63109f5172e31885ec8b9318c42f245758aea17fa2e3c5750b9516962ba85a48af317242fe456d8bf6171a299c5fb0a65157e31585788a6b18ac29a44698c2e11a2294c61508d113ee3078468801b13ec0064061810a018228dc4a91f611006267840089e7133427944ef899a13ba276c4cd09d913c626684f0898f12242634405899e101217ec4d105f90bee26882fa86e7122c1b9437989160de21bac48b06e90dde2458376850f12341434283891a0a0a140c48d05010a1624682848807133c2014407899e101a1ffc4cf07fd132624484c88997122426542ff89a20bfa28ac4a70ad9018600b802f00e2018227ac40908b5134e20d810a88ff1424096c6290a51043600d810d068a13d428a401d9f6a0072072c0b31eb5007600e8ca901ca3f4c6628cb9198206cc0de8cc1195232fc2698cbb021603dc4428fb301b20e4c66840e588fe341c00e8ca919e604b407283e710c2336a23fc1bd1952146c0de8ca908fe20ec0be855e9077134c22b8cf119f6335c67b81b3088e05d4588455f89aa134426984cf1f7a32ac11a88351076082c417447f825a007600e8cc7198a33a466081bd197206cc5aa855f19a63304662847f08f611cc26984571992111c68b8acb074e346c0b2455f998a32f47fc801b1796022400881b3099e157c07a8c9901de32fa64cc0fb19352f2e26684cf0882) (ReplayFast.packedGroup 6 0x1a2c34886810396165466943f78cce049c32943ed892a12ea0c0c01b002a102420984110d221a043458cd30bea166c2a88228820f005400c81810d26105420484110cce1a443458cd30bee155c08380b10ca5060632981810d22103c205840d0c1a199c34586810aaa02c41e185dd0aa20dc20c0c3ed0bee155c1f685ef0c06060434a86530aa61a3425383f70d2e1084867844d0cce0ea473e84c88aa70fb42f786030ca6107c80343f787da17c42ee865307ee199c20c841b0d161a041ae83c306d615460e5867c87ef060434a8653002a006473e8107207602c41ea868a87db060434a801b0032418467a8cd30d1a1a5c34583d5083240ec73e86668303194c00b801b00320f341fb90d107da10742a88677092e40f430e85530ae218343488421083e0fbc34b868d08ca12b42778197030219e2306c0150032435a1f6c01b002a0064867844d07da199c30186910aa6102c86a4551a1a20f3400b801b002a00648698a710d2e33d4348840f08161034333868b0d0202c408385550aa2155c30f85dd0b7a183425d905906da113c15381cf08c6094c17886830d121a1c1368fc2a1af103c205866721ab1a2c0588106a1a7123c2488697034613ba868c5f10c3e0f34869903d092e19da1fbc653079a005c00d867b07ee1a4486885f10bea17bc30f85c50c0640f47ef844d08be123c24a8697083a1a142768333062a0bcc34350d199a61a2c20c818d0ccd39f673e86530d2a0f3400d801902e205b486983ed19ea4342869c5f10bde187c3018fdf089a434634b8e87883a29c60d18a709cfb194c00d8015003239f40b38e870bee17d42ab859b020e02c434584170d02089c128867c9d0f006c00c83ed20c2334c1f7841d0d1a1a2c1ac83d5094e032c1cf4e7d831a19ea1fbc65300360064207840b0cce1a2c0588e7d07ee3a1a867c419082a103c34586930d22334c1e185ef0c061132866c3b101623fea865c0dd1ff6176c2a250c999a212fa863c36308160dca7fec44f2032130219cc4eb0671390e0c281830e6921167fe8183031221125b6c3bf07662db26b1c193032a25726abcd571ac6390a860c3c12181431686283b3079a23ca862c8f9076e307a861d0c1182e0f3447850c1879e0f2c49a48e9839e073447450bf952e2dce0c28b729f6f12447db84e2a13f070c10e820c99cb0e440f14af995f233943f580b30ff1339605780b110212be63e987e3016a1f522afc1f7044608ec0e08ce515f215fc2c0855f0b420744160825699cb07dc11182af056a07446728256a1130abc15a82bb18a114de249835b211212f2286c3ad213e12f205cc50d0a6e02e285ec30f050942ee1858f6e8a0f141c271447f814a11fa85cc2e3066939ae17c80668a9f039c2a78e6aa16f01e431850b59a2613726abc07900e2355a097c18d025d33a624a828f0b7633a2859c079004142c61858530a15f406422540238206008a856c623098113f627e825a8187029406150ab88460e2284bd09703fd42a624a84bea14f02a42fe50a58c5e3f7a23fc0d308fd428e25284c6a14310d4277509f89f6186a7b6c5830b023db428c8001008142762b2854701b9426e1b08372a133120423a82a2a12f163c312509587c60f84849c36106ed0e9617c806c87430e9423a83a09c7f0c3c64e4d5f810e34826a9cd531c7e01d46af4d5380f201c46a950918922138a847c21107fd423620d82369cd30714106408d811a39a2845c30309b940ee25284c89ff30d6c1b54f4388323dba79ac4ab02ce1322799c03704fd3b9609a835b1ff614962508540808b032429280449dab3ccc7718ed506fe3b92799cf431e660e0479a4f4387060e1c7a14f4d89ce156e2ad863899570c1c26e4bc7a0de33ba573c0371ff111fe08a85fc811f023c03a82e70c5611fc5734ba1860e020a57cc1c103da0762090c0a502420312575c239043a08340e8857b0b252b9e017807500c529c625884ee85ef0bdc036451d801e024c28e48658aea10aa0b1c49714e20cc40b188651622265e0c58a0c90cb41d455e416394e22f2c24b818902c60c3441481a31e99058e538833115f6060c5388bcb092e058c57381a31741058e24b8a711796060c5e289970926117c22e88650be216ac57582c302c52bae56e81a31729265e57581a3175921962b9841d066221944cb907520762be257dc30b06a52be657c843515f50fe61fc8214978b0cc4168835094e312545384b4f8bd6170a538cb4f030a29c24cbc8650ae610745e28435178e2c441f483eb0416081c0718ba1132e0c2c11a48658ae610745e5908b03462f145dd8435195621945e3508b8ae6107457c8af5086a32ac57d8865840e0fa237dd08b211a1bec01b8864a11b00cc01c87a4a1171d0c408803514b536de6db8dbb0516362a844c61d0bb60daa843c433210b12b42765083892612ea25bc4b7090d420625583dd098d41fe0e6827f0b5a16c42ef856906de41f62328142a0f7073483cc35d06d541de1868352a0eb12c40d184f0854b09bc0f182a49f4b072c1e2836a88c30efc23085df06da117423284bd1f4a050a230c5650c46050c23084bca01b0c64806846308be0fa432784e2a01b0c648069064a0e702cc0a185650ace177c2d7836d08c609ea838c491097541be15e83c120db0734681506b8c06113a834c3af06b60dac11290678b36))) (q (ReplayFast.packedGroup 6 0x26520fdc0b5111907d60fe81fb03ea3c4a8b9c0b111713d667ac84baa2e310441e9516f815e24a2898c411226145b60c889c0937706444dd516b882a115a897cf7720e1408e81190788c9f44bc327915ca2d3413c83c5137839a41ec827d04f0bc144ae1328c5d84c631723f8c7f12255221605a80b3110944ae89591368fe3062c0c987f08ff3064c3fc51678af216128b2ca21031a255a8b1c03704f545861dd88b2a2bf0af40e682789333062c4cc515d885212642714cdf826a184466f515b832227228acc1cf1a0526660c88998a2af06344ae499ba2ae062c0c8899aa2af257c0c68a28a2ab00d43a6515386160d428a8c2c520fd11fe23f8d28a25344a42f0489b8166226a8a7c18d1429453618d84e2a297065440851498b92186a8a3c2a721453f561ad84931fa9451609a84a109f516ee1af842919f90a3e2ea85bb0b5e126c131831b051d450e1ac83728a0b12a428246f1806e1bc28a0c18b1021264e0c88992a27f06344a4513d8b62149c02d513b878a41ea89cc4a509d91fc60c887f0a26f1fac0c68802a26b13b420e83e8a247124c8915133883a115a898c3d908a544be1af842907d144ae0c7912aa25b062c0c8898a8ff306443fc512b832a251a894c5af04fd449e531819310d90f4e1b083d306e54496127866ca2470eb425e512187ae2b2a88fc1cf1ee1316e132826318b5447634181850d45446e88d8193030a191a88dc645031219e2324c1930c91446601c8ce6a22f0adc25d5115899a12bc2434fef87a20ee449746718ce2064c7f7511383122012887c32305d519d68878674a22317c42ee9078a21f062c0c28afea12b42541bc4b3b830a2cea588c185162144362df8ceea217060c5045109940a060c50e5107830a2d0a589c18516252c560c28b14a20b062c881c185160d44060c28b5ea1ff280c0c18a1aa1fb06145ac50fb83161dfa5dcc18b177143e602e807e981f0afc1618c0ea1ef09541e7844aa1eb04d40a14ba983162ea2879c0371ee92ec60c58bb089cb12740ce84e4a1e3125c25e50ef88ba12ea876c313046d43ae1858620a1d3062440650e789520a7a68cc35f09323462872c5af0bc1432624990c920c1438e1d990ab19e733cc31a50e18766420a86fc2bf0586302a86ec3cb0975436e2b78a38a1b30efc22650d78c3a12f286ac61d0981434e1ea909aa1a317bc867c603089542ae24c842309c5427e1ae81808c1b183422680d307152b2e253839c8d871b0c565487b832621ea382c039006e1c1236ac2c10da942361329064851f09e414781eb068d41a61328cc51f1609e281cc1cd2067340c30e500d86324292803c19310913f0e1ae80e5878e03927cdc18516f53e1e7c3818503162c0a7c3c9ff0306285a73ec1831421346666883f099fb075c1c443f186be10a41f846c7839a3dca35fc6c70d7d33d61828d1899e7187c7ef4cd18bda17c265fcd1b06d932d615e82bf182d32a630e84ba8d131b143444bf599a233d2575c3c120f52b2e40a818f1445212e15e82a917111b8604e86e88dbb06145a846db941a062440b46d9894a13c236bc2bd057e0aa45fa46d5857a0aa43c246d3830a1bb2368cb6308522daa367c6cd0326061441b46cd940a062440746cb830a064c41846c9901206244ff46c783261bfa362c18b0326061441546c38316064c42546c1940e062440846898d12063c0c188008d7f282c354c18910291a26401818913f119d6509818313f519ce15f82c10e9519c6402818913f514de1d685368cdf126485541c383862baa336c1cb20d1047e008811e8cd7091c65a453981ae14e232ec4212019196e1318f868ca7099c67e46518472427a326c313211918361d58ffa8bef06747cd45c588222b2a2b8c017003232a465f406b89a201aa2a9c40b19e50fee1fd80ec8aa3041c2a985510812103c2b845518aa6041c0c885c50aa2006c00a85f70ce610443378cd30bea166c11481cb0cd517de2a8801b002a106420a86dd19a617d42cd822903961b0a2e2c6e1082a19c22cac253068d15560c581850d3d154e0838553030a155420786ae8aab06140c886688aa7154426d8017003600540c881930aa6165420c86510be217d430f859b0b8a335411482270c1a094432681cf0bee1b6c36685550502098413682f10da1155615385550db20efc838460d8aa2154c0c8859508321834328c01b0032334c67a86de8c1b0c542a881910aa6165420c8017003600542f885f50bd617742cd85c50c6e3354114822705de094430684210d89183630686d706ba060432e460d862a136c36284e32122126c306855506ad1836367832d0da9165600d8015003219d467a85f50b36089c128866a8aa706140c88553083219a22a9c1850aa2006c00c859507de17c42fa85dd0b36171466a85530c19193632690770dad183635485f789b60d4a2a9c01700360c54177855303021974197865a8b2b0d7435545538aa61b5a2abc3d506e9155635f82d70d82073c35c45518aa2106420b85548aa31544363841b032219ba2a9c32f0da515462a885530aae104c2b8c1910ce5155e2a98555832219b22a9c41508361b2a2a8c1910aa2103c20d86c919a60d742f885dd030219622a8c66d081a19c4669835d0be217740c0865087ef00dc8194181816640e2083c1810d26041c1fb867d0036005420c840f0836) (q (ReplayFast.packedGroup 6 0x23140c1818b113d49ee0c288dc918b231445052798772228a629c31519e5303e93c8c0f18a531865d7818b0ce52f068838a62975f31845cb8baf057a2f02630cc6105860afc5c65279984e316415e8c7ea4431cfc191873ca3c306643b847b3a4421ef419187b28dab1b548f04b138f8e0c5c3dd4a27944e062c0c18a0e944f2c4c5134b1596862d7459b8b691f322ca2514cb15145149de1868620a4eb103c7d8505587aa4152939c313046949c6036807ca4df0c1c17d526d826e04d455b4b35830a2cd2784c4c51e1149861279260a4d728745098a1b142a285c934c3191f31496e245925aa4cf06145bf5265941a060c51248db830a236a462c1851189498e527824f147549860e4925f857a3c6a685c40f1a1533ce6799090a1f743ec3a6525d881e496e2679259861a13725d2cba5055a2e941638772a4af10847bd5255858a1d1a929c3232475494639d82cf14591e7e16182cf0f3d1c8639089a1059e1c9a390c2b705761c82621cc4305860ab45f84c4397c20adc6214ba5970e0adc5d2524f85560b1439e44b389660e7a151c04705454936509924b86ba3e92634c491092a31a254ec3ad077e2a72924c0e1040e0fba1cec3e30739491e1ae83e8a48b0f141e383bf11ed3e061918f80a48706444554f8184ce3e0291fc1cf247d4906198908699fb107c67e425b9592096a83fc03720fd433e2ed90ce924f0f24493522b86ba02d409a922aa47f07345ea4e1d83960f2482c4bcf839e2f3a622ce1d098a38b25e7c1cd179d2d3e1328267188903e61d5841f01f10bbe1f48b4f05dd48f615d87cc9ec73d8c148523b877e33cc8cc498d8316263291ac421246942b6856836c9f83045c7e0505da0ba186a664c2b3199148e609380dea46f2b2412b4cdf84ca337a91ac3bf01f148ce2198452a15b177c856523181ee487a07cc0f90c06176c2f7903f01fb03f490f5111a222487a2a7c1130a9d337e24b8cdea45f129c1eb84c8a45b07541ce4bd1839e07345e846098c121762828d0510c0100ae015856d0655454601b9150a45713ec2ec903ea4530cd436c514782d240ea295c3a9228d07ee05981fa80c30184042852aa0e70f0c8394bc7857a2f1a4afc95f0e8d45ce2c785e092bf2a841608bc71471226e44d819122e5226e44d895ea44f0aa488f52258626460a8cad19514fd488e1ad8610997f0c448c740f986ba113407c8101197e487a910c31906361ec290fc35d07d548760588708a437417c22752198786237a5e3c255178d485e0608edca42b41bc867521386be128420f921181820e2a907cb4f07d1483613e90e520f1477e5168191133d40968ef9024a41728d40c58b8ea27f0ebc7fd4f13a27e3c4a904c20b0449481e16985149f2b3e544c9c993143d48161d490a29e273c4c5095203831a062c4a8513f831644fa900c1cd145547fe6818589040947f62f0858f040947ee15e9136937726ec52b4f95831a3e528fcc989032228528fbc1cf1fce47d68728370a3e7073c8b451f184a208928f0d1e117ae0ad43c151e3a3c62fac15787889993125466451ef858a28ca2abc3610aad47b620e8315227147ae2e085c30c3e17ac25e845d07d53ff61e6812b1ff946168c28f4aa3d304a409388e2a3cf049c22651e588424642116c2070459478e15582c50f65478615882cb0f3d33be15e8cee9f33072412782bd1f323f9a8efc5c10b563f9a8eec31b2155476e16d90a2a3b304ac44651d784ce0c5c7c151d5862a0fa420e9138a3a7172430051d18252049c47251cf884212742714f7383923dca8e6c5d50b29472e31185e50715472620e84eca38f00dc81a51c186c20dd2677c2650392093c8e08fe7041616a48d88ceea38b0c5417551c384ca082c15e91c18392093c13c82250b3216b2318c49723810c861908630a3833eb47f34f779eee12fa846ca51155628f45408aa304160724127908d19af335c112478f806e1e3a8abc2530842112a816c2652059244648883b9077623aa896c2bf05860b1c3c449999332455a488cbdf07a22442844d12d211145b68b68a62a37f0c4c20b823698a7314c16687aea37b049c8c84c6198c22e9a844c94d031a285a628cc6d04ca3142339c673147a2a3415e8a628ce7422433982c91459422651982c314b131861648b868f971f2c3c782bd0f591b5e63086d7233a1eb48448c4498c346fc8de8c60a37f310462882b717b546f615682c317d546ee0f083a098c330341558c60a37301240af51b7859a46d61648736a367094c12a8a2aa3632a9418c8a7ca35f0b3c51951ad831a250a8a7d14f129546ae24b849513d546a64a7818d1431469e8d38737056a28ba8d3c2cb05621cf28d2c251215d468e8d18741057629a28d1c2cd05661cf28d0caa1233f0f2c51c519d859a0acc1648784a337466c15d82cf17d5466e3c482b70f652b1e24b8495158d4136245904ca3331084848465d841619728cbc3cb0981443618b910d1e9546560c889d0a32709841405191a0363f7a8c7c26b05a60a028c6c4230766112a178c05d05e1443e133910ea317105c8695189882e3d728c3c191139d439e13590e6a30b16dc2e05183882618828c0c0b50166223a873c2d321cd455e8ab8a26a2ff02d40598898a2fb0c8c18c8c60a2f70c3c11b51798166224a8bbc24f068d45d61e288de9e2706444c349958322) (ReplayFast.packedGroup 6 0x245c1e288ea8f671ecc58987cc85df082c17744b387c612ca942c365080149de1878fc0a4231284908445588121152650c48d194149ae14a81e0a4373c74784cf091e3544d66818ca89fbb0d7410590790c12176418a85cb226902ee05d8fdca42b10d453851bd883204428ddc251089d46c63a081850ec946b621a9138a117486c1b85037860a0bea6c4c0c11b1133f61da8cfc9f131234268908a9ef30c648484f63892a0c5c7bc4f3b89363d8c2734f2986020c340334f2792f6251405988828c1309941ae81cf06d6082c3044ed9a2760b0c7ac4ecf9ee2098c7c44e3d84ce40da29dc42107d514d624b903c816f14ec29e85350aba02da6d5c41706f1369e18882849b4b10bc65c4d9f8112147a6cdc1cb06d535766ae8ed71e4e0e1c79d4d5d9aba3b3c1bf8ed89abb0e0c1c08f289aa3354403a80711ab935466a880791c7925ae4b58d349b3334ec6cf80731b55320e6cc80731b4925ae6d380731b3524f64b58c83126a25041d5893c913324d445b80b5113135c605780b1152d321e6b8844e92d7321c8d68933076624ba4a1c94313e202bc4b54943816602c44a151ad875a0efc49d4c8787760f1c1e68c80990746b464383b7190546b61d883c3191544f61e48c868173040c05c802299470c2465150d18726033284bc2e300cd42360e2824103b541360c289809f7f04647df8d16a0570144697501988320dca808c40f24ed33063a0873d06361d32005ccc103b6001400585fc90c307c44305001849208fc1a3414d801e00440a64425884a0c7c27149b585a6131a4d9c99d200226d444483cf079226dc8b889b2a00326741de88889fc30c5417d4fd789a20c1c3104fcfa27a09fa7e0c4cf081a18827ddc421219e40fa7dcc2510396112c82f836a9f6b10848119247043a112a1cfc4b506ca0e7a0d0c23d012a3f020bdc5e50c6d039e84b84ba815705ec05581a101cd042e2f5810a9f6710844e7c9cf03793ea686883e89f4f0ccc9434635855a18d27b6c5db0b520dc40a0827c9dd309040e281d883a307040f6827703a1115621884549dcf095490a4eab8b521622740c1a302d913fe24d84ff1fad39fe10383fe9cfb0ff410a4d89827205226bbc2c915fa3ea26b8d019097904de09b84fa9adf40ac25d410ba43e0386070810a99f7105422a46359f3e33ec30e460d86b618cc31a86370bb617a4280860c9a330f348de4d1782324042016c051005931e62548c78995713348264c7b88360dda5e2c309178908c60078f6c845f08c426d822e805b021c016408d802e023255dcfe1157531461808c5098f30b542634c758bb60dc2636c071043a39c2628c32f06a518be3179070987f0b1c16187849873066c3a748bb830a22ea5aec42f01e506c65ae81b0984f2c74607c18514612d762088110967b29647f38a76962b22ac10588a487a7060c4a241b188220f4c0d8841109163ecc22b4b05830a2ce2581cee71ade39fa53dca7b1dd235dc07f8e8a94f729ec07b81031ae129ee6b380fb1d01274e1b189d293b3061458249d388220dda4bec18b030606344a244b784de12da368c4b32375138626e8fb500fd06c6188830d036225f463041b192fa0c1c188830d06261384208917108b60ea40d844e186260c1c4e94479831646b20d8c99b16061b444cc81b109c211e24e9c213187d273e0cb8f549393244415f82c3180e0eec477497d996e273c20883110916272223cc97d08f1273e208848b13a627267dd84dc88f311e4800497d9f6e0c644be8cab030e25424dec9bd163e0b0c59e49bd857e4a4223cd0710c3a16a40c389bd1362269423c89c8939b0ea468b46d1939a1b4463d8b6913b2309c54646d18da23ee24e6c9cf20e23ee430d8f511f4e0c6453d81911399274e1898307082204441e9821313a6303c63a867308220444183831304260f4c2a98b5d07522c545af4c2798a230e463c8c6d01c604dc68c4b5f83224a2258ac67312fa2c524e9c41102220c1c189821313a630fc68b83a9184e130430e85a916be31660c38fce984f31646138c7e93a7104408883070626084c1e989d318eb30fc21f49d385c2104408883070626084c1e9855316ba274c3688eab1b1204144bc818512a5274e4e989cf939e06448468a6293a70ea47f190a513a63d5261fc41106c64a2a5aec41108a52c5658a8a81950206145ae4041808200042eb402d805a0102613cc91184e30fc8e18c749a33082c68c4cf382da06fa58ac9cf0632061c58a4cef81e6042a4e9c97d14f51b463688185030e254a4e7c9b913a6270494289ce995727fc50189fb19de27f24bec185032225f44bb831919e53176946895c96bf2d145af8b2b08f22ce20b0c04902c128a6514818b1cf9313e23e84dc939f3e644d749cd939e10a44e64b4f89162c3e2688caa960f2d3c62e8c4e94f746c418c842914f52c0e935818516062bfc5848b07161e470c5805295851a2faa949c19b155d46765b4831b16a1466e8ce919a942f285c0c28b02a5230b2458c528f94b2061459e528d941e038c551528b81d610124bec97d085225fa944c18512f13ece7d984dca50f09bc937528593b20c644e95283887e1162940d2810f060b345ed5281858e0afc3c445078922141a93fc24f069906c67ef8fb7214a18940cd85d50da206c41a446d18da22d920d8c1b1214949f61278204918b)))) (q (q (ReplayFast.packedGroup 6 0x1540f88560808734e411f841d1a5a404c69281531a42021c8538d290086005c69181e103c60a241bd8001000e34c40868145072d010e69c823f1a5a054c69082311a7a00a40218d3a846334e411f81531a42003c69690131a4a021c28f85c7088e0d0c27e821b053634dc0f0823104250a6e80e8d3882a734e40248d2502a6022c0428d3d1a460a7469a820f0749054e6968c97192a14fc69a8d2f03c2011c14d8153072914fe29f8d328adb34941a18345201e34f229fc23b202634940f581c10ada3fc469e83430a7d15b60e081eb1a4a08ec8098d3b068a14fe69780131a4a01247e382891a6207640d985830b0214cc28c80a3002e14fa2b0c087051602322a1c23b03d618520aacd25041e34dc11d816b1a5a34cc2c285810232111c0f580cd0af216847fb837b0ac104be69a812f1a7e055469483871a4e048429e855d1a2e06b45e48d2e82ab04bc69f81550aba16040b5c23b1a6607ac0e080cd06f6076a0aac4471a4a345c2fd81ad1a6234bc0aa816a8a7f4054691451d9f8e34ba1b1c36306ed11fe207811088a334fc0978d2c872f42140d5432b8aea032a123c4eb067900a601480551a4908e604585228353045404380a5018a14fc0d4856d24d634f411e851d0686150c00d8d2b1a6e0ff40f0821904630a24171832a828f0044692837b070634fc26283e11a6611040a381eb1a7a195429141479a5a0dec0a38d2701a6091a0a3cd250472349c809844106f634941078d370476004c0a38d2b046235041c38247819a34a2118c45107fa2ad20a3c01901ee3f2a046c23103b1010e692823908fe349a014cd2503c607841448295053a34ec69080291a520e6c1cb8d411a7e023469c823f0085023608c8d2c8087021c0078345088607f4020825c805300a469c8d2500860454696404383c20a2414e8d21010e02340868d22805334e469281e1053a348404382950512078c1bd8029047e35046728d3f0192010c0a28d2f0bf205b2064c0d51a4d031e0f5883a81230c241424045848e092469a926b1a79010e0638042800f02440078147000214647e6853d000e0322000c001000601120aec15d009d148e11e8f5e821b04341d2c3a51a6d0436086926b1a7504360078055202a0432020c5a10b3a148c02050a7872e078a80ac06f00c9186604481170bad083e335820e8473021c7f88d20841f07140098239003634b480986190b26168428c80890116021c0428d311a7a3484691820f10ce403e7f88d3a841f08e422084471a8240541f2820f05c6019c65b83388c33160477482890c3234f4146900e8c33160477482890c32021c807c0491a4118668098013003608e428b85910bae16742c08619047234ec80e88608c3308e400d8d2708fe34d4853833f1a6607ac3288ee905c6186223fd00f06f60e5c23f50a784721674699901d03d6095a809c115023234a48688d408cd707ac69945fd889209722bac1551a5d150e00c90a68a73034c693442b811602a217ac06d00ca0bd404140a9888a0e0406b8115015200640018d2b0a72031407a854301de15d41f2842a8153045400885fd1f9602a407a80eb1a551586215821b07ca0852097c561025e15dc68b412f825e15de06c8d26825f158408c8447025d15860f98119047615742ac85610b0215dc2d290130cd63fdc0e283e50436085469b49f9a50244b416782c90f451dfe4b68187031a27e23abc09d23c21dfa04ec09d0ead38060c289709a87350c07f80f71a91350e6a180fb1c01341604d87ae8e4b1c9468287f5006e1faa682c033006a2532392c7250dce00e438d496d831606440c2896c9873390c564c75903161cca475d01d1bbd08864758deb044234e2475c223043a34da472c3df08a5219e11d834503e2097238ac18b115d1c1647582bf11dd0966564825880133414118800903b11b9637e8867006e204a04ecc390ea1026e38291551035025e04d8097013a02643ed409791ca025c3f0409b8e2a1c3404d86e4a2df0674949509d914222144735067831e060c4164f2b83f23caa7d8c4091f614116129834c9b33098c156827a9aaf355c6cc5027861a3dba7aec20b241e0baa71dc4a7098d36c607f80fb1b61365e20d8f5c9ab341146cb4d539ab238ec03a8da292d7354c4b542ff84de0bfa7dcd09d02853b6620b837299f31054310484d862232aa401c803109a06043ed4cd99eb241e2658c3c51db130fe20c8cf896270f047dc46138666184a54ec1cf20f11d4e398875300721baa4eaca9d15220ecc54a486d915a2a14058895284eb46048b789d482e308ac833837082af122413a805300ae3364658817102da055c0de47cb8162253213ac2750912123415387cb09b20d5a13ac48d04ea1e9639d827785861cda13ac48d04ea09da38cc197204d09de0c2875e84eb30fc161827504ee1e9438c8b1310d91e96245848d0f4a0b0c3c5486d854e1234940886d0f212c4e2488f6d21ad21b626c8c9e8a8315041b547cf822a03123e6cc05196a2f723c7c86d006e206238cc7cd0f1e1c6416182c70e1d1c663c787cd091222dc01b87188f1f1f343e783c7079212243c78a3c8f9f1f34245848916260b1416187ce96271f34245848916262a5c01b87ce96271f34163848b0f151f362458489091a1f345898c5707a22f72589c489091a0f1c1e48be48f9b122c244848d121e) (q (ReplayFast.packedGroup 6 0x3782387c3010616085a372c18914151b56086865f898a06fa196c6bf065a41da236c1cf223e114e872836a87db2054268806b08da282c02f8a7c865b197c22b832d15460c5420e845306ae0a9c36a845306ae0a9c1968aa3062a0cbc198843314fa29bc54d826722c20fb430d85b31f4628e2229c41d065a2a8c18a8309061a0c2c180834f14be20545268a7d04ca114c53782ad0dca10cc54d916107da18742d485bf1ee236647a48c6d05d91b9655183150dab141c55244538cbe114c330c3a908b5114e1988aa5065a314c551432d88a60cb452f85b98612463a196c45318f20f6454983d7153628e41988aa5065a29f432f831504ca44cc0e68499200a495413c44538cbe0c54537866105ae297c51c85b907ae076c2298aa5083a1b542d386c722e22a4a36ac49b200516e6537866105ae297c1318a39054e0c5454d849f03ae3e8c2da85b90b52179436a91310d8e2a4a36aca9b1472197c20e86d506b60ebc1c446618cbe28e433086d595261b461ec845a8cc329bc3308a4d0cd70c2c1ab46618a2a2a6c0eb83af06b6072c6cd85e10b1e1d1c15c82008cbf105432a43eda0e22a9419883ed14dd195666589588c5b0cbc89c461787aa3cd230ac615191610a464746158842108c64445fb991a324c20f8c90816f034c0528103016d17e620780ea82c312c40b045c7988e0b1c3dd45a38842433c83c4585a0a2112a2c1c583056e1e7a2c1c58305760b1c5eb45838f060ab43c245818daa478c5ed87a305723102074c01901d1146628c8d431a8d15f61db921282bf0b5c68340cd819a057a2bcc1670aef068c0dd457586b6051a2b6c3191f55158e0c5871a86c7102c1b14545830a260a06ec54501b9158609c86108abb0acc85445598622020a28ec51d0105150e163878a8a7f061446c4539830a234a296d267154d148e55481851701147e593818514751476183830d0671092e164824b063e44ba239c41706c511462288473120514666a18dff0206383a07dc0fb160513f651a8a2b096f073c516447391fa11440e488f088a323a447e442b8dca10ac01a80390e8910ae3d3803314b90e968e78fc920f10e66210921e872f10c45384395834a13c2195c199033e2e62121c243202d0bd60e7920c8537103c310428b882a3e22124c8fb078e3062118c23107560ed4478423191e60f04497420f881a423a0eec46b08e63d9a005c00b078a3d620edc3d7246506d6039852d00c506a6129844a82d7176c2b1907d06d90576187918282b310c427741558812084c6d24153899e3e720a3c1cf06d504ce20d8110825f0c241ab412183462f2a086c41508b5032601a8037101d03160628035006e205a062c86b00662982054c09d10c600cc52b409d806a00dc4064005800a35e46b480f71ae5023643e8033154d011600780131b21010e1058cd71c79010606586d0805306440084025855a447a008c1871409002e1e28370801308445aa4007813a1d5c0ce819f0eb100160028eeb01fe3a32002c10301f63a0a001c40d197100060048d3f1a5a15dc00580031a52002469f8d2d1a7211240008d3503e608ec1bd8d25000a34842b685fd0b42168c2c084f903ba17ec144815d1a6100160048d3f1a5a34e40008d3503e608ec005837b000a17f42d085810a8634ca002c00b002235040018d29073234e4696837b000234d40048d3f1a4a325c64a833f068634f400281171a62032c275833902b212dc19d4005810e07cc11d8013000e15f42eb800503b5001e2248559036a04ca001c0011a6a002469f8d3903e608ec696800b06f634940648115000e000a005c0011a6a002469f8d25019a34a41c180c91a5a34e40018115047607cc003c56d1abe002a000c1e3001234fc0088d411a5a0dec1cd8d29022a035c000855d0a7a03140528d26800300446a08d2d001234fc1cd8d2901ae0dec69c84491a4a001c6908d27035234ec1a280008023002469f8011070234a41bd80cc802334e40088d3500121142008c0091a7e00442bb8d2c802334b40088d291a4a0cac6988089036634e411f80091a7e111420e8d3908b2198432f8fbe8023004469e8249001234fc692842b1a5900466928011010a0bd46914011801234fc69684450022001c69080a9008a00a469d40118aba14f40908d26800f34942fd851d1a61000e08a823b03e60e0c2fe85a10b0214f431640018002349404381150022002469f844903fa148c0148d3c8003349404381150022002469f80250006000469d81fd00aa17f42d080410a7a0a2430b80c4800300946928087022a49ac0f081e305120dec00080071a4e051469881a9072d00260218d410012339469a40098086350469690131a7234940a98d21010e003c11d810d1a7600248158d331a4e07ac04685190b0205ac2a18d2901a6051a046c65501a6434469440099a7234941078d3702a634840048289051a34f404680171a4639ac17c8cb70669023669281531a4234e469690130476021c00785190b020234387816b0a7234a2046c66b1a71002669281531a4234e469690130476021c046866b00110236696901302a6348469c823b1a4a021c002866b0119043611d808700aa07c4145810d000a0022021cd2d202634e469281531a42021c007823f088e010c69a812f1a760154433828b008104be69a8d3902aa34a429c812e821b) (ReplayFast.packedGroup 6 0x944618428f85560a3a372c49b22991b6611f8ff68483090473441dd86160772063c23b018d1aa607a877e8d23104c7b4468f899e404232dc30319b519562048da48c0b105467745f38782249a2c5c49b1f0114be1e28fee8a2f0be419a432d86b60eb4156832c89e7073c15f913488a70b248bb85cf0ba2176c30f90ef1f4908ce17582070465109e81984c0803f007c66143eda2e63d121a4c5ad083a14040d4431f86363d3218ec4a91369092e20a8ca084070664474412389520ccc36c8fc7054901761e484a303ae0d6c060838c803f0174544801f14de080c51c865b1542092c552812315460174544801f14de0c6c24d856e82471d1c18e89f502ce007c537824b154a126c02e8a890636048c32d8aa114720954786431d803e29bc1258aa509360174544831b0246196c5508145007e013c71b8a390f4638e42628e22849728e418f8a4d0496007c5378a0b00ba2a2418b8a7d063a1aa2125c7470cb62a8441d805d1512196c550825304960d1c2e985010ba216dc00f8a6f0352107453889f51f06282c133818914fa2e8440a424b803e092c537431d899a0c7455183070c420174544865b15420c7c5268253094a007c53782b10f46195420c8a9303960d240d4841d09da0c548bb834d8ba2162c10243498396017454482530c06182c2cb906d0baa17cc52f8347040e09b47f0431f863a2a8c24484cd0dca20541898348863b0fb453889f5003e29bc24a805d15120acc32d8aa1035a1a3c348831f149a094c21384bb0c46186c31285010ad617540d4844f068e0d348008119062a0c742eb84f30a5e1e145058189013d109e32d91a0863f0fb451c865b15420174544801f14de0acc24a91a1099a09542b78f63062a29f418f84ec87db007c537849500ba2a24159865b1542107451c91a104aa1e7a18fc46b07d9007e00f84531471007e32a813311f6205432d8aa100ba2a245268253003e2a8c43e84270a2e44e418f841d14fa06a430186050b52162c51c87571fce22cc0ff475783921d5a28bc427149a007c55188fb102a0c54199851714f9185e2508d888a2f01745448a4d14723e643ab4427949a007c551887d00ba2a2432d8aa104a62a94213831502460d1c22e8499093a173c54d89f50bb6185c51c8d9b1525109e5528a4d003e2a8c02e8a890cb62a84129831f14fa0c6451c8f991e7a0b4c52f431f91f6205410a9286803f0174544865b1542094c47d88150d1e1a444ac861d0c4618942cb85010baa0d1c1a683150116257c552865506320c7c07a91a114fa06a49438427040e145c666850b003d257e32d8aa100ba2a2425784ed083a46840d449598cb6468426048fb80de1afa459c1d521ce297a43ec65b144521961ec8f348eaf32fc52f470f886629c2361cafd2151196e32a8637882a0442317c4cd194113866cd81cb23f9114e02e8a8905961d1a1f6c30506933d9c32a432d88a63dc2125c05d1512080e15a874683770c148c1412382460174144833a8247048c101810d0ca9048e1018aa50246092c551832d032e06ec55288fb13e90cb6552820302462a6c1258aa307b22a4c1ad88b314720ea427386330c72176c2ea90cd1b36256452684151472122402e8a890e8e0b2c7d5881506261382125ca39153601745448d7700ba2a2425c83df0362205404c874682470ea4220805d15121a3c348837b07ae28e455182c920e218942ea862f1f6e048c125834910ca367a101ca6f04062a4c1968aa31542017486d8a88865b2a8402e8a89154a0cb454d90ab084618dc28088b321ee28e2196c4a907aa0cb414a84c6865b0d841ea843b1595080e5508203078622ca101ca6f1542080c52f8a3900ba2a2412a826b0ade2a8c169874705960d1c2e8858b040a072c3148a4c840701744af8a8880bb28e4101832d13ea1b0c02e8ab515450cb6459820300ba2a8c244870f065a2a8432d8a6f18f20cc4552849d10fa108c54d83d50eae0c2c1f6475795261d1c02e8aa305aa080c40a8a4d03962e043ab8a5e97030c2464e465b8406205402e8aa30e1e0c543a3865b14be2d561848aa985ae0a1a43ec70f062a0cb455084e30c6e1404554805d154612247bd844d04a2049c5268959083621f2554c32d144720ec55048fb833e282a101c32d154222cc02e8aa314720f3c1868357054e0b5c16a874714be29bc02488fb04062aa44fa8ab5144604ac2274ab582ce06fa554c03f1c42131471a48fb865a2a8451c8251201629320ddc1bb1446066c50541bb82ce06ea306c4230c1a42aa474c1391f2101de82e84ba80bb1afc387831511f62a941978a7d066229bc1338495065a468425e861d0b7e0bb402e807714be0c2403f40778e1e23ec552832f14fa0cc45378267092a0c5415684bf0c3a16a42df8f9305da01dc40a830d11d1260e80d84bc91f70cb4550919f11f523f6186835691f71c3c18a90a5032e282c0cd81bd144523a613290f905d921f61858d0109b9080e30185a91ee62934302858b040a080c0e681d71526462c54d486b807e0abc6c94867806a35ba431c30d06a120ee3d18a3887db0fb440a819509ba106c4ac47a786b64842387c32d15420d4c184830d06160c04526870f0f4e094451c47a794fa205452f8747006a37c46f582e700d236723d1c3cf11651e7e85790dc8f0b29bc0cb8f910272282a3abc035058a))) (q (q (ReplayFast.packedGroup 6 0x4741188405085b061400f4407823a08c42fc8405964a2c8458c8b1d164e0f6c1fac3c3118d0f6e0e7820b0c1247b47b5423199ae08c414d42e98416073c1ed4231823a0ba4607811d04620ba42fc81851282073c2568fdd003d0f6e3048c311ed50ba65928b21163a2c9c594820b039e09941df8f6b23e610740bb4231927a0f6c17483f5039e08c46008c21184a3074105832d14163dac5f990df07fb10742b94231839e08c4601853717f908c60e7823104ca0ff460d8c1f0c1247cc15f8315054e0624603886310b10ff613281cf085a01b472442318a4a060c5c581831726082c11843f597f6304c60b8c151822082c2a190c885d32c945908b1d164e2c8c10581cf0463107c7b5411d80da04720bcd15921a905de58c89bd055a15cc58d411d823a136c1748cd7053605dc66181cf080a05e46008c1d04ca0fd20bcc1771986073c0bc8bfd07562a942f085af19120a9c7b88be905aa2fe4129921a82f3330c0bc83c3046105e6132811d02ee330c20281cf080e081c1ee90a31c920a9c0bc8fe71de2169c1fe85bd238a44e2203c1cf07ba428c65382a7069e3f9c78e85ad04a6177c5528c06880b073c58e8b2716462a942f085af1fce0a9c6444177823a136c0bb82e9842620520bbccd707b624f408e840516322f745ef821317ca2f641ad849317c60624428830d17b6094c79c8e4b05d205dc286440584260f6c49e8405039e39242038c01164e309460e805f09262174279830d1815101e2038b1d18062ff424984f303122fe41868854880f073c7248265194e341402f8407085a21641868c0704a63c72216c35b1ff210b42ec4407839e101c292c1831721101e7fc81830bbe101c5cb862321c110b60bb817509f63c4424984a103462b7a203cbaf061a210a202c3db127a2fec5908c1718221014186818910ad101660a8c0504a60afc79c8e4b21c20b9c8e6862487eb10141538fe70b5a177c7fc83b1191d0e165908b29155e2c7c24b84f2823b084c08e429b963205f60c28a2c823b13341fa811d053632ec266829b19fa05f466c91df039e0e1459381871359101660e835b214642041d48add028e04e4292438599120a9c7f385ad0bbe2a945918187135108260c38183130d05fe51a82a722c61e2a08ec3f5080a32ec202817d023a33f20bec365086a101a08ec93d07b633648ef83e509be09940e78ef1194e392478c82091a0a05f40bf8f1109d6101c7928359023a15040f18f17070a10b48464d05839e2ca4591849309e60cb458f833116351016207840508de3dba66dccdb162d333e0c18b8a87ff33bc58c43f5899a0ffc66784891f1e0fd426e4ccf87fe333c0754cfd963a268e0c389a299ef12b4850442da2ce10b266ccaa31641333e207881507b624f466c8ccf162d336e0c18b8499b3103c40a83db127a33642078cdb199e2c62677c183170d336e20784cd039e42d266cc3db127a2c84667cf6f199e05d46864b8f83062e3a66bcb17199706145154cc3964217e60c28a3487ff17e41ff4cbb933a06445154ca79e463c641738e4887ff13343108f6f08de0ffc2758435127a0f6c68a8ccf1a3a344c1738bfb179e2f6217ec3050422019417e4c9d97ca48fc60b4c9786060b5c64ac32f06a1324e182860e9923073c5c34c8f846223da16ec2dd095e0a9602382a4991b0c0419782a706a1322e21a908499130f748514c6da1ba0f2c8d24c4786be33f2620c595035230c618a91c898330b1c01a89b497af12341848f6e97970ec47fc4bc9855e3dc2031c30319ed00c60188062978708ec0ec406385c6018a5c0c41919412cae18b85948523099c1484afd86b6472a565c41f08952a961ad83ab06d51fe63fc914b12a91fee3fd819312b52a8e0c389a68017072c0054aa19d0a13147454a5f8792297a511c311050d21b6511844a84eb09d4436407595423562038c07100ea01cc6d44071800201c46b04aa19aa601e40388d4e953706144b94941928249148618c1507a224ca4a0ca9b184a44f44a04a9ba182430c1e188f881ef03dc6b24a9383de3caa544cf211e6207ac79f4a7d830a28ba047ce2d1c6a35346fc8d951c72023c7194a6f847e111c12e4a5f8b1a08021f5c4bd0c3a17bc4c180f707d529360c48185103128e60638cbb194d288e10e83e894170eb42498cd889cb3d3c7a984e482cb01240b247ef832606443f742a184de0a82380c0c50e0200e43a447fd9ac620fc0c387fc93eb36c4000461580fa020c183806c8bf718542fd42418482343c77449b5839e44a40a3495f875e0d6c6cd495989620cbc27849278422000a47dc92711f647bc52c49278e6e1d0415e873a91f70b2c1608a2c91cf0b4c71f48b387823b9a43ec253089d21be8b78b2a90770afc7c94815886a32e23d6c7ad146e0f4445847dd840e33b23e8c85907761f723d6c3bb24f1026e04d8d0510de00cc53247a38f460f1c1e88b8e8f4745d447340a981521e8401c873e8f1f1e3c3d187328f1f00cc01a89fe8e071c0c3c780350066298a381c7ad0e0600e43a5408d811a1f42222c815140d110e2218e5d088a39d2221c4490886398a40ac183143d1e8e3d18831006e1bb23d1c03900661d7a3cfcbc303162a523c2c4310c251b6e36d8185032620f23abc7570eff28040c4880a8eaf064c0c2883280870c5c127804281cf0f2c073474784aa) (ReplayFast.packedGroup 6 0x2e1c5c28b8d10964864196420983760fd408e800d227210742038489099a060c1048189170e2e145c68843039e0c1c26e840f17260d7490c836b20be06a2203c30108060a9c16a8489030608247b78b87170a2e2420781cf04c62e4c90c9168880b106c7b743f587ea0ffe08e81c70c9a089a1fac3f502fa04721fac3ff07ea2f546128c9d181a094c1f189411e390fd61ff8155023a0fd45e98c0b21be25041c243f587ea061433943f5830a0fd21ffc155001a100c15383ff17a630940b1894107bd100e1808c9487ff00340aa811d030a062451e8301065e0fd415382ad193e218c42943f5945605e61df817887d3060c5ca41bb971e04720aac5f9023b0034266811d02aa06ec0aa811d0cea231c0068b1916422c5c1f489fb01660fd41d483b121462c8c219861305b50fd61f48b1f039e231c1b885d90bc217242d7922716360ccc83a83f5155d0ff6231814687eb44e4843841d0f4e2c8a1f4c32f060218b464a908708620a9c16a8b23164a2c6c13191f30762231a0aac11d16322c8400684cd164e055458b830513f60f9c0c8896e87cf106c310415587ea055458f832d05821d6a196c1cf1a06173c301859523da06a20aac1cf065e0c041228c9516360a9c1318f710b5a177c5528b23235a231c59283c323e5047608e815485bb187409e861082ab003459081550cea2ca458c8b1707ce2c640e78b29065e0c04843907516460cb458d82dd193d0f9e58f89bd070a0f1c4634385839e13cc22e845f209e0daa0aac11d02a90ba60d181bc82ab0ba45948b2702aa2c64590800d162e073c1c29075065e0ccc58f89bd05b2094c78d438596522c841c28aaf092e32341efd15919510df6163817885e302cc1d88ee485df081c32a42eda4e6020410382f085d33f9457f429b86263f020ecc22703b109a60c288a2848b0b5464f4231830a2792113c187030a25220ecc96f032227ea0e3c185222505fe0c989fa82ab2c841df8b26801b003408e8189030a061c00689490c9a201208ec9fb0322064c4b7864d1059003666b829b001a04740aa8245042e05fc2bc81c703b22ffc1ae88ed039e2b4c1138bfd076203047fc85d9019e1724764921107ce03cc75841d9839e0f6c0ec857915b5076613281d91836076c20a8187135505fe5fd8b21182609941058269062a0bac2e085ab02fe0d7c1188f5d1d0e2b5a0bfcc1102fe1452134d08720ea304456b823186be08c2122c43102ee45ac075415599b605541ff4231827212842f68c9b0be247520aac00d023a0554905422783b610544d1415582aa071c66783db1fb107661ad8139094211a42958540838f2c741ed8b2482ab073c218815508aa0ea40bb81c7044e07646074227839e3fe41b888f3016628da0ecc26522720c542ec85e10b7a16bc17681851fce017c07588050d1e23ea0e3cb1d164609947fc85e10b5e09f44fd80370eb505de1098402801b003466b4155886603be2048456801b04740bb83fd046200342198a7102aa085c0778bff17b2300c5e78ad306ba04e424b81c7075233ec4d141c789e615045fc826324822fa2077c43301de061c8b5899e81df421c18a843304ca03bc611820b080e0bac1d485c319f617ac2a140ef84ca073c8438315086629c40e383a9078e33ec07788f504160d741758eef0b82038c4b18139092e17b20e3c43314e212b41748adb092e13cc6049241188645ac8fb89ab016223d2006c231001a2f646018bcf17fa0d6c1d68493065a13cc5f48bf9066241dc42a8c190f0d003611883df06fa2f945ef83ad092600340c38405133d00365f0835d04161adc35c81ad083a14949238217038e17c42fa85dd0bd2166c7fd8389071602941f4826704d200342c381d91786091411382ef00be21442a681bd0a3a3bfa1f4c50d1eb90df613283e91846307c1ae8407075214a420e837d14e233ec56f89af02723344818452986ba082c7ae9247062a17c483a8adf027212842f6440786ba09940e7907905d2176424784b109f604e456f43e987de09940e784070a4a47cc174841d055a12c425783e917dd101e0e78c1b06b6124c196854109e62fc409c8c0902422b6a1efc3df08a90fbe1e383ad11e50fa60e7835b09260cb42a084f302722b542b98ad084632fec5ee8c1704ca101c609820b07d23044219908714e208c418a8ad705d6170430f901f075233ec55143e98416099460b835f09260fa420e8a7104622b5c09c85610a5218742f583ef01c6269c25d83a919f50fa61058f5d07d20c542f890750bda04e456b440782aa10c40c389a7080b0f7c67d43fd82ee333c0bb811d080a101c677826507fa421c18a81831726082c30482eb0752170c91985eb082a40c44c34543a06226ba1fec1cf03062e5c5c98b9114160eb45d78ba507fa14961058f6a880f05dc677811d02aa10140e7811d0862101c5cb8b9109260cb41d68b8909e615cc5c64407830605da202cb8f02ed08c660b8cb5055a30142b98bec82ef04745908b19163a2ca40e782650cea08c4592820b080a2c8c219908702ee0c547f38f8b05d510160e7832d075a2c6c25782e884632c64218839702ee18c4557411d99ae04741188405080e303a286c5ed062a04e483a8ace880f08c4203850d07b604740be840487b7082c0e7826507b60ea485182a71fce16b42d385eb0b7a491c8f682ea8a1b)) (q (ReplayFast.packedGroup 6 0x139452946ef8dde25060c781830dd91bbe37781890eb11dce16787728f6f0b3c15b87b692773f7c2f486228f2707340e587928f5f0b0c16787ae8ee70adc3b9493985920b3c8d84911830e0644506490f921e25340c389fe921f064454d44e789ce26548b2490596ee0eb45b848f7883a48b247aca6b03162eca479cba914b523c64788b11144923c60c1899691df2ef40c58a848a0f141c5858185143d23b621086e4917b12b4197839489cb1084272489186620d5242ac85514f114be29787eb030e200242ec1930fbd215618a8e3c90930afc1568a688cab19548a0884890a72a1415f8a5a909b442c51047e5830a062c58647d1830a062c58547ad90aa1f4c0c887d48e0b31644c246b79122281c0c3895487a725b435483d3128d14be0ca81891289071e3f288530fca1eb429787e509721adc18881c68d6f1c143f287ad0fca214c29786b709722174330c84d036114be3f288530a5e1f9433088bd0f5a1f4448848bd8fca12e418681c791e2071a3e8c7e50972217447883070fa227241dd87e5117a23d4476835f19bd1f460c28b228e0b1f943e846618a5e1f94477452f8fca214c3f284b90a5e198418688f110b914be38287e511e624443f284b910ba122c0d884cd1956365c18383b907a214bc49c890523862492479c7e50cc11ade3f283d107721ada478ccab036123be3d687d183261f4245ec07f117a0eec56c48d588363292433c8671169231e0c28abc916b256c0c38a0c8fcb1f9442e486f86622bea3fdc7fb10de065440b48a1897231823edc8a103261f6a1f9c3a907e5217642e84b904922502451c3c50bf122460c2819112f52176448885d078e336242ec85d114522461e883c5109722440c888ae8fc722bc0c987e28f471e8c45a41658962068c0b2407f80fe212c45ac9cd10a521be0c887fa90cf0644826485d8322221a42cc185119514fe29f88b490a7214c25c90c511ee0eec60e485387a20f2c1dc893a909701fc3f2c3610752406438247a387524702382c2f707a20762378ca190306280235bc1930fc919861e883b911aa06243f2452f87a20ee449545078306062c50344e7831645921f7c30109b909261d4810c80ff01fc0e3c52f07de14bc0e388f080ff1bc403f84130cc101fe378807f049223f41d4885c84930ea437887a30e1e01fc08682a7049212447cf88590c3641dc7a883151fc6139a03fc3a90de21e8c086807f0e1e141c124849103b20f441e2890f0e2e1adc45742f785ee06140c888828a0f01fc3d186f10e1e0ea4425831508b2107412487050a0d212e1d486f11096085442982ffa50e019417f485387521bc43d1884b042a043403f870f09721b5c1248f9f0c3a16a40ec885910a6098493742f7913e061c43f42df83f622aa03fc3a90de2043416f8309050a219c42c82f700fd219e1d486f1021a41dc42c42df85be288c42c42df89720b7c1358da710b12176086885983b20f143fc485583120654441484b8812412a3e6ccaf003d1e8e3d181831095092612483d10f99212e0c5884a90a70f441e2845104f2243a3e6c3c5126d1c1625c88530f9a0f1c382485387a20f14161890e84ef0b1c13b484f89220c647bb484b93f60f145034843859e2fda2e3c5c7055a0aec3d74815902a318c16687ba902b0acc91e47b9840e196a0b1c16318d11e1e3c38c5f05761f223c3c2cd05661ee2378c4b912811b0e54c86b9830a2dd235bc18521e62d5a32ac18f0326287a318cac103162792316c2c710cd1846209845a8bf319d400681ab835606f22fac2a711f913fe01f84fe8bdb0a9c51145e98842042a176c31305d90cae2f48ac10bd20cac57f45e990de06648b78ae08b7b105481441bb856606ea2c3c4132465071e1dd8c1082ff10cc309417781d605da006c00d031205fa006c00d038e20b22b0c4db022115760718cc68a871d6c0c287368a5709ac6d34529837a143674081be801b15640064503982e1e2c15d8bec89fb0aec5e64407887244e2134c269118d100e15286f087ff2b9c281855c87eb00fc71543f3882a48ca1f4d0e517950dae2f785e68683106c85d42a5807200d439b4227839e1e020ddc3170d8505f683388430326284a006c00d0549055651b819310b104760e7884e801b04740be84cd0376089c006830719f20474912820901de0b640aa8187099a48941a0899d1356268413182a905b648148f94341899a48944d288ef17a230245f580b120421e242f085af17910b66199836a844f0ffc11382a5838e0472118c1e1074d089e33a81bb001a089c2578333210e41d41524227823a089c00681bb023a082436b82d9060e10547b78d11030a13f2077c43101dd082619790768387070c22541bb83760fd400684cd060a0f9c113811c837704740be820903760fd408e800d06820ccc2fc81bf02ce08c42c082db009a09a466581cf07d238ac3c6803f17e50d061fa8341023a00341b581c687d30f0c0c2832d14650dae89c84cd060e0dac7d3434182aa06ec1fa8209023a41d489c858105b601348518c8907220d040e78cca868338ac78d8f1f1e2a0d0494a436b8c420fcc10a420983760fd408e800d065e082483b818910a1082620182a70bf2332c180824514fa129419784f1032e41d488f85a70ad608c409c81851f221cda0ddc11d07d206ec1fa811d001a082419783330306) (ReplayFast.packedGroup 6 0x268c00f49e38c2a46f429749e18902369a27ec33320e9087610e82cf09f927360c589e693930a9c68349bd830a2d9a4d7c18512ed26b6205925a93571fbc04b49a99296061c4fe49a792a2061c50149a394c23ecc53249a194b2291c51981c9167900460088952932f43cc37649938e66261e0c486e8903b064c0c2881c92eb1ffc0c489e092c706143ec47e183261f824a2c251236628ca3f7c4b919e514be3f7852e920b241440349419282064c0c886e692831c6c0ca86e8920b06540c9894a91d7084c2a947af8f5e2f9c163879091c30b0c7f34077892a01da1c7c38f213114c618284cd0a6108c61b2823091bf032c70648cb8b9e180c62047a78c2e1e9c0cb841d196522f64bc8971165625d2438c8cb11a213cc464457d827232f20a5c4970272052a1b5d06106d615f2195c32b059a0aec43848b384ce488a42bc1cd23fd21561379114909344ac13e4845807e31123cdc1c90f3507d60eb81f490071e2464e47db85ae3d923c0cd5119060002386c7990f01189e4fa8dae8a0712e43868502865f2db448241998272066431342fd865e0bf23c5c40d21750e261878400823b214408e8856844f1e0c113878a833b0e240cf819d16010e26558819b158507d61ad83891fea0db20f8c80303ea1f6c78e81f11e2d200e5448a931e3607cc78a47db83ee07b479647898f12315c0e481cd18751e260e581cd1855183e7a387888803133c30743ef89a20fba084c393080103ce0848111081e03ca3e6cf031dba034c75447c99c5a07ac718479d84ca44da3c6c0c10df9088611088eb1bb91e266128bd504a63032020c42f00811e063c6878104a61e223ccc79d0f9209443cc479d849e09543ce47b59da63b340f58eda8f4b418c81f4585884216123cfc5c90b4d1e561278c3c8efb01ec115477b839a47d4363475184a21d423bcc8b318622f1a3a8c1c9006a0814755827e8e2b452425e433d867a454a386c2cf056e1ed2116c5ef045a491a37cc00d147d1bbe5ce81cf174d1b865598ab715720e14558467588c609f21fec3fd1ed9039612981a9208a1654227900102320392330c2ad07bd18c616183de8bdb072c6484563830a2c02272d103143511e620c8b4e889b099c8a242b3909229541598a588523108482b423386ba464c27d420986ba15020a0c141207d05f618b8232812f025c148877a812f025c0be8208812f025c0be82cf0c6105f60be83d286571be415986f4843b1e5415b878082fb05f410e86ee82fb025c167817d043b025c14885ed0f4a062c10e42e1a36a1d02148c097059e19d210ecc39012e0b1c50b8097059a0b3c25c8497038e123410e8419171a409c33084bd092e186c7a88b9506563ef45cc421d812e0b3c2fc4097812e1f32104c75103161cc2101c479128a278a04bc0970406062c0c189e08407025c4f181851559063e0c6856281cb022c670409787a6264c04b84190972425204bc507012e071c0728497097618742ed8845227617e204bc1c701ca264c04b8941092e12ec30e85db05c1025e04b81c701ca264c101818b208e12e40b7818f0dc2202a101d047097205bc370898681cb080c07280971326087438a812b0522062c1e9896324e6082410c4291838e039424b84bb0c46140410e844d083a080c04b89930c3a16fc0c58963149215cc83b820910aa23d210ec20313261e7a101c1c7092e12ec30e85db207e039404b89930c4614042f285ef040602c40c5870d0ef204ac2728ffd0afa113420e83d3132a238424b81c7043a15cc53283df14a508760e38497097618742ed90791326186c2d984b902de1bc401f821d07be0a4210eca6514ba290445e821d042e013470f4779897618742f7895b13462982386c0e50316071c24b84bb0c3a176c3be87790e1a1ce23bec1c7092e12ec30e85ef132a0f4a3bcc203038e125c25d86230bca264c04b80e50c3a176c81f80b103161de42be90470c3616cc2fc924b05230a445254779892e12ec30e85db0bde256c4ca8a4f0e1b492c2fc420381ca025c0e389a704061c343be83d28e1b125c0c588de8407125c25d861b0ad6062c82388a90406227a370c03f07c6013471242e18ef21c3204bc4b9038e05bc4c982e1012e125c25d861d0bb61b844a087788dc3071c4c982e10fb612e40b7818b0dc226a204bc09713511f6e25c8497097618742ed816f132e1f6c1ae8803134202644d4c3e31ccd0b864c984b902de071c1f18f0f0ab20b824d3c18b0e11268e1ef8995149d1df624b84bb0c3a17bc0c58995115d1de63bc877d213e1cd24d0cbbf177a427c50e49938c6e0f4a4a3c19315f1238639d83df0e71237e45383df114903960e38507092e12ec30e85db128e17bc1ae84d3092e0d7446f80e5249a285246fc8e12496237a4a3c993207e2216442909d0162251a0d0c1a108951eae12a89b08e031c0406287aa933f09545654997a00e287a201c2a5080620124cac35d09a5261e50c8193108d2616266824a92f7104c22b4385857e0e12306c4d11925114e24c860c82b70f14229404f82b6013a26ac4d5010502de08a80b68c1b0f0c30648618116326208dc23b10c102ae08d80aa92db127c623496183061cca4a2c19112c1134e269924924e50a468d58945148622f483b803f148a0c5414846e1831e1b844074963953227c454a84e5143d25165278a1513ce))))) (q (q (q (ReplayFast.packedGroup 6 0x264a13bc27724a1089e3c9822680232d7c0084389891a0e2218fc49b063d06d6037878e810b02140da43c782220eee26d8082815b02b40e1c2e90fdd06861988c8a82af070c36040bb8326258a056c0bb02ae02b41df83c7049214fa056c9e30176055c05682490a720f347f64157815a278c0d0815707761ae493d80b3030a279c5b5835d215a0b343b843bb834202b493d8461015a0eec0ab81a1016606144f3877106ba42b482382bb16a5118625b83bb034202b45828185168a073c2fa842682af06841dd80ad02ae02ec25b8897160a06145b583851689055e1dd81a1015a02ec0b984b724ba18dc2918185167223745a280b302f20ab40ab8460896f0684056842f8326061442043bb834202b44f186b8834302b405d80f5035a278c7ef861d0bb60eec444842f115e12dc279865903423f7c31185010cae094c8ab81851446018c153884f16b1196632c84f39fbe18742ed89bd030a234484f8b64896f3fb425b8fdf0c4614040c284f28cb32cd47ef86250baa188c2c6861d0b2e176c0ef8185164d12de0c28b30885f22247ef861d0bb602b405d89e30cfe123425b81850cb21f9c05987d9085d1f9e46b8fb311b11f662ed903f06e2072c592467f91123f7c30e85db015a02ec07a81ad0cfe22bc3ec83fd03411f663ec89131f6624523ecc185016640fc59f46d3830a232233fc889015a278c45781850cb32dc47d98b6e8caf3f7c30e849107fa06144388fc3167d10960c28b2c87770eec05689e303863f7c31285d50c46163430e85970bb6064c0c286cf105e077c41643bb9fbe18742ed80ad017603d40d689e311120eec24684b7038610940d0c1a1085f0614059903f166506867ef861b1ea2188c28084911212241c32c86571f7a479491d8421034110967ef86230a0218742f78491032610942178fb50fcd10be2ed80b3213e0dc40e5885a884b12443f48fc310f10ff62ed83fc8777070c1dd8185032620ba1ddcfdf0c3a176c0c981850db61b2c3ec8181039e284a1d6c1930da5070e0c28193107102b605680bb13c62a6445c8a53078e070c547874d059a130430e85db08fe007c9258a3e83870eb405689e3153222e41e38a530776007c3a6837d14ca070c24a8a7505a223f20e1c3c703850eee1d680ad13c62a6452988b9078e02ec267840f194229940e7874d058e109a1d6c0ad01b7036c40d41c3a046072c51f4173891a12da06dc189142102b606d80bb13c612e405683a9038e0eb41e3900919f610bc45840ad81b602ec07a8fdf0c3a188c2ed85ef0a02222444988af003e41e4056827302e622945238a4f2476108418c90f70386491a0b9cfdf0c3a176c83c85ef06ba188c2808886815b3f7c30e85db207e186c7a886230a0217bc24883bb114a19fc5238a4f015a109491d83991f7a479404a81730a9d22be23f80ba912f12341888d0a9127222405d80db1fbe18742ed88971126123425b801f24963ecc51d4897817622245278fb301cd224e7ef861d0bb611fc00f8a9d1345222631b80ba910f492c0878a3a90db44cc085485394120624409484ba2663de21ddca9d0776455c52c43bb95160e14530410f884221b206dc0bb13c6036c1d484b9115e40241dd810f19f62d7454840db8176278c7ef86230a02292406d8853150a11fc00f91571095214e24689e3096e007c7d9884b8c6e2a5206dc9e314923f7c311858d14b6036c5428853146a151e0e4927c81b7036c4f18a4914b63f7c31185010c3a165c31b8a951f66007c207925d08de28d40e4879089e72d848ab8b6e896f133c2078fc481cf11fc00f40db93c61b0205dc70514321fbc25b80bb05ee278c29780db00fe06447ef86250baa18742ed8185016640fc0318da7144609ac15380e712ee22f44c040e7862212340a9897e81b70644700830900fe06442468fdf0c3a176c24880e70e0e12e4443895f03963e9492582cf11260d6444a84b502a6036c44b40e783223f7c30e85db030a02cc1b881cb12dd02ee25b848d0fde01fc7ef86230a8e18742ed8a1913c613cc2978311017622940589041003e054c91c8a4e81770bdc29783110175036e1f1825118da23dc07340bb891a01fc7ef861d0bb612440589041219a38747ad801f06b2054c03f84b9146e28ec1f184b5024e346405d80da89e701fc7ef86250baa188c2c6861d0b2e176c4a584f312a625240efc95f03bd13ce4a5848d00fe3f7c311858d0c3a176c184871b12920b3c0e5924b003e08140a9825112b512de3f7807f1fbe187450c89e3096e0644444807f03223f7c30e85db030a02cc1b88973039e25c225bc07f1fbe18742ed8491143a12dc42588a509e6229a425c07f1fbe18740c385db20b227fc0e789a8896f287403f8fdf0c3a12dc4254a1d80fe12444a5894d07be0b1c38d4a1993c61ada445c42320ad07fe0c881871421077e1649177049e072c9258319063608940ef81fe896f02c425b44f389e6073c13a837090973f7c30e87ad109622240c888a7114a17d48ac48898bb6222443f888b07fb073c1fe4a1388c63db225bc5db03220dc425b9201148112de70e84b694171c940ca8af8940f13345c04843830a1eee0c18a148f23415c8f886f7883a39fa195d1a303260caa054c0a905760adc3c840a990861eea04ec27f1fce027405486f6940306144f8c1910e3d279e5be801e9347) (q (ReplayFast.packedGroup 6 0x142c011402f80263afc11d8223010a3adc11f802f0672091c19f828904ae3d8406340859caa3acc00a86190a12008a017cebf0446070411f82e3005e391417c8ebd0ca209042c982890af6024c48d81d2805f3afc1118e55010a00bc6e040939caa3afc11d823f06760cfc12b859f0a1601b68598dc0805749ac007cebf1d86003c1a18e54801f3b0c0078ebb1ad6395400a80131d7e08f411f802b10c2096a015c02b1d7e08f475981131d5e024c2cf85910a1607a475e81c5043e090c1068e4505c601b2049c23f1d7e095c10d821f1cfa3af2015cec71d6600540098ebf047e046422382391ca9003e6b58ec301263af475f823d001e144c2d2802b1d65003e761800f01263af4759811902263b1c75781e99cfa086c01140939d7e08f4049859f0a163acc75f8d6b043e008a049c23f1d7e095c10f8d6a801f003c6b5402b847e3afc12b821b042608fc75f8ceb04ba29bc2fe84411d8e3b141c883f903d2215421e400f9d7e3b0c11e823f002a00ac702800f0126175c12dc59d04ae088c75c402b9caa00ac14481e08117040c73d402b9d86022c00a8ebf047a08fc14c85d70056167417182570436087c12d4299847e1aec35e829906a908fe75f823f1d8207dc75c4521801e381211fcebf047e3b140fc8eb884b7084c75e423f92523394763823f1d7100b603c8521005908fe4978ec31d7e08fc7598d6b1caa111c11180230686096a497d26b12533afc75d81eb1d71008e0118e7a92370da4006490389164622476c21124e51f7e2628efa8e231f7c45380330e2111ee23d8c7a90a3095488647e387b206c23c1c26523f5187e30f8b7885830264160467586de16bc33a461f830a2a7a2e8c7e31252246c3c189331252246c42885cf0ba217342df861f1ea223b437291dd12621074497840f1972081c7a58923060e49d4854893490a324cc494891b0636402c48185950f070ad438b44038802007a152c403100a0a94516440388062144019878292a70ae47d1455b8636156c37247c992a6255c3e48e3492af07bc0f98e2892a738c471781f91c4d0aa615782a90e8121c613388709293124c57e91228e0f0b3c37c46278e0e189a489c2e3066d226644c89131ae245fc4ae4915838e3d52489c9351ae2277243cc553003d0b0616088788c2f067c30b49098786479a483c36503c244820c0c465030108c6065823091ef28bc0c28b1a8f9f1f3c10948e1832a1c6a3e7c41109162c3c086852e8e171c2c0c287088da3236c45b411588221b42061c11501a6030a05bc0a5016e034c3e744f589ea4a0a46ec18d0eb1236646c841506221234627828491b3236405683d291b3104c8bd48bd879e46ea17ec30b08260bf422b48b3957e06144fb48af8c3a186c2df8f510cc1225e1c881e68f1b1e3470a8e171a92157c709478d80aa39746ad8e590abe396a375c78d0dd522560d292289127030401f8d8c8f571eac127825113ad1eae3d589b6911301fc7aa48879bb237540f58dd6910b125488b4443888639cc73c84471cc11e061af8fa880e31e044b581eb00e239040388d551b3907b63c08d5703da25aa43dc4d1060a0f9a43ccd091f2e3e4a0bdc31b02f5216e244885a90e30c5c7ae485b899a365a2ddc3b5111505ee24d915d02f616ea3c7c3b50f1d213e18d884d868e3f4c855482188462082084c36501d604223f4c7e9003d1f2e05987ca907f45e44ab482f83ae1b1c52f85ac85bf007c059882e83f70b7c0fd80b112a120be00f80b511291c1e00089f502063732170c2e10e0e02cc38d482d85ae3e8240ec2c51e65204e1d787e883eb0ebc0fa43ed83960fb44af477f839a1dfa234c2ab08d11fa613182ab226d1f9e5268a0f032620fa3f2c54512ba061c5074545832215123c7c78f133d1f66103910c88d3098c24f84688f2b0af424c81d706363b3a3c7d1d312d91dfe12a925e8c1f183c63e879518490b8605a921c859b0b8416691ae8def068c4ac46c986d2221222ec45d1fe51b060e681cb173519fe210822c8c5b04cc316404186ca010232cc7e5109918b63f783d28bd310847de822d0c65039631285d50c46140430e859719aa03920a5c14b078a10be1b485f881c7200407187ea829711840a5830f091a17a4297841b1ede10bc06d42fd883a08b20a5c2fd029617a41b4881d0d9610bc24b862c85fb052c1b486590d92125c17e862d996200320a5c5e908c214bc20d814b091a0c3c7b7862d10f6007a316c6c10297052c35f862d092e1962316c62d08c20da425e861d0b523dfc0c981850cfe0032316c5e9085d183620d8f7c8297007c17e814b06d21b3c36482bf084e073400642fd8bd2036a0a5c4610bd2036c43782fd0cb21b2424b84bd0c3a1dfc13189930c5a00fc400860d0296065c67b46c187121182306c8010ffe2034409880b027222ca2f4c60d0a5e3f7c3118461083617a436d8fdf0c1a14bc230841b10da188a35cc1851079183630686be87d7124421083ea8cc33de437b90648c1b1184267840d194a18341b486610bf119fe41a8539106119867ef861d0cc20614364827720d919862488661032606d436489931eea280a330c491100220d44cb88308cb320744ba460d8c1a11c432bc46f0beb083c678841d18a514e60e688e08a47125433044f3839e09f225bc0d3130511860568688879b0c5464543ad875a) (ReplayFast.packedGroup 6 0x145439c81b705aa1cf461c87371e6a1c2402083c90fd106de3a1873713261d040db92690e7d06de044874b09a20c1c67c808a83431d0c39b873b039e257c2f0859b0b5e17540d0874111f644940db91771fce081c3748315250e1cfa0d0c74301121d2c39b895f0bb215ac16a870912c21cd47d087310c2e1cca09cc2d7208e04e43a2814787aa38ea09cc73d09361cdc1848821062a0d42087c2a705a60c7c39e40a181121d2c049c0931871022661c80890e9218dc0454089814226ac044871b021e0ba43a6410f8142007c1ae81c709223f7c49d90230c3a188c20d85ef0a02043c39c40a1811630e43f7807f05d21d34050841d139d0286050916b0e9102863f7807f01421d3490a8a710e8a107438484931faa12dc4a440a1827202841df808b1fbe103c30e86230c4a176c2cb858d0baa1ccc4c981470e7e23b439c81df0e6d051e7ef861b1ea218742df83191ef242ac852841d0e8a05d43ee8cb882731fbc61c40a18e8204e4050873f028e1d3437b8c38828f1d0461c81390116103c050873f0602133c1df80ad09ba3d5c32b4139877e007c61c81390e9a022c49d841b015904e61748c3881430efc07c80a10c3a448c25e8fdf0e8a12543a681a10e7903e60568c388143133c2d4840d0e6606243748ca10e7614e439b40938e6e0da424480f90e8a024c38483c9014204e439c830f080a1c6c09381470e82095422786030bb6410400f829b0a5d051e1878aa881f30da41d7814706d20ebc05084a50912133407c871b03b623543a087790e7503e61b483af0142129407a81c50e821de439d927701f2007a0e2c369075e02840e2830b0e7a127c104840d003e107c01681f48413133431041db82720d0439c40a18142051e39c813983b600b409c86370e9104e63a1825903b600b40a3873b0af21cc439b81cb0e6604e4252825f0e7a128c12e8741061205cc16b8281003e0984104425d8e6e072c8d388cb1326176c3179079081e007a0edc2590e86076c0a3873a83b71d0c39b81cb06e217642e4856b04b21ccc384808b0af21cc409c825d0e8a097c39e84a304e61d2420a81da84e71cf439b81cb06e2176c25289930c5e103c00f820904ce1cfc64b8741234e232a12fccbf1325097602e87a70e79051e139814701261d1212dc1870e35096610d80ad0e95051e1ad821b039e051c2ec873304b215dc0b385370e9509661ad873104b2128409c84fb04c6099439e873f05b2264a12cc7ef0e95095e4f18742849b12241da82510932222c41086030c160c542ed85970baa257c3a18419049a0fbc91082d510c6264a126c4190e820c6439f84791f121ba439d88fb036d091e4c9873700e71ce41e582470c46140482b841d00e5091e1e58885232e1cf413b82cd178a3f7c3a640738e7209441e5848b089e01cc39a8247003e107c14887450e9a12b42768a71062a1cc424b808b0ade10648138740848f0f2c037863d035a26b4166874101ca465a122d0750d11090e7cd801e848304d4234423f8c3e247c0eb88f88473250c44e8881016a230210fc89b126e277c0578a98805b0b84016420d87921e0a0f4c9e11db1074e0258d4a83a300d401989e8838b0c2c12241b78392093c3be927e8367156436d4131838e408a08dd265023602b2096c26d2179046e80586da814302843a441198826115c050837b087d031e187830506161cec39f87830e81028661c82e90141028e06080d1001d0286050862d0e950286209845b0e62104c0ed874509421cdc1d483d90e121d0c060835b12f61074218838b003e179c2ed822d20f60c3c39d409f8182003a049c73701261cec2ab87430142027c39e40a18e121cdc1e484a50512098c15580a10e7247cc00f8435242a08c2050c70907921224185840505c21dea04fc73b013e091443781a118f20c0439c801f07aa1cfc1ed8742813f1cdc049c74101261d0c3998187009e1c6a049c73b094a1de43a483d7086633ec045c71b0113061c3994085a2621d0a039c12b0e1101b613282ec80cb124c38a838a809f1064869403187c63a4a017c8a90162253a016c72b0e8602bc38b402b86160c3423040279dba3d041c38f2c80473b7c1c18f2e804308ec11181eb04b20082007cd6b1b823afc0078ec31caa0d0c11e823f00f23ae411192370c55003e0168e551ad600ac75c8ebf1ad6088c759802d001e008c72a8027047e18ac2848513025a169436c8ec7005e013c03282471c0a00c4722402f9d7e35ac75c862b0a1e14cc759802d001e008c72a80271d6e06dc0d98847013e01248dc8e05007e207a016c06f1d72003c0118e55004e08fc75f8eb31ad6088c315808b0a1e1444289853309f2169436c8ec70a3a3adc0d98117014604c412680490a4217fa015c07300ca3912013c089010e3adc0278e048047009c1448ebf004635ac72a8ebb052a0a747608e05068a021c0168dc0804f39540118ebb052a0a7476080551c09008e75c8d6b1d7e088c14480c70afe142c017400f9ad6395400780791b81003e6b58ebf1d72088c0158ebb00463b0472a83451d66003c11f862b0a1e144c29985a504ae097c36c802708923b1c0508ec500aa225c14e8e048057008c760802b1d7100be6b5806d1ca900ae72a8d6b1d7e088c08d85a10af607446e04023801e00ac75d8d6b1d723afc1118eb3047e00bc76386d90b3e))) (q (ReplayFast.packedGroup 6 0x72476541db80f64a3c0368a8513de004443d8a77115a09940ed83a907aa091a0edc07b251e004443d8a7704ca01b454288ad083227bc8698373150e0d6420f84a1076e076a123ca8706be107c25081db8afa037a03dc01100da2a1420c807b148e11ec652407b802201b454284191f1229dc105801100da2a1420c89ef21a62a1c1b588ac80db27bc884835d0fde2a34244807b14d2128c0ed806d048e291c0208a33128a0ae427042478022106c1878405151e037c0cf85e880db076c5348247148e29a4947801110f629dc02082a900da16d42c58a8f10b61b32036d28f002216a4036905b101d091e947835d055211b203dd1090fde2a341ae8a330782091c52389450396366c2f0859b00f6291c1698d07241229da123ca330782004443d8a7711ce28cc94788fb0f3901b62df806c841b060c06f4209898a102c84d4201a0161b320fac0ad151907a65898a3283b70f0c45641b78982076481c890e83430f0c05983712092050a0afc64d015904966ec84c51bdd037e4f180df140a3ffc32686ce81bf234450280df03b62dac0db8b69163e2d8459781cb079202cc1b88c7500221784301859b03d22d9c0af841516c60f5c22d40df83b62dac0db8b69163e2d8459781cb140a23441e480b306e217842f185db0b1e166c2a4860303d22d9c06f8b6303423e840b382a70eca41fc94782010a36075c5a340df87ae3cd458480df024a04344bc41e9917a222c148812716c62d944bc840f06ca1e420edc1b716d228140ed85790341076e3678b1f16c22cbc0e58a05156e23441e480b306e2178c2b490f50eca00dc2ac928e836f2c7c5978a0516c20f140e58939098218742ed81b706e107160998010836f02cc46841a183162c220cdc0b30bb644fa0afcb1f077a2adc0608a0524da02cc17882610eca3ee401b8033251e369c41b415d88460ecc8c84005800a189c37d83c10e0104e6210855a823346148eb410f81421bd2082d03f0f51031e0c880408143064c020408b93e20102039c18b0081017e0c2804080872804020c9e30e860076050801d0e92010c3a580890e86091c02080438086097c02f8043003a1d2439b825516aa1d0202fc74d0e7a010c00e874900e61d0c09c85570e82017c3a240738e12010c00e87490e9a022c00f80730e8a114c910815f1981022e00e87490e120f0c3a6873d0936010c210835d24ae3ea418a87b9244101ce045801d0e921c241e1874d0e7a126c03987411982469c7bd841d124e000c3ec873e80e7133c045807321d5022e0398737003a1d2438483c300861d3439c81cb0b46007c2678ca1132501ce39b801d0e921c241e1874d00e61ce40e585a30e66007c207825a80e700743a4870907860da43a6840d0836007c0168fba80bf469c427404380be1d0c044874b0e76010c39c81cf003a1d2439b8251078201cc03dc8fb243501ce02f874301121d2c3a6873b00861ce40e7801d0e9209441e085a3003e1c243998073024e1c6c347898680e71d3439d80430e72017c3a181cf003a1d2412883c10b46007c044874b211600b4347899280bf010c39c801d0e921cdc02f874d00e61d14126808a80e701cc0218739003a1d2439b825100be0f5439d81c91e3901ce00e87490e6e0f3c384405f8e961cdc021801d0e9201cc4c94043a016264a020c74b01121d0c8df8992803b1d34020801d04ae02243a580c70086017c03d404381121d2c244830b05aa010a063c73b01121d2c39b81cd0e7a493c30883d70e8a20bc384401d80821cec3a6873913c61d0c00e874503421cf439b86c7010b43944af4041810a010439c4085932602140ae847d2179024e1ec81e8810b1d2c0d880890e85010e28a810f0e89010639b874d043601043a089e306121d0c00e80890e8a1d2c24c835b12be0ebc8c785d90e7a30e42e481d7105a0e3439880c10e11010610d87370e9a093c0208743008602140d887e3063a1cf4399831f0336067c08c87348087010c8d340858e6e086c0208743049e02143a583d9063a1cf42ab855b0e8a107421487cf10f1021639b84911fb61ba447091770632041203dc0930e9a021403d4093812604543a14085803e1d0408a8743018e021208cc8650e610416145873e818f02243a587370e821cec38483c9041a031c39f84d1230502163a187370e72007402081a10e89017e3a080430e6e0214182830f06261cfc39d86e906320734812805f0e6502160448fb10e95010e39b82a7010a1d2c2828743020a23ec4738042820b02143a582a70a2a1d1424481050616043e0a98118820b0a9c042874b0a2a1d1428287390b720682042c08904ad01ee03d873b0e7a0aa43a0873705b60a3c31280850e96022483887a30e85021614786390dca107428a87450f2a0734042407b8e761cf4154849b09be33043a0874900f61d0c39b82550ade21343a585570e8901ee3a484df19821cec3a08bc70e6d010e3a0873901121d2c26f81cb049e01043a483c104be33048d3834d0b29010639c824f039602243a58369003a1d144af83af0bc20fb42cd85d50e7a08ac65f918f0dd20c0c03d834b0e7d007626f87430e7202243a58515054e010439d920705ae1cf466087410e6e072c127855b22ee043c20e85cf032e241c2ed8597003e08ac11280432042081c39f8105003a0c0c67c871a80831d0c044874b07ae) (q (ReplayFast.packedGroup 6 0x1dc40bf831506360c643b087630952011c150417f84621d7c0ea876d020a05fc06f42318082001c118875d061e18a423e83e713e108c617c80930ee2041406f8d070ec60c6400380730eb23e843a781d50eda01040218191074a1c7c3b5840f099e32841d641d5800e075426384ab0e9e12a43b085150ed2041406f80430e1603040688ee10562150a0eac0070a2a1da4020804307b21d9c2a1870b016601cc3ac8fa10e9e03040cd80dc82f70954837906a820b001c0218489020a0a9c16b82d50ebe150c3b0826300820eb40c8830d0e3e342c3b591370599041647e83ac8127024c13980de81270eb400380930ed60a6c00380930ed605ec2189139062a11541ec87670a8604143b4875d04ae1d843c28cbf0ec63e643af417b81161db4049876b000e129426680430912103c6cb8b0f19421d743b1875f0a8609947cc81c9057a0c5413c834909d90416049876b000e155c6458767062a05ec3b681050ebe05fe5e3854282f70f5c22a4105800e024c3b58041062205ec8c7810482f7024c3b59215053104160038435094a08c2049c10501261da2082c0070086150c0ea8767020a216c38f82e10bb6180c0bd876d07ae161a082c1d50ece001c08287610a86010c3ae8cbf0ebe0f6c15e832d0ec605fc3b641d583aa001a082c007020a1d9c0eac04f01150416003810503a905ee12a8043089e049c3854105820a1db41ae80070086150c1588b131b3610742f091390247175418a9176820b001c1eb81052465024e0bd87610492048c3b1817b0ec20d7c049876d0f1e150a049c761067e001c8988093083a21c43ae417b82461d8c003817b0a860a043b683d9063a1d7c8e181d583aa1d72140c1230ec605ec2a1835f099a010c12a841f1f52082c481875c82f7001c3b3828d0eba0f6c0bd412386f60f9400384cd060e0a043b08333080e33e438f8123037e2372146c1d5000d0a0618384cd049230fc0454249800e13342448767018e1c7c6cb875d04ae150a0eac85b0115024e1ec809323b5010e00382810eda010c3b3875b08221c2c1de90d30ed1041620a808a80871c2c1e48542800f1dbc021876d0552010c3b682c10ee21dbc12482d1083a108c3b483651592001c3b1820f0159001e082876105821dc4191876f05821dc400389e30492010c3b682d108461da41b2841d020a1d8413384b50a860adc67481d50739001e3b7828f0c363d44082876105821dc43a787ef0eb2001c0d385f7009605bc70d828d03c23c1a168c9e30ece0a3c311850100861db4168871f12121c2a17cc1cb0a850b4623f824993c61d9c147861b1ea2188c280861d0bde176c021876d020a1d8416087710ede18fc3b5835d0842466481f839921b20c9c19483eb014e153a021c9e301162b243b38249051e18743b7804305a21dac176c2fd01590b46082876105821dc43b781730ebe18d40e68542808710543b38249051e186c7a881050ec20b043b8876f01be010c425876b0ec6183414582d085c3410438542d18eba148c3af42498492022a082c105059b278c3b340a181421bb2147c2c10ee23f7c3b74105875a1dbc16682c10ee201040c8871f1fbe18742ed861b09220a3c3ae83fd0ebe0c44170876b020a03e409e80df05a208ca170c76f05821dc41668fdf0c4a1754311858d0c3a165c2ed817301be077c2a1428f851e0102160c2c10edd0b661868c9e859b0f142a142c1838630e2159c07f09790aa61e58542853b04ac43e429983161d62147c1910c9a1c7a125c75d01f219743b1824b0ece11e404542818eb60f3c385424b87861c2a07cc0430ede010407c876d0842455c32e86030c021d8c7a8808b0dca11e43b0876707fa05ee65f875e81f3010c3b784df008203e43b387e3082205ec3ad831d0ebe49a41254277840e4a1a0bdc04101f205ec3b3424b9fae1d8a0bdc7610a8605ec8b8876881f3010c3b784df067e064438f84151fae1d8c18c820b0c12193c3af876904960f5c90383371a3d010e13b85ef0502010c1d6899501f10a0614783ad09720a0426f81b0851f01040c287668503010414081850ed90a0602083e5038e3f7c311850122ae06140c986ed20161d7213bc49107ca071c86b4273996e0eb212fc1930de509763888035006e1f52113c6fb03960734113885f0066290212dc30d187d096601a82c084af0ebc1f6424d877e112a123c11b154d0806165854683eb0b143a841e985aa22420edc07f1fbd07160b3851a821701b4073c18501bd01b6008806d0c6e2a2a064c3c910ad01b6008806d01cd01ee28085990bbe366c0e583590f2101b6884806d00f62a340b38577151e10844f18a8506ba07140f48a4680f7278c542806d07ca004488484b9038e07d420d893b151e29c40208707083a1304085862280db22b41f2807b151a071c4f785350c3a188c2d48501146601b494786730402291c4d090570522072420e8a8f0c260322036c07b151a27bc0368a8507ca071c245801103b6291c1878f43151e108482180de83b701b4542801100f62a344f78a330a6a188c28083e5038e10641488a8f0c5e1b3a064d28f14d20acc7b8407b802201b45428419115a434c543824700da2a1403d801103b6291c94789ef06d603041db80cf041629dc23c80410192372a123c06d150a01ec0ed8a47251e27bc1ea8a87019e28cc4a288ad0182) (ReplayFast.packedGroup 6 0xa2418980810a2e08ba0b1c72501621bea093c127026614ba093c127060a020a093d00b0066019c020806d056a0a247d0804d024e0c5c40680691aad049e6fa8e3700a239da033c66b0266402c033804b00660a247d0858101f2043c6dd842b054a075c0f28ea0821f02bc3928dd301a608b207cc515028e251c05ccdbb1d161c940938700814b0abc15a928e80cf0c3c143404b80661c2c052820900961c2c01982891f42019c01f8d931bfa01e40e9404b8096258c3ea404b8e1600cc02580a5857209a202cc3f70b62149c02c404b80660a247d0804b014a01bc7d081ad1c06352c70c854d11bd0296019870b007e019e7d088bb1139015e6c98dbb007e08e2019c03300aa22a40c288cc80ab00cc02a80bb00ae015447e80e680af01540198057197e216202bc03309aa015424481630da6498413440558066015402b88a500ce01b465f826924c2229a033c8fd00a9015e019900b00ab12a4263870b1f4209a414180550a7e097428a8637008e00040ea81e310fe040c07c40558faa0ea438582690506229c12e80cb008e0b140fa8001021e09cc6e98de1014a073405c40339f4212241198033094e145426383d500ae015402081a10506011c1c781e700da23ec03381bd0c0e414a033c26f00ce07446ab88090efe205a0f3cfa103d206aa0e8c8050df228b412c8a3083433e8425384c707aa330c02082830df6296c0ea80cb058a09cc0698dd280ab015c01984a7098e0f541198fa100aa330c0d081d5019609cc0698dd31b9e07dc6e841a1894e131c1ea82830df50156119805700aa0a0c0c880f30e4901567d080b31b7607546d1804700aa150a08ec0b3023a0dc40d085e108ce04d42d7827d159d04760c9811c82470644392405784661d5a029c3b1219500ce119803300a6015a063c75303a2208c01b87fe80a712a42638053237a18dc1ee405381d63e8402382830e4a29ec28c8053018d015e7d080cf006612a41198fa100ae078c151804704de019c091854303da1baa091c0f901a6043e6d18dbb00ab01546c5405783c636fc000821d020636b2019c233021e23dc09182331f42095c01980c103ce013406887b500ae014c6fd403393d600cc412425782463e8412b88f703ce013406880f904e603040698aef059636ea139cdc71b9207dc6e1425791ee08cc1398257101509ce47b8123077a08cc7d08193104a030409a8fb9016602bc43991bd0fed095e0f380711e520d5a091ca6d0466048a0a1c0b3039e050c2b285670bbe19d2125c0b320fd09260c28b4a84670eec2448b0f24e108c60c2804283e3079c0f8422d819e372210ecdc70002371451c8dc284133e8402341d59b6a36ec0fb8db882ff174449b41639b2e0bda098c04103261bf2091c19310e9041658a801e815302a44f185028153048c2c1919b0152041426688d5196e1182082c0a901ea160c8cd8309020a0d744d5814502fe0a9c0e3813109223f7c21091e52476187430d89150bde08cc04a81af015614ea098cfeb0576125404487c7097a3d6c13382dc815304c40828163246a02a20b1c17f020a04c40b1894f05761ca4929872e826304c40b1c1910e4104c61b4801d059e0032082c583020a1e1c46c832b020b0d7425c8583054e071c184810502c612f47ad861b046604f412341058b060c2424682a7020a3dbc20a88fd0a5d04160bf8105026212440544105854e0cf408281cb043905fe4e4858282471edc082c543057623da06ace891d6a03543e640f98f1a397c70c80511ba503668e8888e8143028407c8e5301b2395a07cc0d501a63982050ce4f1c9a035c7284073803e071c81f40438086024c3b8810500e6001c04584a7098612a425587690e9e037c3b0831b0e160304068833b1dc5022e1d6808b020a037c0498771008602843b580f902661d72050c70b01421d9c00380410166022c03982a700861224267840f05362c3c650875d0ec647dc3af40a18246041406f80a104921db400383d500e6024c3b883ad04961324104876a8143402c0504123875a1da4091875d03aa05fc3b68413000e024c3b88499020a037c244831304621d8c18c84e30c66095c3b3822d02a61daa12bc76902fe1db4124c115000d08c6091875d0ed205fc3b684131fae001a0eac1230ed205fc3b6841d12f61d72091c76902fe1db403982a7020a037c0498771000e08c4214876b0a86093c2e287670cda257c12b82070bc21d8409181d48463041406f8231049e150a118c10501be024c3b88769093201cc153855b0ec2150c118831509c63f4c8bb4231800e150c10d876902fe1db40ea82070cda1d9c1ec87ce83ab01cc00382d30ebe041406f80930ee2150c9348763250e0eb20bfc073020a037c0498771000e05fc18a831b06321d843b182d30a861d7c0ea875d0b760724301859723e209dc1d641d5820a037c049877102fe0c6c3b0854304aa0c643b1826f062a108c021830519e20bec3b582070f0105fe0498771020a037c2a1849904aa2082039c10501be024c3b8800703aa1db403987591f421d3c24e817f0ece08c42a182550492131c1ea88210ed109260ea876d020a037c003854304aa08c40498771094e12a43b4876105622132118c17f0ece001c08280df01261dc418a831b06321d843b184a904de131c14f83d503c505fe00380730eb23e8408280df0126)))) (q (q (ReplayFast.packedGroup 6 0x37a06cc5bf002e006c06c8107030a03f2083c5bf0d46061406c410180ce12e43588185048d02e630e818500da041c2df801700361a5c67680b90d0d03e6080818501f1040633481910cf103f666286a681b3005c00d80d880f701ac03d80e78fde019a06cc683198a1a1a03dc07b0322061c33c407b80d6036488d861d00f617bc669806700fe16fc2cb801700360054063840f01ce061407e862f0a5605cc35a86a501be194c66686a7025a1a8207ec1850b7e165c00b801b002a1a8c66286a7060e03f406f8ccd02021a8207ec1850036005c2df8cc50d4e019c92e8c5108e211bc35a85f507fa1a82073c61d0bde01ec66980c700ce01fc2df8017003603f43418cc50d0e043c92e8c5108e211bc34b85f50d020df4073410f8036005c2df8683198a1a1c1838597002a01b466686810203084411a40fd881e18742df8597002e006c00a862f0a5605cc34b868500da194c666868711da1a02073c067097200ea06cc669030a199a03dc61d01020364073867900f603e60c3866680f7187406c801f0b2e006c00a807b00da3334239868080f719e4245925d00f5039e30e8081030a1abc20584cf030a165c07381930c8d039e245900b24b21a8466a80de81b317bc06c86ad083a29c403c40e3830a1ad206cc067003600645fa81da817f40fc68d8cd280cf019c05f40d1806e4a3a063c42d0d5d02fe2aa867b017b060c33c40818d560614345407981021ad2035c69f030a19ea033c067196e019c03c8001054e02f403580bf020e01043228621006a0c046738686817f000415380be80d701ac2b840bf891215441f780bf0c76446432140bf806e339c0c9864a817b019c03c800105ae192434140678216019c03c80bd017e031c0c981850002034435282d30d450346000828905b6156432340c780020a9c00b801b00821a0c16986850cfa099c18b8fe90232170433b85b702ce254c346922f10a21a4a05fc55100020a9c00b801b0032331467385c30bd602fc02080350c8a031c34083130536188400f84cd19a61a5c34583f121a61a32063c001054e006c00b9069039219f205fc01b002e33142e085ab238e061432040bd8d0e0614353406780ce01e205ccb0f00f5029612e870a80cf019c88d4081830a1a5a03dc1890c8901e634a81850d65019e2448551161d017e0a589ab00a612341888d0b00521fbc0a580530c5a017c4c88969134a125c1e284bd0c46140446c89d70f56113c09580d880bf017c3f7820306d2125c033815b0bf1019e18a89ab0fde0da403385f9078a12f430e86230c4a176c2cb858d0baa077c4cd406786d200340e585371916139a02fc0290fde052c4d5805306221234316805f133a26244b289b11366125c16484bd0c4a17540a987230f56337202fc14b00a60c442468d0b1355014e21783c500a618b44d587ef005212e45d7805f00ce2e6c4c58ac5170e17b42078497078a093c29b84bf17561874311859700f608941778bac80cf18b43f78067170a0f14360842680cf0da4451838480bf1fbc25c8baf0c5a1bbc9478b8d078a109a02bc2bb007e0662012c495004a0ab47d640538306062c316806d13fa1fbc1c28f868053014c01481fe80a71aa4056805301ea14ba029c19100a603d40088057030e280c02f801f246a2364506405f86320c3c248848d02a624442b789fa80af04b4029c05301ea01fc008890f057e06da029c4b900521fbc07a818d175e266c8448f1309220f1481c84ba80531aa401487ef00fe064402991b70981014e25c87ef00fe0644029824714e2107430e86230bb617bc28091e721b2015c90a805f1faa22c202fc7ef14e210740c884b900a6091c31185010202436202bc01f246201ca029c7ef005201fc0c88a71083a0e5c00f835d236e1304856861d0bde03f2025c49d0b0901161358561050900f62128a448077017c003403381ce4422016c33305fd008643481be800318540008fa100660a2402684a7098e0ea402b80c70b02051c28a80670096043c07980f9010202e2000c033051207847d080d100ae031c01080a5009a019c025861501c600046c98def1b9237846f38045002a00f401f803b044608ec0e08ae5017a02fc27b40219f4200cc144804d018e015c033804b035a07842c0854303e2033c3da80790e1a110431b83d9005a014c7508e9b1ace01bc0104079824a36147528f011ce201e42a640c79446031a078c275005a026457c40c7818e136c14340c7822214ba02bc12f11fa00cc1448fa1009a019c02580331f4203c42538147098e0ea40878057054a031c11382b907e9015e7d080330096019c0788515028e129c26383a9021e015c28f8cc3023a27944358a2c80af00cc7d082b900ae15841ab410f8082150c087825f055637843c9879a821f010437d80b30ef6097a078c0330512078402580331f4203c4215813102aa0ae46c98357007e136c6db89f30222043a078c3570602136c0788067009600cc7d0811101a2084c07580e31126189c110896481e3150c1ab84db02223ca40388043030e1b9a071c0c70856030401f8e0d1c12381c6a2855f1c15014e6db80c708561bec06080528103250c01f81630002015c6c782af02062532033c66b024e020401982891f420134033804100da0ad4099822f0a2e355c19a87ff1efe00fc00f80f101c63842040c1270066) (q (ReplayFast.packedGroup 6 0x4140c5806117690416414817d15e1031e25881c3012e03e4063407b896201740e18097081a03e40298027095e123c07e84bf0c3a16fc0828c5b00f6041e47a817d0ca901ee258805d00a6070c03d4105888212c402e81c3012e431c25684a507c103f602e81c3006503ee1ad835f190903e623a8477041e13a4678405d894a03dc53180f900ba46f454b405d894a22dc25884ad0c3e12bc53989f700ba28f207cc4a50fc903de07b84a5237a151207bc0f7094a2dca07bc0f901ee1294256861f05e203ec131910681f7129425786dc81f3129425888b281ef129446d4027895e129436b401b9606006c07b8d748047008c0134061837633248eb806081cf2cc40c28a48818706140c88970806b010440380351481008e011838106fe3b42032c24914d9005621184df07560d6c0a280e700ca438c0ae8fd51112188c06185e50a0214f4337918d04760052054c7bb13f9004607c82b3092a004403f84c10152039c2498a6d242a1bc207cc0e700fe130400880a90566125407c92150316276207cc0110566124c24a824881cf01fc2608fdf0022171c03f8fdf0022130440a801100fe3f7c159849514ea06444e384c102e602a2008c0e700222f14022807f1fbe1c12008c0e7008a004403f84c10592039c02281d881cf01fc26080e7114203e4198807f09820a9c16c824481f301fc7ef80e7098203e416390fa81f301fc7ef8a6500fe3f7c5d880e781ce01fc4fc84c081cf01fc7ef81210f5e130200ac015023d038e8d992628127073c059814308ca119c1b790e509e5012e12a804a80bb01743cf86c680d7024c1e984df037a01ac0df40bfa4862232049c4df0c6e005a035c001098a005c0868067002e000426281670c22065c22a8c2703f601ac04980bf019b10cc7c640bfa27e02fc0e58c34812717642b580930082299c4f688e9140502fe810913f18e101ae6138067002e059c073806b039a07ec00084c508aa0a9c10b8e9d1d2e0f24082907f0e2501ae0008067002e01ac0b3907503461c3c14b80cc80d724340338a57002e309c574806b1896421c21983d7052a032c1d0409d8002132a03dcbb914f101e63ef8efc80b300fc02c4017802e29fc0c5807a802f01e400b807b031601ec071807b184e0f040bd806d039a01e490181ad11560274575801f0d1e1a2204ecc2700ce06b461c82c50bc2176c2d78603117a027442d8a4480f701e4613807b14fe31345dd8001054e14fc059907f0f8901ee03d88e300f2243403385790e1622fc0338c27094a1de40e683c11242019c00081e9009a311401f891880f7309c1e0807900ce129403d804114ae286c2bc81cd0ef200044f6806d03d201344228a6680f7309c59d80b3017e309c0598001054e019c83f807a817f45443ba407980ce02fc03c807a81bb0b5c00040bf808201e661380bf078201e407c89a7184e019c00082d700da09541698a67099a15e446a804d13da00fc06e810081f301e487f40e3825622aa03cc07901f2019c07d851b06d2038c07d851b00f202fc48c80670fb6248428d804d01fa00fc45f40fd984e095471040fb80f2309c05f83c101f603f400082d705a6013426288bf1242246401f82551c6904063a38e3481fb05a407dc07902ce03e60c588e280f32d5461380bf0782062c059807901f22edc0b482551d2103e624480f91d2200042628ea881f3309c03382550e8e0c3c202915a81cf146c169800102d101e661380bf031602cc07381c5008a0c745db807905962a82073c06706d24414071cf3502ce068c53883dd072646e206ec4c51c41036687e801e818f070c05c40c18126269a05fca7f017b06145ad40b9a20a43fa049c191135d01ee0c2809280f347a48ec898e80d703041de819b01660372033d1011505006e58180fb01fe3a1200cc8c3127e2474495803f09fe0c6c2338f3a802f2cec52b400986ca002200ac017017a005200bc18b002b019c00a89e300f2071c00b801b21e21a6a00bc06700f2071c00c8017002a01ac3f780bf03b601ec371407980d6005c00a80670fde076c1cb807881030ee4006401980d6039c00b801500d6019c0ed801b00321a5c03dc70f0171006e033801503b601fc00b89e300d61b7c38780d8803302cc033801503b601ac1748662802f04040338015018e019c03d806b002e006c00c845f092e1244249868d010219dc03f86870d2e29c483a9215083a0c54071801e8103019c24b81850d320614035808100ce01fc248845f00f6005c00d80190d6a1a9c3578a7120ea107418a80e3a3d60bca040c06709261a3424892150d6901ee033808100f6125c33b81850d3101ee033807b002a031e81e84bd079609a203dc08100ce01ec00a853f0d3a125c25e806707a2147a040c067002a076c04080c70d2d0206033807f002a01ac040921501b312f4249868c818f019c00a81db01c502e6891868c810301fc27e80a9098101ee00a806700f6076c03c806700fe005403583970e1e13f405490830d1901ee073806a802b01ac30e807b13c6040405c8015051603e200ac081223a019c3f785ef19a6031c1cb840900fe165c88d8b0f08e211bc00a80d9030a1ad42fa86a081b3019c34b85f50d01005600d801519fd02e630e80d90c3a02e404085ef19a6031a05cc48d0c3a16fc00b801b099e10240738397194602e435386b519da) (ReplayFast.packedGroup 6 0x14fc45589251e660ed42d685a90a02232c2dd8066813f0224093800121a601ac0458af5010231ca045c053002e00f412780890002016425482a7079e08142c4858d0b1e165c2e9860b044a31040d4820700ce10742118553052231c2037c01700d6014c01e824f011200041538c6f12463c241e78f1c80d7022408a806b14f2064431b89ca80d70224000801700a6072c03581fb1d1e131474e83c9017d01ae029801703960224000803d049e0a9c20a8f0908b500f601e810a80b3031c0448001007a156416d404b809600f400b808900020a9c02980410f421ef4169870b00b21efc03583c9039602cc3d98c750b9e45da02cc08900020b4c38580c7024e013400b803d00a601043aa821b054e045402c811f0f8a131403383cf0202281c0c880c0809701bc025870a80df049c3aa404b802e00f410d80890002049c029804b022a1e6402087c5079e016426281910e52106486980cb242e1f0202cc089024e027c82a87c08097005c02981c9007a022400082a7017a031c03780410f7a1efc127806b079241b4059817100ce173c0c8927f06420d1a01eccb7018d005e0448001054e049c00b82d505ae04b45718a45185230b43cb803700b1005e0638129025600f48df808900020a9c0298017021e012c53f853f04963132025c10f011200041538053009622ac52b806d04aa0322025c08900a600041538b3b0496044200bc10f0112031c14d800100a6005c2f982db0952049c029875501161f143de87c3033e012a095c129025a04ac614412da016031a095c089022a30cc5228001054e014c3cb824b11fd04a62ac80c6824f02e455a808882430eec1bb411f811204543de87b10f8a1e5c129855b0272107447587c2823b01b415e827881f70f2402940d9876a014a060c9670e5200fc4e14089817a022427240bd8306062c5014089814603ec0638089018203641898153017903660568a8081832a04056811d150203043f780110c3a17bc063899501b10226051811d01f62a0406087ef002218742f7807f018e29fc46c8a5701120df45228313132a100a08ec0a301f62a0406087ef018e02b408e831302a6465207dc441150203041b480c707c6057c05187ef00fe0da406380ad03f604742068ce301f50476008861d0bb601fc0fd903f230e01ca07dd259005226bc07d40c1821e46f406041198522014a088c185119d043e5ab818514f1041e1e78052820b028c85840fd839a014a07dc951005229e207cc1e1110d03961288052818f031c0c290e8818f20d40c98a028147031c26c848b0912123426b808302221c0c05140c789b2135c041823708c102a65c18b7f08422dea051c8991959027e1bd80a28103027c030c4c506f1014e33883c703b100e6071806c80673a3c1138db2804b00944f180390066014c0e18506806700e4030803301ca04cc4e981c3010101ee20690ec806700cc0e1864d07a500ce0e1805d00f6070c01c8033057e003400886250baa188c280807f0386310447840818216141c03f8f87070a0172030c1c307a600e40e188a10c0a070c4f188f11f0e141c0bc864d00bb02a40c58562807332dc0124027a35206444c6402583861a22006c46b004e003402e81c3004a4974344402580ba070c013800d08d6009420590270fe1009602e8039018e018425684af0102019452580251521020602e81c3018e00e403084af01023e548a78523235103de0c6894a818f031c07b81c3001a009c258846b01f249740a587d081f303dc072c1c307a5031e006802708d6102c81380f703861b1201cc039001b12b425289e3001a24f4030802718a2039425284b1018e12b430f89e301f612bc583848f007603f401b8c6718ca03e417a81dd185d03f6063803b07ee06142d39145157d03e65798c6718ca48ac4e2400d93c6009c25684a5001a104c47284e915f5003625880c713c6003407284a5095a187c07d802718a212bc5838061091e200c07e80f9075e150409a813f0ef62bca07ecaf704823192072c4a50962031c256861f13c612bc072806081f3314406381cd075e212490685a7228a2aea072ca73152e007c4098a3c818f070c04b4061894a01848b6806103864222030c06100f7070c7c34061804e1334030825b094a449a030c02718a2129425884ad095e018430f8b0714c62bb462b82f1122d018603080270962070c04b814b061a11ac685908880c3070c4794039804e11ac3c5402780ba070c01c8a170316009c02e81c3094a00e424784bf0962285c9478053012e12b42578a5514b629744e982470766018452080f914ae0c5c2b78a2c80c3188c280829d114d00e6258805d00a6070c04b8027095a123c01c8061088212fc311850113c601ec4ea806d143e292443e812908fe255203dc05d038612c402989e311de0174258805313c606142578b4900ba12c402989e3032601842478027097e00e403d818508820ffc07286e10c3615ac09a814d018d0396256832e818f062c072407b8386062c5cf40618962017402980610962070c04b811b13a61112030c05d0962014c0c581c30fa212c40e1809713a62c4201cc4b100ba014c0e18027095e123c0638039097e18742df88ef04ca025c20681068073009c02e84b100f6031c13281c3012e103425784a5091e274c12384bf0c3a186c2d485bf0b6609ec01c80fd030a))) (q (q (ReplayFast.packedGroup 6 0x4e05988d68013002400986888013000c00484cf00cd004e009864d0005004e3168009099e000c00d806d0386004431185010026046c06d801510a600a44938053083a095412640298922005c18c856f00a5004e3168009099e000c00d806d0022186c7a8841b0c1a0e2400b884b00da070c008861d0b52004c53240098c5a004431180030836007c43680090c5a007c001807f0836046c49d81c30022007c001861d0bde0d7426980da8027026c41d40098c5a004430e85ef003e000c1ae84d30d11000e0048003002600a40c8801f005601aa009c0090a960f4c056807b0a5d003e040801680130f4c3f780110c3a176c03f81c306d240fc10f83d30fde01fc008861d0bb6000c2f780ad001200a40c8904100fa1a42004c009002e0f4c3f7807f002218742ed903f000616fc1b48f2703122be4007810b030a403443f817511b240b43e5400f80060f4c3f7801105da1872004c00307a602b420980810a5d000e1e987ef0022186c7a8861d0bde176c03f8145038606b4039807700060d7481f80ad11361244210923b07323ef49238315012a02ac10384fb04c20b9481b801680070f4c0e1870500e6152c1e980ad00063dfc00b400387a61fbc056840d099e01fc008861d0bb6000c1b6846306b2186c7a885bf0cc2042c02c852e8007003c1b483d30fde02b403b81c300e6004430d8f5111360b7c00a84cf081a20fc79384b506ca000c0a880eb00ae4a140048261083a005c45790910312042c18a907715f1000e16f807307a61fbc03b81c31136005441f8369015a086c25c80130166000c33283e3005d00c61898024805f004430d8f510c46140403f839f083a093486c88892122045c04a823d0bfe35b2009cfd11e4d003e1b483d30fde01dc03981c30062226c16f80151e4e20fc009800f1fa2000e03983d30fde01dc0e1889b002a20fc1b28369015a004431185010c3a16fc25c80b301a6436420e84b3124e000c0178017040e443a009c3d30fde00c416f80eb015a10340e1889b00ee01cc008861b1ea2188c280807f250a0424004841d07363bb400b824d21b2424478580a7064a044c11e801301d100c61e987ef06d212e403f803080ef01cc4c08185023501ce1e980290fde004430e81910bb602b4015808900ee01ca044c0b105ed01f6103855d113d01e6262810d08b6136c041852e80e30724029406988260092019c0e702661ada00dc41b06160092002c0c700d200141a7805305ae03cc03884c5016e01e400d8887010603b41b18a0b006501e60638071098a031c02982d701e6221c044872480e3031c034805305ae0a9c0798c51207602dc03c80bf042601f4038872504421fca05bc0c705aa078203cc0b7017a07e40f58d831d46040c03c40bd817a03040f98d7f02063a7205bc0b7019207bc77a8e99020635f2064cf031d52040c6c340b79b023be40818e9e811302fc03e406998a208bc0448218800b001408a855706c6101a002c0c700a60b5416b80f3000a131407c835320ee282c1858032800b031c16a80b7009a0b5c0798c5120ee01a41a984db08b603ac02981e100e200143e486e70fee00fc3f640b7a272031c02982d505ae0a9c07981e1016e0fec06484c506a641dc05f807109b6116c1bc80050ff21b9c3e987eb04961fd2064d1392076434405b8483018e0b540b040b7899a129406382d705aa13c462880c9029e02da064c0c700a60b540f080f305ae221c075801b20ee1c92063c00101e60f4a060ce95020635ea05fcc511e523eba05ecef703e63bca05cc367027602de1388056814749a4029409f814614c204bc0a31f09022e051925c8113028c3c5408181462c3a03bc0a3080101be05190ba80d7028c0a940678146365a02cc0a324b1015e0518486809706d441880371001009e480820b1259009605184dc803b0c1400b400b803a1fbc02580530016028c02f814b012e497410184970c5a009484483c50c6100960c580f6803b0094025862d0016052c29589cd03160074521805713f90096029804b078a009c0128fdf0c3a176c30d856b0c4614042cb84910fde002c0a5805f061a072c29b8d9b06e20d6423280a3012e054c0d9879104a2103c643822b040606bc05b8148804f028c025862d0fde002c02f8053078a052c04b8c51178a497400b818d0316009c101818f229e1c84133803f039614dc03b83cd09cd00963f78a288017028c029804b0296009402f80670fde314404b862d00b201ac92e91f90d92002a035c52b0ee5019e029804b0fde3e1c0e682c300be00946288059078a12e431683df174631440b781a7033a3c1202cc491092e2b32012c05300960f143f7801700b200947c382c30a7216bc3129071203e2b3202cc0530fde012c051805f208e2b1c0a583c5012e49743b9862d097618742ed91f903961b241b8404b8fde141a01ec0a319e9005e05c8017011200041538053007a093c035804b039617cc90d404b80ce02fc00b805300b20724037806b018e012c53f808b06c20482025c01700a601640e4806700d600f4044800100960a9c79981910b5a27442c683cf0401016603380890002016416989ba80cf0224000805905a6005c093805300ce07245748c490832434c48680cb0102312a033c06b007a0224000805905a612a40258017054e049c029806f0832434c067809f121a) (ReplayFast.packedGroup 6 0x860df904700920244823848508ee078424080dd007632dc046802106ea027c07c805100de38b471a80531c6100861f1816d07c20d8c01083a702ca10ea04fc37501f201bc7398e6d00a639ba04ece2100a23992044c0f901660044067407f81f63202025c0d9011214fa021c07f00860c5c025405383d6014a04bc1f300a502261de8052810b07e4029408183de014a03cc2c500a501ce0eb805280df0f04029406b85c6085a00bc307002d019e268801680c7002c203405f8daa000202ac05d01d500be14480548037002c27a4011802201741234011802203e4017801b00d5016612981a91ef61174301402f8c9a02f200dc01b00a500460088ba10179004600b8419005e004403680bd1a020162019c00b03610046008900b00d6028c2ac805e8023018c008401b8782072c1b48441048e014c12883e31e39002e00d800b035a0f4c00d81ad00f226147c3400b80ba014c08a801b035a01e40198067082a3f5c00b8265001623142838659039a0fa48af400b8016083400d406792fa006e02e806f00f2006c4c284cd00ce01cc02980890d82105404080171f0e09941d480330016025c5108a15010a047204bc09722be20743bb40978b5a177c0c28b0d0aea2c02044c1150a0d006e00d857907a501e600d82e90d1101ce00d805d1e6a04341e9402d9dc63b5c1738e4680370174252801b005a13340198115011201cc05c401b80f20174252809d00360a4c1ca401b80ba12940198115099a03bc00d408980f20174252808905a6132a044c00b00ba00b403c889480370d9c00d407980ba01be252800100de01e4264406f80de0172016c05d094a0274016845900ba13140168f8f037e0692016c4cd005a0c0c04b805d005a01cc04f82150cb613ac0de9146805b01cc04f8215005a002c16d407380ba12940ac8455034a01be32f800080bb18dc05f40338c6e033405f400d80d6061401e400b899a0414002800b00d618dc0c88072801702d4019800d000a278c07c8c51002e086c005835d041601bc056808909da0c5417585c10b8617742d585990bd640bc02980b112be366c11492092042036c0fe80ff07e63f9c02e4089800a314400b800b0416278c07c841d0866491c04480da80df001400589e301f249042b9805300de036c20e83af0f4900ce6288017000a278c07c8033083a10cc21880db0016082c92380898be217744af8052806700145eb841501120014019850d09dd00ce5388bd7082a10244f18053000a12b406d848f18a2005c00580f906ba2f144af85d90b9640bc06080ab089a099c09b8032816b16f410d8c5102ed02ae03b807d830a01f2037c00b00a60da4628857324822f1400b841d01b60ebc037886f0156149403580b500e501be029924101b60ebc2b9841d178a002c1b4841500de02ac07091108203093c02940638312018a001c003178103e600190be81ef000c46d40a9800602a2076c003233903ae001852c81d3000c11f40e780061b4206dc0030c3d033e0018898818f000c51340c18006317205fc0030fc902f600187e6816f000c30740b18006200a056c003160d02ae0018788814f000c3fe409580061c0a046c0030119022e00185fa8113000c4cc407f800645f203ec00316a101de0018a7280e7000c4dc406b80062942031c003141d017e0018a6280bb000c4e0405780062e0a025c00318d5010e0018c7e807b000c59b403380062afa018c003168500be0018aaa8057000c485402980062712008c0031031002e0018242800f09b400b400393c6000c35b800b000e278c26780670021001e05689e3000d006e09d8056802b0954029400b93c6002c008c00302ad002e001800b003e06145b7400b8016004465b81c71fbe188c2808003003606145b8801501bd006e7ef86230a02000c25c824700da00568ab80328023005400186c2801732dc005801b002a004430d8f51082a000c040810b002e212c361401b80061ada00ac9e30386001e2838003800e11842ac80028027072c029400980c6005a001c009029626ac001808b00bd002603f8013002a00241be804280130024003805c802b0024009807f002a0df47214015800e210a009cf87001302b4003c00700a6002431680110c3a01fc00a8029003606145a6852b00262cfc0e68c748037006c01480070dfe0022014c009032618b4008861d0bde0d7400185db09a6014c89d8015005220c40228832805306140044015801218b4008861d0bde000c00d8029002a0d740c584d3030a21040e1882a802b18b4008861d0b52014c3638015000e00ac00440298c5a004430e85a900a61b1c00a80070012176c03f8029028200ae0c28063167d00a600d862d002218742d480530d8e00541828007001217bc03f8003083605ac0c28013132a19fc41e828b0d95006e0c98008802b00240c28009002a02cc00d8007217a235c1ae80090166000c02288cd04c2002431680110c36125409e84fa802b18b403f80110c3a001c00d80290bb60052014c30f0105006e31680110c3a16a402980170a72001c00485ef00062cfc4ca86ca800f133c001841b0062133c001801b083632940034015a07e1afa003c009097200540c28006802b002431680110c3a01fc0b580b30fc2002431680110c3a01fc0b580b310ba18b4008861d0b52000c20d883b007a005a003c04b000d)) (q (ReplayFast.packedGroup 6 0x36d400d8e9c801f00244a3800a801332dc001800f0c9a00040df84c5001248940028866801f000c009800b002200dc00e800d0126003c00c81150d6d004e003800f0032243a007c011000600140df81670016231c00785a7003a0034002800b000e04d4009928f0046050c00b8c768027002c00781910b4e00140038013002e00544df40178006001400081bf098a0024005818510ce30fc20c804f002e099400f8b76802700340058191026a00740028013006e050c1e389da80270074002800718aa000c0068001037e131400980fb02023c72007c01d001e00140058007168200dc024401d803a002c0028b34803b0064061800a8033017c001400d800606fc002853f0002131408682f6800b003400280070016003c0c883c712e5003600280070d96002a002c00b000a00dc0084005800a003400ac003083206fc0308000801b000c0028021196e1934005818500220004153801522c600344698003037e00042628007003211440378f1c801b000c3268cb70b5a177c000800b054e0034022801c8043000c0058001054e0044002801522c616b42ef8193037e059c01081350fae003441340158016061423380150043000c0058193030a000415380bb20e620e200ac00308c600041538cb70c9a037c00a801d1192234c03789b4803f000c00081bf098a002c8a19144800b000c0058191000206fc262800902ce0a9c00f800518f2008438589410e4e1c74397810704c604d413d90730b5a1cac28089ad12061cb408c872280430bdc0018001037e131463c8107196e000c0058193032206fc0b38001098a1fb43fb803f009a365200fc00b030a037c00a800b03220614441801d800606fc00084c5020e37ca008c2310015003e0c2800b8006000400784c5000e002c16d80210022378c0f08ddb012e377a008c0030002003c003800b05b6008400184c503c200446f480851bc9004604080531be5003e00180070016000416d80211baa07846eb80531bb1002e0018001054e001c16a804100da009c00a800b001e104c20b8a61152a03f400880c50056205a008c3bb0015003e001800b09b6000416a806d004e040401c841501062412005c00300020b5403680270202010400382a7001e04540058a41149203f40088067004a201c01a802a8023000c007811500020b5403680270202002c5248007148203f445280fb054e3f9c2d685df20b2017c4a5400ba016003c00e80110006003c005804100020b540368007054e007c0148a651036026c07e802b81323f3a014c00300020b54036800700820a9c01488090ada17340ca8f51129a04348b584c507ae06e420e871914b900a600180fb00020b540368041054e03f412c8fe70b5a177c82c805f0fd5007e001800f0016000416a806d0082001c45388b904b21f5200ec003000e003c08a800b0082000416a806d14b62a6440882590023019c00e8068801f000c00082d500da009c00a8041000e038c530800f152a007c8df80c5206a019c008401f8006000416a806d004e005407185b10a4e007c4818d011169007e001800105aa01b4013801500820a9c0038028801f000c020800105aa01b401380150a7e001c53080e3054e03ec07e800f0b5a16c42ef852720f2007c03d8029818a205c04c805a801f000c00082a7000e09fc7f3800f0e01009e00180010cbe000c0138f35008d009e30a804101e6009c00181670002131400382d500da0104065802901321fac3ea80c901aa035c00d8dc68053001c05080a51b51009e001800109520a9c2648003013a0492011c0d100d9006e001810701f61c0408a86fa8013000c2668f350355001e00180010cbe000c79a855901ba00bc0d6804d03c2002485c9097019600c4142847d09020e8c1ba801b005603d493a88d5037a01ac21c8063032e001c0508027004600a2013c04b011a01fa011c02d011e01e4069808700a242dc6bc40078e1614fc00384431daa35740118343004d00c60018f35019615640049097005e078406e84db0ac20de422d802b8f5a028407880750052041c07d887680533a7475480531d45006600a80e51201004600e8620801b0604839400780ca24ac15a80188007024403880070006106405f4003800e000c20d80be8007001c02e800d01ce0224075801101f20f0c001802f030a037c02b80ed017e016420780a8800f001c02e802b016d001e0148031000d004600880be800f000c0038da7017900c6001802f0086244c07380891d4d00a68498028805745ec0014029806202440148637002201c406d8003005e0f8402581e51b5602dc796807300f900a60148033006100a6048803101b6000c01783e10096431c6d5843701163ab40f280db00960f84001802f00563cdc0398077015e00a2015c0db00960f84001802f01d200ac7964031812202fc0088031030a015a018c071017e004402a80db01f2000c01780f708a606140764003817e000c0488010800702f40018185007600c2001c0f7017e061400191bd01f2024c326803c812314a4063408d820e01bc0bf402b8a7e039401540338066029a022c01501ca30da017c045011a0b4c01783d2811b011405f4025802e009201dc037007501e66f68df705ce3682038ccb70179012603c807104fd00860108cb7012a2ad40108cb7012a00140d54021996e008406e8637014d) (ReplayFast.packedGroup 2 0x18543448003000e06fc00084c5021a002c0c9800500121ae40054007800600240028007022a1fea003c009001a002c00380b30ff1001e007800700120034008801b010a36e2008c003037e001c0048001098a004c005400f801e0042009c1231b79004600181bf000e00240068001098a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25273 : (runProg 6 (evenMask 217) (s25273,get4 s25273 0) p25273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h76 h84 h90 h93 h100 h104 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have good : Claims4 f s25273 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4938 u90 90) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1842 u4 4),(R (R Z5331 u90 90) u93 93),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2767,(R Z5684 u100 100),Z2767,Z2767⟩,⟨Z3826,(R (R Z7204 u82 82) u88 88),Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z703 u70 70) u74 74) u94 94),(R Z5058 u84 84),(R (R (R Z703 u70 70) u74 74) u94 94),(R (R (R Z703 u70 70) u74 74) u94 94)⟩,⟨(R Z2183 u98 98),(R Z5395 u90 90),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2961 121),Z5854,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4271 u90 90),(R Z7508 u82 82),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩,⟨⟨(R u30 Z1087 30),(R Z5141 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u126 Z2377 126),(R Z5510 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,(R Z6532 u88 88),Z3335,Z3335⟩,⟨(R Z4748 u76 76),(R (R Z7723 u88 88) u104 104),(R Z4748 u76 76),(R Z4748 u76 76)⟩⟩,⟨⟨(R Z1473 u61 61),(R Z5232 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2620,(R Z5585 u93 93),Z2620,Z2620⟩,⟨Z3645,(R (R Z7017 u70 70) u104 104),Z3645,Z3645⟩,(R (R Z4838 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z4955,(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨Z1931,(R Z5347 u90 90),Z1931,Z1931⟩,⟨Z2827,(R Z5702 u100 100),Z2827,Z2827⟩,⟨Z3861,(R (R Z7252 u28 28) u104 104),Z3861,Z3861⟩⟩,⟨⟨(R Z780 u8 8),(R (R Z5075 u84 84) u90 90),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z2238,(R Z5412 u90 90),Z2238,Z2238⟩,⟨(R u57 Z3033 57),(R Z6056 u70 70),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4379 u93 93),(R Z7548 u82 82),(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩,⟨⟨(R u7 Z1148 7),(R Z5165 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2411,(R (R Z5526 u93 93) u100 100),Z2411,Z2411⟩,⟨Z3422,(R (R Z6884 u70 70) u74 74),Z3422,Z3422⟩,⟨(R (R Z4772 u76 76) u100 100),(R Z7813 u98 98),(R (R Z4772 u76 76) u100 100),(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨Z1574,(R Z5249 u100 100),Z1574,Z1574⟩,⟨Z2662,Z5605,Z2662,Z2662⟩,⟨Z3691,(R Z7066 u74 74),Z3691,Z3691⟩,(R Z4860 u76 76)⟩⟩,⟨⟨⟨Z515,(R Z4978 u93 93),Z515,Z515⟩,⟨(R u7 Z1990 7),(R Z5363 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z5754,Z2878,Z2878⟩,⟨(R (R Z3995 u76 76) u93 93),(R (R Z7302 u80 80) u104 104),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨Z926,(R Z5096 u84 84),Z926,Z926⟩,⟨Z2255,(R Z5431 u100 100),Z2255,Z2255⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6252 u88 88),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R Z4491 u100 100),(R Z7593 u28 28),(R Z4491 u100 100),(R Z4491 u100 100)⟩⟩,⟨⟨(R u30 Z1305 30),(R Z5190 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2459,(R Z5548 u93 93),Z2459,Z2459⟩,⟨Z3505,(R (R Z6900 u70 70) u74 74),Z3505,Z3505⟩,⟨(R (R Z4792 u76 76) u90 90),(R Z7848 u104 104),(R (R Z4792 u76 76) u90 90),(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨(R u1 Z1663 1),Z5275,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z5636,Z2678,Z2678⟩,⟨Z3737,(R (R Z7097 u28 28) u74 74),Z3737,Z3737⟩,(R Z4878 u76 76)⟩⟩,⟨⟨⟨Z620,Z5008,Z620,Z620⟩,⟨Z2083,(R Z5379 u90 90),Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z5800,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4179 u84 84),(R (R Z7442 u80 80) u88 88),(R Z4179 u84 84),(R Z4179 u84 84)⟩⟩,⟨⟨Z1023,(R Z5116 u84 84),Z1023,Z1023⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5453 u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3231,(R Z6348 u80 80),Z3231,Z3231⟩,⟨Z4711,Z7628,Z4711,Z4711⟩⟩,⟨⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R Z5566 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R (R (R Z6941 u70 70) u80 80) u104 104),Z3551,Z3551⟩,(R (R Z4817 u76 76) u93 93)⟩,⟨⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z5313 u90 90) u93 93),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5668 u100 100),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3782,(R (R Z7148 u74 74) u98 98),Z3782,Z3782⟩,(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4942 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1873,(R (R Z5335 u90 90) u93 93),Z1873,Z1873⟩,⟨(R u126 Z2800 126),(R Z5689 u100 100),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3830,Z7220,Z3830,Z3830⟩⟩,⟨⟨(R u7 Z713 7),(R Z5062 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2189,(R Z5399 u90 90),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5864,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4287 u90 90),(R (R (R Z7517 u82 82) u88 88) u104 104),(R Z4287 u90 90),(R Z4287 u90 90)⟩⟩,⟨⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R Z5145 u84 84),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R u126 Z2386 126),(R Z5514 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z6584 u104 104),Z3372,Z3372⟩,⟨(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z7743 u28 28) u98 98) u104 104),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),Z5236,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2634,(R Z5589 u100 100),Z2634,Z2634⟩,⟨Z3653,(R Z7033 u70 70),Z3653,Z3653⟩,(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4963,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5351 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,Z5709,Z2836,Z2836⟩,⟨Z3866,(R (R Z7267 u98 98) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5079 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2243,(R Z5416 u90 90),Z2243,Z2243⟩,⟨(R u121 Z3047 121),(R Z6108 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4395 u93 93),(R (R Z7559 u82 82) u104 104),(R Z4395 u93 93),(R Z4395 u93 93)⟩⟩,⟨⟨Z1197,(R Z5172 u84 84),Z1197,Z1197⟩,⟨Z2420,(R (R Z5530 u93 93) u100 100),Z2420,Z2420⟩,⟨Z3441,(R (R Z6888 u70 70) u74 74),Z3441,Z3441⟩,⟨(R Z4776 u76 76),Z7822,(R Z4776 u76 76),(R Z4776 u76 76)⟩⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R Z5253 u100 100),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨Z2666,Z5611,Z2666,Z2666⟩,⟨Z3708,(R (R (R Z7077 u74 74) u80 80) u104 104),Z3708,Z3708⟩,(R Z4864 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),Z4985,(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R u7 Z1997 7),(R Z5367 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,Z5762,Z2897,Z2897⟩,⟨Z4083,(R Z7375 u98 98),Z4083,Z4083⟩⟩,⟨⟨Z943,(R (R Z5104 u84 84) u93 93),Z943,Z943⟩,⟨Z2259,Z5439,Z2259,Z2259⟩,⟨(R Z3119 u128 128),(R Z6276 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨Z4539,(R Z7606 u98 98),Z4539,Z4539⟩⟩,⟨⟨(R Z1363 u28 28),(R (R Z5196 u90 90) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5553 u93 93),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3515,(R (R Z6906 u70 70) u88 88),Z3515,Z3515⟩,(R (R Z4796 u76 76) u90 90)⟩,⟨⟨Z1723,Z5285,Z1723,Z1723⟩,⟨Z2682,Z5649,Z2682,Z2682⟩,⟨Z3756,(R Z7103 u74 74),Z3756,Z3756⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5017,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u57 Z2102 57),(R Z5383 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5815,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4199 u93 93),(R (R Z7464 u80 80) u98 98),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨Z1046,(R (R Z5127 u84 84) u100 100),Z1046,Z1046⟩,⟨Z2313,Z5465,Z2313,Z2313⟩,⟨Z3254,(R Z6408 u88 88),Z3254,Z3254⟩,⟨(R (R Z4735 u76 76) u90 90),(R Z7639 u88 88),(R (R Z4735 u76 76) u90 90),(R (R Z4735 u76 76) u90 90)⟩⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5215,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2560,(R Z5570 u93 93),Z2560,Z2560⟩,⟨Z3570,(R (R Z6957 u70 70) u82 82),Z3570,Z3570⟩,(R (R Z4821 u76 76) u93 93)⟩,⟨⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z5317 u90 90),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5672 u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3787,(R Z7156 u74 74),Z3787,Z3787⟩,(R Z4918 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1905,(R (R Z5339 u90 90) u93 93),Z1905,Z1905⟩,⟨(R u126 Z2809 126),(R Z5693 u100 100),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3835,Z7234,Z3835,Z3835⟩⟩,⟨⟨(R u7 Z722 7),(R Z5067 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2212,(R Z5403 u90 90),Z2212,Z2212⟩,⟨(R u57 Z3019 57),Z5871,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4299 u90 90),(R (R (R Z7526 u28 28) u82 82) u104 104),(R Z4299 u90 90),(R Z4299 u90 90)⟩⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R Z5152 u84 84),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R u126 Z2393 126),(R Z5518 u93 93),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R Z6614 u98 98),Z3378,Z3378⟩,⟨(R (R Z4758 u76 76) u84 84),(R Z7774 u98 98),(R (R Z4758 u76 76) u84 84),(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),Z5240,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2645,(R Z5593 u100 100),Z2645,Z2645⟩,⟨Z3663,(R Z7046 u74 74),Z3663,Z3663⟩,(R (R Z4848 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z4969 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R Z5355 u90 90) u100 100),(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨Z2853,Z5725,Z2853,Z2853⟩,⟨Z3881,Z7276,Z3881,Z3881⟩⟩,⟨⟨Z877,(R (R Z5083 u84 84) u90 90),Z877,Z877⟩,⟨Z2247,(R Z5420 u93 93),Z2247,Z2247⟩,⟨(R u121 Z3057 121),(R Z6174 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4411 u93 93),(R Z7570 u98 98),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩,⟨⟨(R Z1206 u8 8),(R Z5179 u84 84),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2433,(R Z5536 u93 93),Z2433,Z2433⟩,⟨Z3470,(R (R Z6892 u70 70) u74 74),Z3470,Z3470⟩,⟨(R (R Z4784 u76 76) u90 90),Z7828,(R (R Z4784 u76 76) u90 90),(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨(R u30 Z1609 30),Z5261,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2670,Z5616,Z2670,Z2670⟩,⟨Z3715,(R (R (R Z7084 u74 74) u82 82) u88 88),Z3715,Z3715⟩,(R Z4868 u76 76)⟩⟩,⟨⟨⟨Z547,(R Z4992 u100 100),Z547,Z547⟩,⟨Z2042,(R Z5371 u90 90),Z2042,Z2042⟩,⟨Z2905,Z5772,Z2905,Z2905⟩,⟨(R Z4123 u84 84),(R (R Z7409 u80 80) u82 82),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5108 u84 84) u93 93),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2269,(R Z5445 u100 100),Z2269,Z2269⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6288,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4623,(R Z7613 u104 104),Z4623,Z4623⟩⟩,⟨⟨Z1369,(R Z5200 u90 90),Z1369,Z1369⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5557 u93 93),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3527,(R (R Z6924 u70 70) u98 98),Z3527,Z3527⟩,(R Z4800 u76 76)⟩,⟨⟨(R Z1734 u2 2),Z5289,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2686,(R Z5656 u100 100),Z2686,Z2686⟩,⟨Z3760,(R (R (R Z7123 u74 74) u88 88) u104 104),Z3760,Z3760⟩,(R Z4901 u76 76)⟩⟩,⟨⟨⟨Z653,Z5022,Z653,Z653⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5387 u90 90),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u121 Z2952 121),Z5828,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4239,(R (R Z7479 u80 80) u104 104),Z4239,Z4239⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R Z5132 u84 84) u100 100),(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5478,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3260 u128 128),(R Z6452 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩,⟨(R (R Z4739 u76 76) u100 100),(R Z7665 u98 98),(R (R Z4739 u76 76) u100 100),(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5224 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5574 u93 93),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3591,(R Z6978 u70 70),Z3591,Z3591⟩,(R (R Z4825 u76 76) u93 93)⟩,⟨⟨Z1823,(R Z5321 u90 90),Z1823,Z1823⟩,⟨(R Z2745 u61 61),(R Z5676 u100 100),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3805,(R (R Z7164 u74 74) u104 104),Z3805,Z3805⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u103 103),(R Z5343 u90 90),(R (R (R Z1923 u69 69) u97 97) u103 103),(R (R (R Z1923 u69 69) u97 97) u103 103)⟩,⟨(R u126 Z2816 126),(R Z5697 u100 100),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,(R Z7244 u88 88),Z3854,Z3854⟩⟩,⟨⟨Z771,(R Z5071 u84 84),Z771,Z771⟩,⟨Z2224,(R Z5407 u90 90),Z2224,Z2224⟩,⟨(R u57 Z3029 57),(R Z6036 u70 70),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4315 u93 93),(R (R (R Z7541 u82 82) u98 98) u104 104),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5157 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2404,(R (R Z5522 u93 93) u100 100),Z2404,Z2404⟩,⟨Z3385,(R Z6680 u104 104),Z3385,Z3385⟩,⟨(R (R Z4766 u76 76) u84 84),(R Z7806 u98 98),(R (R Z4766 u76 76) u84 84),(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨Z1554,Z5245,Z1554,Z1554⟩,⟨Z2652,(R Z5597 u100 100),Z2652,Z2652⟩,⟨Z3675,(R (R Z7060 u74 74) u98 98),Z3675,Z3675⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z459,(R Z4973 u93 93),Z459,Z459⟩,⟨(R u7 Z1981 7),(R (R Z5359 u90 90) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2874 u87 87) u103 103),Z5736,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3885,Z7290,Z3885,Z3885⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z5087 u84 84) u90 90),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z2251,(R Z5425 u93 93),Z2251,Z2251⟩,⟨Z3071,(R Z6236 u80 80),Z3071,Z3071⟩,⟨(R Z4475 u100 100),(R (R Z7589 u28 28) u98 98),(R Z4475 u100 100),(R Z4475 u100 100)⟩⟩,⟨⟨(R u57 Z1248 57),(R Z5183 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5541 u93 93),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3498,(R (R (R Z6896 u70 70) u74 74) u104 104),Z3498,Z3498⟩,⟨(R (R Z4788 u76 76) u90 90),(R Z7835 u104 104),(R (R Z4788 u76 76) u90 90),(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5266,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2674,Z5626,Z2674,Z2674⟩,⟨Z3721,(R (R (R Z7090 u74 74) u82 82) u104 104),Z3721,Z3721⟩,(R Z4873 u76 76)⟩⟩,⟨⟨⟨(R (R Z570 u4 4) u28 28),(R Z4997 u100 100),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z2053 u8 8),(R Z5375 u90 90),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R (R Z2929 u88 88) u104 104) u128 128),Z5788,(R (R (R Z2929 u88 88) u104 104) u128 128),(R (R (R Z2929 u88 88) u104 104) u128 128)⟩,⟨(R Z4147 u84 84),(R (R (R Z7436 u80 80) u88 88) u98 98),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨Z983,(R (R Z5112 u84 84) u93 93),Z983,Z983⟩,⟨(R Z2289 u100 100),(R Z5449 u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3205 126),(R (R Z6310 u28 28) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4667,Z7622,Z4667,Z4667⟩⟩,⟨⟨Z1378,(R Z5204 u90 90),Z1378,Z1378⟩,⟨Z2507,(R Z5562 u93 93),Z2507,Z2507⟩,⟨Z3545,(R (R (R Z6932 u70 70) u80 80) u82 82),Z3545,Z3545⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z1787,Z5296,Z1787,Z1787⟩,⟨Z2703,(R Z5664 u100 100),Z2703,Z2703⟩,⟨Z3775,(R (R (R Z7132 u28 28) u74 74) u104 104),Z3775,Z3775⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨Z663,Z5051,Z663,Z663⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5391 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z5845,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7488 u80 80),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨(R u30 Z1078 30),(R (R Z5136 u84 84) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2336,Z5500,Z2336,Z2336⟩,⟨Z3326,Z6484,Z3326,Z3326⟩,⟨(R Z4744 u76 76),(R (R Z7713 u88 88) u104 104),(R Z4744 u76 76),(R Z4744 u76 76)⟩⟩,⟨⟨(R u30 Z1455 30),(R Z5228 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2612 u82 82) u98 98),(R Z5579 u93 93),(R (R Z2612 u82 82) u98 98),(R (R Z2612 u82 82) u98 98)⟩,⟨Z3633,(R (R Z6990 u70 70) u88 88),Z3633,Z3633⟩,(R Z4832 u76 76)⟩,⟨⟨Z1830,(R (R Z5327 u90 90) u93 93),Z1830,Z1830⟩,⟨Z2757,(R Z5680 u100 100),Z2757,Z2757⟩,⟨Z3818,Z7186,Z3818,Z3818⟩,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4939 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1843 u4 4),(R (R Z5332 u90 90) u93 93),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2769,(R Z5685 u100 100),Z2769,Z2769⟩,⟨Z3827,(R Z7211 u82 82),Z3827,Z3827⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R Z5059 u84 84) u93 93),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z5396 u90 90),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R u121 Z2962 121),Z5855,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4275 u90 90),(R Z7510 u82 82),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩,⟨⟨Z1088,(R Z5142 u84 84),Z1088,Z1088⟩,⟨(R u126 Z2380 126),(R Z5511 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,(R Z6536 u28 28),Z3337,Z3337⟩,⟨(R Z4749 u76 76),(R (R Z7725 u88 88) u104 104),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),(R Z5233 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2623,(R Z5586 u93 93),Z2623,Z2623⟩,⟨Z3647,(R Z7020 u70 70),Z3647,Z3647⟩,(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4956,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨Z1937,(R Z5348 u90 90),Z1937,Z1937⟩,⟨Z2830,(R Z5703 u100 100),Z2830,Z2830⟩,⟨Z3862,(R Z7254 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z782 u8 8),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z2239,(R Z5413 u90 90),Z2239,Z2239⟩,⟨(R u57 Z3034 57),(R Z6068 u70 70),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4383 u93 93),(R Z7550 u82 82),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩,⟨⟨(R u7 Z1149 7),(R Z5166 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2413,(R (R Z5527 u93 93) u100 100),Z2413,Z2413⟩,⟨Z3425,(R (R Z6885 u70 70) u74 74),Z3425,Z3425⟩,⟨(R Z4773 u76 76),(R Z7815 u98 98),(R Z4773 u76 76),(R Z4773 u76 76)⟩⟩,⟨⟨Z1586,(R Z5250 u100 100),Z1586,Z1586⟩,⟨Z2663,Z5607,Z2663,Z2663⟩,⟨Z3694,(R (R (R Z7068 u74 74) u80 80) u82 82),Z3694,Z3694⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z518,(R Z4979 u100 100),Z518,Z518⟩,⟨(R u7 Z1992 7),(R Z5364 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2884,Z5757,Z2884,Z2884⟩,⟨(R Z4019 u76 76),(R Z7303 u80 80),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩,⟨⟨Z938,(R Z5097 u84 84),Z938,Z938⟩,⟨Z2256,Z5432,Z2256,Z2256⟩,⟨Z3105,(R Z6256 u28 28),Z3105,Z3105⟩,⟨(R Z4503 u100 100),(R Z7594 u28 28),(R Z4503 u100 100),(R Z4503 u100 100)⟩⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5193 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2463,(R Z5549 u93 93),Z2463,Z2463⟩,⟨Z3506,(R (R Z6903 u70 70) u82 82),Z3506,Z3506⟩,⟨(R (R Z4793 u76 76) u90 90),Z7852,(R (R Z4793 u76 76) u90 90),(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨(R u1 Z1666 1),Z5277,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2679,Z5640,Z2679,Z2679⟩,⟨Z3738,(R (R Z7099 u74 74) u98 98),Z3738,Z3738⟩,(R Z4879 u76 76)⟩⟩,⟨⟨⟨Z621,Z5013,Z621,Z621⟩,⟨(R u57 Z2086 57),(R Z5380 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z5801,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4187 u84 84),(R (R Z7443 u80 80) u88 88),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩,⟨⟨Z1032,(R Z5119 u84 84),Z1032,Z1032⟩,⟨Z2295,Z5456,Z2295,Z2295⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6396 u82 82),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4719,Z7630,Z4719,Z4719⟩⟩,⟨⟨Z1392,(R Z5210 u100 100),Z1392,Z1392⟩,⟨(R u121 Z2538 121),(R Z5567 u93 93),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R (R Z6942 u70 70) u80 80),Z3564,Z3564⟩,(R (R Z4818 u76 76) u93 93)⟩,⟨⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z5314 u90 90),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z5669 u100 100),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3783,(R (R Z7150 u74 74) u98 98),Z3783,Z3783⟩,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4943 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1879,(R (R Z5336 u90 90) u93 93),Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R Z5690 u100 100),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3831,(R Z7222 u104 104),Z3831,Z3831⟩⟩,⟨⟨(R u7 Z714 7),(R Z5063 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2198,(R Z5400 u90 90),Z2198,Z2198⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5866,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4291 u90 90),(R (R Z7518 u82 82) u88 88),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5146 u84 84),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u126 Z2388 126),(R Z5515 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩,⟨(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z7752 u28 28),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),Z5237,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2635,(R Z5590 u100 100),Z2635,Z2635⟩,⟨Z3654,(R (R Z7039 u74 74) u82 82),Z3654,Z3654⟩,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z4966 u93 93),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5352 u90 90) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2848,Z5715,Z2848,Z2848⟩,⟨Z3868,(R Z7268 u98 98),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5080 u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2244,(R Z5417 u90 90),Z2244,Z2244⟩,⟨(R u121 Z3048 121),(R (R Z6112 u74 74) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4399 u93 93),(R Z7563 u82 82),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩,⟨⟨Z1200,(R Z5173 u84 84),Z1200,Z1200⟩,⟨Z2423,(R (R Z5531 u93 93) u100 100),Z2423,Z2423⟩,⟨Z3443,(R (R Z6889 u70 70) u74 74),Z3443,Z3443⟩,⟨(R Z4778 u76 76),(R Z7823 u104 104),(R Z4778 u76 76),(R Z4778 u76 76)⟩⟩,⟨⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R Z5254 u100 100),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2667,Z5612,Z2667,Z2667⟩,⟨Z3710,(R (R Z7078 u74 74) u80 80),Z3710,Z3710⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),Z4987,(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨Z2035,(R Z5368 u90 90),Z2035,Z2035⟩,⟨(R (R Z2899 u54 54) u64 64),Z5763,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4091,(R Z7390 u104 104),Z4091,Z4091⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R Z5105 u84 84) u93 93),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2260,Z5440,Z2260,Z2260⟩,⟨(R Z3120 u128 128),Z6280,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4543,(R (R Z7607 u98 98) u104 104),Z4543,Z4543⟩⟩,⟨⟨(R Z1364 u28 28),(R Z5197 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5554 u93 93),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3519,(R Z6913 u70 70),Z3519,Z3519⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z1724,Z5286,Z1724,Z1724⟩,⟨Z2683,Z5651,Z2683,Z2683⟩,⟨Z3757,(R Z7105 u74 74),Z3757,Z3757⟩,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z650 u69 69) u73 73) u93 93),Z5018,(R (R (R Z650 u69 69) u73 73) u93 93),(R (R (R Z650 u69 69) u73 73) u93 93)⟩,⟨(R u121 Z2112 121),(R Z5384 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2949 121),Z5816,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4207 u100 100),(R (R Z7465 u80 80) u98 98),(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩,⟨⟨(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93),(R (R Z5128 u84 84) u100 100),(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93),(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5470,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3257,(R Z6410 u28 28),Z3257,Z3257⟩,⟨(R Z4736 u76 76),(R Z7641 u88 88),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩,⟨⟨(R (R Z1443 u76 76) u90 90),Z5216,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5571 u93 93),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3572,(R (R Z6961 u28 28) u70 70),Z3572,Z3572⟩,(R (R Z4822 u76 76) u93 93)⟩,⟨⟨Z1819,(R Z5318 u90 90),Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5673 u100 100),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3789,(R (R Z7158 u74 74) u104 104),Z3789,Z3789⟩,(R Z4921 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4947 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R Z5340 u90 90) u100 100),(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,⟨(R u126 Z2812 126),(R Z5694 u100 100),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3837,(R (R Z7240 u88 88) u98 98),Z3837,Z3837⟩⟩,⟨⟨(R u7 Z723 7),(R Z5068 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2216,(R Z5404 u90 90),Z2216,Z2216⟩,⟨(R u57 Z3020 57),Z5872,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4303 u90 90),(R (R Z7529 u28 28) u82 82),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5153 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2394 126),(R Z5519 u93 93),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,(R Z6622 u98 98),Z3380,Z3380⟩,⟨(R (R Z4760 u76 76) u84 84),(R (R Z7798 u98 98) u104 104),(R (R Z4760 u76 76) u84 84),(R (R Z4760 u76 76) u84 84)⟩⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),Z5241,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2646,(R Z5594 u100 100),Z2646,Z2646⟩,⟨Z3665,(R Z7049 u74 74),Z3665,Z3665⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨Z452,(R Z4970 u93 93),Z452,Z452⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5356 u90 90) u100 100),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2856,Z5726,Z2856,Z2856⟩,⟨Z3882,Z7281,Z3882,Z3882⟩⟩,⟨⟨Z879,(R (R Z5084 u84 84) u90 90),Z879,Z879⟩,⟨Z2248,(R Z5421 u93 93),Z2248,Z2248⟩,⟨(R u121 Z3058 121),(R Z6176 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4415 u93 93),(R (R Z7578 u28 28) u88 88),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩,⟨⟨(R Z1207 u8 8),(R Z5180 u84 84),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2439,(R Z5538 u93 93),Z2439,Z2439⟩,⟨Z3472,(R (R (R Z6893 u70 70) u74 74) u98 98),Z3472,Z3472⟩,⟨(R (R (R Z4785 u76 76) u90 90) u93 93),Z7830,(R (R (R Z4785 u76 76) u90 90) u93 93),(R (R (R Z4785 u76 76) u90 90) u93 93)⟩⟩,⟨⟨Z1614,Z5262,Z1614,Z1614⟩,⟨Z2671,Z5619,Z2671,Z2671⟩,⟨Z3716,(R (R (R Z7085 u28 28) u74 74) u82 82),Z3716,Z3716⟩,(R Z4869 u76 76)⟩⟩,⟨⟨⟨Z550,(R Z4993 u100 100),Z550,Z550⟩,⟨Z2044,(R Z5372 u90 90),Z2044,Z2044⟩,⟨(R (R Z2925 u104 104) u128 128),Z5773,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R Z7412 u80 80) u88 88),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨Z971,(R (R Z5109 u84 84) u93 93),Z971,Z971⟩,⟨Z2271,(R Z5446 u100 100),Z2271,Z2271⟩,⟨(R u126 Z3197 126),Z6292,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4627,Z7614,Z4627,Z4627⟩⟩,⟨⟨Z1370,(R Z5201 u90 90),Z1370,Z1370⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z5558 u93 93),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3528,(R Z6925 u70 70),Z3528,Z3528⟩,(R Z4803 u76 76)⟩,⟨⟨(R Z1735 u2 2),Z5290,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2693,(R Z5660 u100 100),Z2693,Z2693⟩,⟨Z3761,(R (R Z7124 u74 74) u88 88),Z3761,Z3761⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z654,Z5023,Z654,Z654⟩,⟨Z2136,(R Z5388 u90 90),Z2136,Z2136⟩,⟨(R u121 Z2954 121),Z5829,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4243,(R (R Z7481 u80 80) u104 104),Z4243,Z4243⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R (R Z5133 u84 84) u100 100),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R Z2321 u61 61),Z5479,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3261 u128 128),Z6460,(R Z3261 u128 128),(R Z3261 u128 128)⟩,⟨(R Z4741 u76 76),(R (R Z7705 u88 88) u98 98),(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩,⟨⟨(R u30 Z1449 30),(R Z5225 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2607 u98 98),(R Z5575 u93 93),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3610,(R Z6980 u70 70),Z3610,Z3610⟩,(R Z4829 u76 76)⟩,⟨⟨Z1824,(R Z5322 u90 90),Z1824,Z1824⟩,⟨Z2748,(R Z5677 u100 100),Z2748,Z2748⟩,⟨Z3806,(R (R Z7165 u74 74) u104 104),Z3806,Z3806⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4951 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1924,(R Z5344 u90 90),Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z5698 u100 100),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,(R Z7248 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z774,(R Z5072 u84 84),Z774,Z774⟩,⟨Z2230,(R Z5408 u90 90),Z2230,Z2230⟩,⟨(R u57 Z3030 57),(R Z6040 u70 70),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4347,(R (R Z7542 u82 82) u98 98),Z4347,Z4347⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5159 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2407,(R (R Z5523 u93 93) u100 100),Z2407,Z2407⟩,⟨Z3386,(R Z6688 u104 104),Z3386,Z3386⟩,⟨(R (R Z4768 u76 76) u90 90),(R (R Z7808 u98 98) u104 104),(R (R Z4768 u76 76) u90 90),(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨Z1557,Z5246,Z1557,Z1557⟩,⟨Z2658,Z5598,Z2658,Z2658⟩,⟨Z3677,(R Z7061 u74 74),Z3677,Z3677⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨Z497,(R Z4975 u93 93),Z497,Z497⟩,⟨(R u7 Z1984 7),(R (R Z5360 u90 90) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2875 u87 87) u103 103),Z5741,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨(R Z3975 u76 76),(R (R Z7293 u80 80) u82 82),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨Z917,(R (R Z5088 u84 84) u93 93),Z917,Z917⟩,⟨Z2252,(R Z5427 u93 93),Z2252,Z2252⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6240 u82 82),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R Z4477 u100 100),(R Z7590 u28 28),(R Z4477 u100 100),(R Z4477 u100 100)⟩⟩,⟨⟨(R (R (R (R Z1282 u73 73) u81 81) u90 90) u93 93),(R Z5184 u84 84),(R (R (R (R Z1282 u73 73) u81 81) u90 90) u93 93),(R (R (R (R Z1282 u73 73) u81 81) u90 90) u93 93)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5543 u93 93),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3500,(R (R Z6897 u70 70) u74 74),Z3500,Z3500⟩,⟨(R (R Z4789 u76 76) u90 90),Z7842,(R (R Z4789 u76 76) u90 90),(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5269,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2675,Z5629,Z2675,Z2675⟩,⟨Z3722,(R (R Z7091 u74 74) u82 82),Z3722,Z3722⟩,(R Z4875 u76 76)⟩⟩,⟨⟨⟨(R (R Z572 u4 4) u28 28),(R Z4998 u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z2054 u8 8),(R Z5376 u90 90),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R (R Z2930 u88 88) u104 104) u128 128),Z5790,(R (R (R Z2930 u88 88) u104 104) u128 128),(R (R (R Z2930 u88 88) u104 104) u128 128)⟩,⟨(R Z4159 u84 84),(R (R Z7437 u80 80) u88 88),(R Z4159 u84 84),(R Z4159 u84 84)⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z5113 u84 84) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5450 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u126 Z3207 126),(R Z6316 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4671,(R Z7623 u104 104),Z4671,Z4671⟩⟩,⟨⟨Z1379,(R Z5205 u90 90),Z1379,Z1379⟩,⟨(R u57 Z2509 57),(R Z5563 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R (R Z6935 u70 70) u80 80) u88 88),Z3546,Z3546⟩,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨Z1788,Z5300,Z1788,Z1788⟩,⟨(R Z2713 u100 100),(R Z5665 u100 100),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3776,(R (R Z7145 u74 74) u98 98),Z3776,Z3776⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u30 Z666 30),Z5053,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5392 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z5848,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4263 u90 90),(R (R Z7491 u28 28) u82 82),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨Z1079,(R (R Z5137 u84 84) u100 100),Z1079,Z1079⟩,⟨Z2342,Z5503,Z2342,Z2342⟩,⟨Z3327,Z6492,Z3327,Z3327⟩,⟨(R Z4745 u76 76),(R Z7714 u88 88),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩,⟨⟨Z1458,(R Z5229 u93 93),Z1458,Z1458⟩,⟨Z2613,(R Z5582 u93 93),Z2613,Z2613⟩,⟨Z3635,(R (R Z7009 u70 70) u98 98),Z3635,Z3635⟩,(R Z4834 u76 76)⟩,⟨⟨Z1832,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1832,Z1832⟩,⟨Z2758,(R Z5681 u100 100),Z2758,Z2758⟩,⟨Z3823,(R Z7189 u80 80),Z3823,Z3823⟩,Z4934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4940 u90 90) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1844 u4 4),(R (R Z5333 u90 90) u93 93),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2770,(R Z5687 u100 100),Z2770,Z2770⟩,⟨Z3828,(R Z7217 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u7 Z707 7),(R Z5060 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z5397 u90 90),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u121 Z2963 121),Z5858,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4279 u90 90),(R (R (R Z7512 u28 28) u82 82) u88 88),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩,⟨⟨(R u30 Z1093 30),(R Z5143 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u126 Z2382 126),(R Z5512 u93 93),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3339,(R Z6568 u28 28),Z3339,Z3339⟩,⟨(R Z4750 u76 76),(R (R Z7733 u28 28) u98 98),(R Z4750 u76 76),(R Z4750 u76 76)⟩⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R Z5234 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2630,(R Z5587 u100 100),Z2630,Z2630⟩,⟨Z3649,(R (R Z7027 u70 70) u104 104),Z3649,Z3649⟩,(R (R Z4840 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4957,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5349 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2833,(R Z5705 u100 100),Z2833,Z2833⟩,⟨Z3863,(R Z7255 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5077 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2241,(R Z5414 u90 90),Z2241,Z2241⟩,⟨(R u121 Z3045 121),(R Z6080 u70 70),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4387 u93 93),(R (R Z7557 u82 82) u104 104),(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩,⟨⟨Z1193,(R Z5167 u84 84),Z1193,Z1193⟩,⟨Z2417,(R (R Z5528 u93 93) u100 100),Z2417,Z2417⟩,⟨Z3427,(R (R (R Z6886 u70 70) u74 74) u80 80),Z3427,Z3427⟩,⟨(R Z4774 u76 76),(R Z7817 u98 98),(R Z4774 u76 76),(R Z4774 u76 76)⟩⟩,⟨⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5251 u100 100),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2664,Z5608,Z2664,Z2664⟩,⟨Z3696,(R (R (R Z7074 u74 74) u80 80) u98 98),Z3696,Z3696⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨Z519,Z4981,Z519,Z519⟩,⟨(R u7 Z1995 7),(R Z5365 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,Z5759,Z2885,Z2885⟩,⟨(R Z4059 u90 90),(R Z7322 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z940,(R (R Z5102 u84 84) u93 93),Z940,Z940⟩,⟨Z2257,Z5433,Z2257,Z2257⟩,⟨Z3117,Z6260,Z3117,Z3117⟩,⟨(R Z4511 u100 100),(R Z7595 u28 28),(R Z4511 u100 100),(R Z4511 u100 100)⟩⟩,⟨⟨Z1341,(R (R Z5194 u90 90) u93 93),Z1341,Z1341⟩,⟨Z2472,(R Z5550 u93 93),Z2472,Z2472⟩,⟨Z3509,(R Z6904 u70 70),Z3509,Z3509⟩,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R u1 Z1672 1),Z5283,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z5644,Z2680,Z2680⟩,⟨Z3739,(R Z7100 u74 74),Z3739,Z3739⟩,(R Z4880 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),Z5015,(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5381 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z5805,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4189 u90 90),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z4189 u90 90),(R Z4189 u90 90)⟩⟩,⟨⟨Z1038,(R Z5120 u84 84),Z1038,Z1038⟩,⟨Z2306,Z5459,Z2306,Z2306⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6400 u82 82),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R (R Z4733 u76 76) u84 84),Z7631,(R (R Z4733 u76 76) u84 84),(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨Z1393,Z5211,Z1393,Z1393⟩,⟨(R u121 Z2544 121),(R Z5568 u93 93),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,(R (R (R Z6949 u28 28) u70 70) u82 82),Z3568,Z3568⟩,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R Z5315 u90 90) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2719,(R Z5670 u100 100),Z2719,Z2719⟩,⟨Z3784,(R (R Z7153 u74 74) u104 104),Z3784,Z3784⟩,(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4944 u90 90),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1893,(R (R Z5337 u90 90) u93 93),Z1893,Z1893⟩,⟨(R u126 Z2806 126),(R Z5691 u100 100),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3832,Z7223,Z3832,Z3832⟩⟩,⟨⟨(R u7 Z716 7),(R Z5065 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2207,(R Z5401 u90 90),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5868,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4295 u90 90),(R (R Z7520 u82 82) u88 88),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z5149 u84 84),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨(R u126 Z2390 126),(R Z5516 u93 93),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,Z6594,Z3375,Z3375⟩,⟨(R (R Z4755 u76 76) u84 84),(R (R Z7760 u28 28) u104 104),(R (R Z4755 u76 76) u84 84),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),Z5238,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2637,(R Z5591 u100 100),Z2637,Z2637⟩,⟨Z3656,(R Z7040 u74 74),Z3656,Z3656⟩,(R (R Z4846 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z4967 u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5353 u90 90) u100 100),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2851,Z5717,Z2851,Z2851⟩,⟨Z3875,(R Z7270 u98 98),Z3875,Z3875⟩⟩,⟨⟨Z868,(R (R Z5081 u84 84) u90 90),Z868,Z868⟩,⟨Z2245,(R Z5418 u93 93),Z2245,Z2245⟩,⟨(R u121 Z3055 121),(R (R Z6114 u74 74) u82 82),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4403 u93 93),(R Z7566 u82 82),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩,⟨⟨(R Z1203 u8 8),(R Z5174 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2428,(R Z5534 u93 93),Z2428,Z2428⟩,⟨Z3446,(R (R (R Z6890 u70 70) u74 74) u88 88),Z3446,Z3446⟩,⟨(R Z4780 u76 76),(R Z7825 u104 104),(R Z4780 u76 76),(R Z4780 u76 76)⟩⟩,⟨⟨Z1606,(R Z5255 u100 100),Z1606,Z1606⟩,⟨Z2668,Z5614,Z2668,Z2668⟩,⟨Z3712,(R (R Z7082 u74 74) u82 82),Z3712,Z3712⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z4988,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z2038,(R Z5369 u90 90),Z2038,Z2038⟩,⟨(R (R Z2900 u54 54) u64 64),Z5765,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4099,(R (R Z7398 u80 80) u82 82),Z4099,Z4099⟩⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R Z5106 u84 84) u93 93),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2261,Z5442,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6284,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨Z4563,(R Z7608 u98 98),Z4563,Z4563⟩⟩,⟨⟨(R Z1365 u28 28),(R Z5198 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5555 u93 93),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3522,(R Z6915 u70 70),Z3522,Z3522⟩,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨Z1726,Z5287,Z1726,Z1726⟩,⟨Z2684,(R Z5654 u100 100),Z2684,Z2684⟩,⟨Z3758,(R (R Z7107 u74 74) u88 88),Z3758,Z3758⟩,(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),Z5019,(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u121 Z2115 121),(R Z5385 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2950 121),Z5821,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4211,(R (R Z7466 u80 80) u98 98),Z4211,Z4211⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z5130 u84 84) u100 100),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5471,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3258 u128 128),(R Z6432 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩,⟨(R (R Z4737 u76 76) u93 93),(R Z7650 u28 28),(R (R Z4737 u76 76) u93 93),(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5222 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5572 u93 93),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3575,(R Z6969 u70 70),Z3575,Z3575⟩,(R (R Z4823 u76 76) u93 93)⟩,⟨⟨Z1820,(R Z5319 u90 90),Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5674 u100 100),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,(R Z7161 u74 74),Z3801,Z3801⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4948 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R Z5341 u90 90),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u126 Z2813 126),(R Z5695 u100 100),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3839,(R Z7241 u88 88),Z3839,Z3839⟩⟩,⟨⟨(R u7 Z725 7),(R Z5069 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2220,(R Z5405 u90 90),Z2220,Z2220⟩,⟨(R u57 Z3021 57),(R (R Z6030 u70 70) u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4307 u90 90),(R (R Z7539 u82 82) u98 98),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5154 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2401,(R Z5520 u93 93),Z2401,Z2401⟩,⟨Z3382,Z6666,Z3382,Z3382⟩,⟨(R (R Z4761 u76 76) u84 84),(R Z7799 u98 98),(R (R Z4761 u76 76) u84 84),(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),Z5242,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2647,(R Z5595 u100 100),Z2647,Z2647⟩,⟨Z3671,(R Z7051 u74 74),Z3671,Z3671⟩,(R Z4850 u76 76)⟩⟩,⟨⟨⟨Z453,(R Z4971 u93 93),Z453,Z453⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z5357 u90 90) u100 100),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2862,Z5727,Z2862,Z2862⟩,⟨Z3883,(R Z7285 u104 104),Z3883,Z3883⟩⟩,⟨⟨Z882,(R (R Z5085 u84 84) u90 90),Z882,Z882⟩,⟨Z2249,(R Z5423 u93 93),Z2249,Z2249⟩,⟨(R u121 Z3059 121),Z6188,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4419 u93 93),(R (R Z7583 u88 88) u104 104),(R Z4419 u93 93),(R Z4419 u93 93)⟩⟩,⟨⟨(R u57 Z1239 57),(R Z5181 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5539 u93 93),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3489,(R (R Z6894 u70 70) u74 74),Z3489,Z3489⟩,⟨(R (R Z4786 u76 76) u90 90),Z7831,(R (R Z4786 u76 76) u90 90),(R (R Z4786 u76 76) u90 90)⟩⟩,⟨⟨(R u30 Z1620 30),Z5263,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2672,Z5622,Z2672,Z2672⟩,⟨Z3718,(R (R (R Z7087 u74 74) u82 82) u98 98),Z3718,Z3718⟩,(R Z4870 u76 76)⟩⟩,⟨⟨⟨Z553,(R Z4994 u100 100),Z553,Z553⟩,⟨Z2047,(R Z5373 u90 90),Z2047,Z2047⟩,⟨(R (R Z2926 u88 88) u128 128),Z5776,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,⟨(R (R Z4143 u84 84) u100 100),(R (R Z7413 u28 28) u80 80),(R (R Z4143 u84 84) u100 100),(R (R Z4143 u84 84) u100 100)⟩⟩,⟨⟨Z974,(R (R Z5110 u84 84) u93 93),Z974,Z974⟩,⟨Z2274,(R Z5447 u100 100),Z2274,Z2274⟩,⟨(R u126 Z3198 126),(R Z6300 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4643,Z7615,Z4643,Z4643⟩⟩,⟨⟨Z1372,(R Z5202 u90 90),Z1372,Z1372⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z5559 u93 93),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3530,(R (R Z6927 u70 70) u104 104),Z3530,Z3530⟩,(R Z4805 u76 76)⟩,⟨⟨Z1765,Z5292,Z1765,Z1765⟩,⟨Z2694,(R Z5661 u100 100),Z2694,Z2694⟩,⟨Z3762,(R (R (R Z7129 u28 28) u74 74) u98 98),Z3762,Z3762⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨Z657,Z5024,Z657,Z657⟩,⟨Z2140,(R Z5389 u90 90),Z2140,Z2140⟩,⟨(R u121 Z2955 121),Z5837,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4251,(R (R Z7482 u80 80) u104 104),Z4251,Z4251⟩⟩,⟨⟨Z1076,(R (R Z5134 u84 84) u100 100),Z1076,Z1076⟩,⟨Z2325,Z5485,Z2325,Z2325⟩,⟨Z3318,Z6472,Z3318,Z3318⟩,⟨(R Z4742 u76 76),(R (R (R Z7707 u88 88) u98 98) u104 104),(R Z4742 u76 76),(R Z4742 u76 76)⟩⟩,⟨⟨(R u30 Z1450 30),(R Z5226 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2610 u82 82) u98 98),(R Z5576 u93 93),(R (R Z2610 u82 82) u98 98),(R (R Z2610 u82 82) u98 98)⟩,⟨Z3613,(R (R (R Z6982 u28 28) u70 70) u88 88),Z3613,Z3613⟩,(R Z4830 u76 76)⟩,⟨⟨Z1826,(R Z5323 u90 90),Z1826,Z1826⟩,⟨Z2749,(R Z5678 u100 100),Z2749,Z2749⟩,⟨Z3808,(R Z7167 u74 74),Z3808,Z3808⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z4952 u93 93),Z267,Z267⟩,⟨Z1925,(R Z5345 u90 90),Z1925,Z1925⟩,⟨Z2825,(R Z5699 u100 100),Z2825,Z2825⟩,⟨Z3859,(R (R Z7249 u28 28) u98 98),Z3859,Z3859⟩⟩,⟨⟨Z777,(R (R Z5073 u84 84) u90 90),Z777,Z777⟩,⟨Z2233,(R Z5409 u90 90),Z2233,Z2233⟩,⟨(R u57 Z3031 57),(R (R Z6044 u70 70) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4359,(R (R Z7544 u82 82) u98 98),Z4359,Z4359⟩⟩,⟨⟨(R u7 Z1145 7),(R Z5160 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2408,(R (R Z5524 u93 93) u100 100),Z2408,Z2408⟩,⟨Z3388,Z6702,Z3388,Z3388⟩,⟨(R Z4769 u76 76),(R (R Z7810 u98 98) u104 104),(R Z4769 u76 76),(R Z4769 u76 76)⟩⟩,⟨⟨Z1560,(R Z5247 u100 100),Z1560,Z1560⟩,⟨Z2660,Z5601,Z2660,Z2660⟩,⟨Z3689,(R (R Z7063 u74 74) u104 104),Z3689,Z3689⟩,(R Z4856 u76 76)⟩⟩,⟨⟨⟨Z500,(R Z4976 u93 93),Z500,Z500⟩,⟨(R u7 Z1986 7),(R (R Z5361 u90 90) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2876 u87 87) u103 103),Z5750,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨(R (R Z3985 u76 76) u90 90),(R (R Z7299 u80 80) u98 98),(R (R Z3985 u76 76) u90 90),(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨Z921,(R (R Z5090 u84 84) u100 100),Z921,Z921⟩,⟨Z2253,(R Z5428 u93 93),Z2253,Z2253⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6244,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R Z4485 u100 100),(R Z7591 u28 28),(R Z4485 u100 100),(R Z4485 u100 100)⟩⟩,⟨⟨(R u30 Z1293 30),(R Z5185 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5544 u93 93),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3501,(R (R Z6898 u70 70) u74 74),Z3501,Z3501⟩,⟨(R (R Z4790 u76 76) u90 90),(R Z7843 u104 104),(R (R Z4790 u76 76) u90 90),(R (R Z4790 u76 76) u90 90)⟩⟩,⟨⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z5270,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2676,Z5632,Z2676,Z2676⟩,⟨Z3733,(R (R Z7093 u74 74) u82 82),Z3733,Z3733⟩,(R Z4876 u76 76)⟩⟩,⟨⟨⟨Z599,(R Z4999 u100 100),Z599,Z599⟩,⟨(R Z2055 u8 8),(R Z5377 u90 90),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z2939 57),Z5794,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4163 u84 84),(R (R (R Z7439 u80 80) u88 88) u104 104),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5114 u84 84) u93 93),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5451 u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6328 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨Z4683,(R Z7625 u104 104),Z4683,Z4683⟩⟩,⟨⟨Z1384,(R Z5206 u90 90),Z1384,Z1384⟩,⟨(R u57 Z2512 57),(R Z5564 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R (R (R Z6938 u70 70) u80 80) u98 98),Z3547,Z3547⟩,(R (R Z4815 u76 76) u93 93)⟩,⟨⟨Z1790,Z5301,Z1790,Z1790⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z5666 u100 100),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3778,(R (R Z7146 u74 74) u98 98),Z3778,Z3778⟩,(R (R Z4909 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),Z5054,(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5393 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z5850,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4267 u90 90) u100 100),(R (R Z7501 u82 82) u88 88),(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨(R u30 Z1081 30),(R Z5138 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2345,Z5505,Z2345,Z2345⟩,⟨Z3328,(R Z6500 u88 88),Z3328,Z3328⟩,⟨(R Z4746 u76 76),(R Z7716 u88 88),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩,⟨⟨Z1461,(R Z5230 u93 93),Z1461,Z1461⟩,⟨Z2618,(R Z5583 u93 93),Z2618,Z2618⟩,⟨Z3642,(R (R (R Z7011 u70 70) u98 98) u104 104),Z3642,Z3642⟩,(R Z4835 u76 76)⟩,⟨⟨Z1835,(R (R Z5329 u90 90) u93 93),Z1835,Z1835⟩,⟨Z2761,(R Z5682 u100 100),Z2761,Z2761⟩,⟨Z3824,(R Z7198 u80 80),Z3824,Z3824⟩,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4941 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1871,(R (R Z5334 u90 90) u93 93),Z1871,Z1871⟩,⟨Z2771,(R Z5688 u100 100),Z2771,Z2771⟩,⟨Z3829,(R Z7219 u98 98),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5061 u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z5398 u90 90),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R u121 Z2964 121),Z5860,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4283 u90 90),(R (R Z7516 u82 82) u88 88),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩,⟨⟨(R Z1099 u54 54),(R Z5144 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u126 Z2384 126),(R Z5513 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,Z6580,Z3341,Z3341⟩,⟨(R (R Z4751 u76 76) u84 84),(R Z7734 u28 28),(R (R Z4751 u76 76) u84 84),(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R Z5235 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2632,(R Z5588 u100 100),Z2632,Z2632⟩,⟨Z3651,(R (R Z7029 u70 70) u104 104),Z3651,Z3651⟩,(R (R Z4841 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4960,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5350 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2834,(R Z5707 u100 100),Z2834,Z2834⟩,⟨Z3864,(R Z7265 u98 98),Z3864,Z3864⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5078 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2242,(R Z5415 u90 90),Z2242,Z2242⟩,⟨(R u121 Z3046 121),(R Z6092 u70 70),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4391 u93 93),(R (R Z7558 u82 82) u104 104),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩,⟨⟨Z1195,(R Z5169 u84 84),Z1195,Z1195⟩,⟨Z2418,(R (R Z5529 u93 93) u100 100),Z2418,Z2418⟩,⟨Z3439,(R (R (R Z6887 u70 70) u74 74) u82 82),Z3439,Z3439⟩,⟨(R Z4775 u76 76),Z7821,(R Z4775 u76 76),(R Z4775 u76 76)⟩⟩,⟨⟨(R (R Z1602 u79 79) u93 93),(R Z5252 u100 100),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2665,Z5610,Z2665,Z2665⟩,⟨Z3707,(R (R Z7075 u74 74) u80 80),Z3707,Z3707⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z4982,(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R u7 Z1996 7),(R Z5366 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z5760,Z2888,Z2888⟩,⟨(R Z4067 u93 93),Z7330,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z942,(R (R (R Z5103 u84 84) u93 93) u100 100),Z942,Z942⟩,⟨Z2258,Z5434,Z2258,Z2258⟩,⟨(R Z3118 u128 128),Z6272,(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨Z4531,(R Z7596 u28 28),Z4531,Z4531⟩⟩,⟨⟨Z1358,(R Z5195 u90 90),Z1358,Z1358⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5552 u93 93),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3512,(R Z6905 u70 70),Z3512,Z3512⟩,(R (R Z4795 u76 76) u90 90)⟩,⟨⟨Z1718,Z5284,Z1718,Z1718⟩,⟨Z2681,Z5647,Z2681,Z2681⟩,⟨Z3754,(R (R Z7102 u74 74) u104 104),Z3754,Z3754⟩,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z5016,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R u57 Z2095 57),(R Z5382 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z5812,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4191 u90 90),(R (R Z7451 u28 28) u80 80),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z1044,(R Z5121 u84 84),Z1044,Z1044⟩,⟨Z2310,Z5461,Z2310,Z2310⟩,⟨(R (R Z3234 u61 61) u64 64),Z6404,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4734 u76 76),(R (R Z7633 u28 28) u88 88),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩,⟨⟨Z1427,Z5214,Z1427,Z1427⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z5569 u93 93),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3569,(R (R Z6955 u70 70) u82 82),Z3569,Z3569⟩,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5316 u90 90),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2735,(R Z5671 u100 100),Z2735,Z2735⟩,⟨Z3786,(R Z7154 u74 74),Z3786,Z3786⟩,(R Z4917 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1897,(R (R Z5338 u90 90) u93 93),Z1897,Z1897⟩,⟨(R u126 Z2807 126),(R Z5692 u100 100),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3833,(R Z7227 u88 88),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z720 7),(R Z5066 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2210,(R Z5402 u90 90),Z2210,Z2210⟩,⟨Z3018,Z5869,Z3018,Z3018⟩,⟨(R Z4297 u90 90),(R (R (R Z7523 u28 28) u82 82) u98 98),(R Z4297 u90 90),(R Z4297 u90 90)⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R Z5151 u84 84),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨(R u126 Z2391 126),(R Z5517 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,Z6600,Z3376,Z3376⟩,⟨(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z7764 u28 28),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),Z5239,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2642,(R Z5592 u100 100),Z2642,Z2642⟩,⟨Z3658,(R (R Z7042 u74 74) u88 88),Z3658,Z3658⟩,(R (R Z4847 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4968 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z5354 u90 90) u100 100),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2852,Z5723,Z2852,Z2852⟩,⟨Z3880,(R Z7273 u104 104),Z3880,Z3880⟩⟩,⟨⟨Z875,(R (R Z5082 u84 84) u90 90),Z875,Z875⟩,⟨Z2246,(R (R Z5419 u93 93) u100 100),Z2246,Z2246⟩,⟨(R u121 Z3056 121),Z6172,(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R Z4407 u93 93),(R Z7568 u28 28),(R Z4407 u93 93),(R Z4407 u93 93)⟩⟩,⟨⟨(R Z1205 u8 8),(R Z5178 u84 84),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2430,(R Z5535 u93 93),Z2430,Z2430⟩,⟨Z3469,(R (R (R Z6891 u28 28) u70 70) u74 74),Z3469,Z3469⟩,⟨(R Z4783 u76 76),(R Z7826 u104 104),(R Z4783 u76 76),(R Z4783 u76 76)⟩⟩,⟨⟨(R u30 Z1608 30),(R Z5256 u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2669,Z5615,Z2669,Z2669⟩,⟨Z3713,(R (R Z7083 u74 74) u82 82),Z3713,Z3713⟩,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z4991 u100 100),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z2041,(R Z5370 u90 90),Z2041,Z2041⟩,⟨(R (R Z2904 u54 54) u64 64),Z5766,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4121 u84 84),(R (R (R Z7400 u80 80) u82 82) u88 88),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z5107 u84 84) u93 93),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z2262,(R Z5444 u100 100),Z2262,Z2262⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6286,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4615,Z7612,Z4615,Z4615⟩⟩,⟨⟨Z1368,(R Z5199 u90 90),Z1368,Z1368⟩,⟨Z2481,(R Z5556 u93 93),Z2481,Z2481⟩,⟨Z3524,(R (R Z6918 u70 70) u82 82),Z3524,Z3524⟩,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z1729,Z5288,Z1729,Z1729⟩,⟨Z2685,(R Z5655 u100 100),Z2685,Z2685⟩,⟨Z3759,(R (R (R Z7120 u74 74) u88 88) u98 98),Z3759,Z3759⟩,(R Z4892 u76 76)⟩⟩,⟨⟨⟨Z652,Z5020,Z652,Z652⟩,⟨(R u121 Z2121 121),(R Z5386 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2951 121),Z5825,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4231,(R Z7472 u80 80),Z4231,Z4231⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R Z5131 u84 84) u100 100),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5474,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3259 u128 128),Z6448,(R Z3259 u128 128),(R Z3259 u128 128)⟩,⟨(R Z4738 u76 76),(R Z7661 u98 98),(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R (R Z5223 u93 93) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5573 u93 93),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,(R (R Z6972 u28 28) u70 70),Z3579,Z3579⟩,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z1821,(R Z5320 u90 90),Z1821,Z1821⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5675 u100 100),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,(R (R Z7163 u74 74) u104 104),Z3803,Z3803⟩,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4949 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5342 u90 90),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u126 Z2815 126),(R Z5696 u100 100),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3840,(R (R Z7243 u88 88) u104 104),Z3840,Z3840⟩⟩,⟨⟨Z770,(R Z5070 u84 84),Z770,Z770⟩,⟨Z2222,(R Z5406 u90 90),Z2222,Z2222⟩,⟨(R u57 Z3022 57),(R (R Z6032 u70 70) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4311 u90 90),(R (R Z7540 u82 82) u98 98),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5155 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2402,(R (R Z5521 u93 93) u100 100),Z2402,Z2402⟩,⟨Z3384,Z6672,Z3384,Z3384⟩,⟨(R (R Z4762 u76 76) u84 84),(R Z7801 u98 98),(R (R Z4762 u76 76) u84 84),(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨Z1553,Z5244,Z1553,Z1553⟩,⟨Z2649,(R Z5596 u100 100),Z2649,Z2649⟩,⟨Z3672,(R (R Z7054 u74 74) u82 82),Z3672,Z3672⟩,(R Z4851 u76 76)⟩⟩,⟨⟨⟨Z456,(R Z4972 u93 93),Z456,Z456⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R Z5358 u90 90) u100 100),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R Z2872 u103 103),Z5732,(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨Z3884,Z7287,Z3884,Z3884⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z5086 u84 84) u90 90),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z2250,(R Z5424 u93 93),Z2250,Z2250⟩,⟨(R u121 Z3060 121),(R Z6216 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4473 u100 100),(R Z7588 u28 28),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩,⟨⟨(R u57 Z1242 57),(R Z5182 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2450 u79 79),(R Z5540 u93 93),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3491,(R (R Z6895 u70 70) u74 74),Z3491,Z3491⟩,⟨(R (R (R Z4787 u76 76) u90 90) u100 100),Z7832,(R (R (R Z4787 u76 76) u90 90) u100 100),(R (R (R Z4787 u76 76) u90 90) u100 100)⟩⟩,⟨⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5265,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨Z2673,Z5625,Z2673,Z2673⟩,⟨Z3719,(R (R Z7088 u74 74) u82 82),Z3719,Z3719⟩,(R Z4872 u76 76)⟩⟩,⟨⟨⟨Z559,(R Z4996 u100 100),Z559,Z559⟩,⟨(R Z2052 u8 8),(R Z5374 u90 90),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R Z2928 u88 88) u104 104) u128 128),Z5777,(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R (R Z2928 u88 88) u104 104) u128 128)⟩,⟨(R Z4145 u84 84),(R Z7421 u80 80),(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩,⟨⟨Z977,(R (R Z5111 u84 84) u93 93),Z977,Z977⟩,⟨Z2280,(R Z5448 u100 100),Z2280,Z2280⟩,⟨(R u126 Z3204 126),(R Z6304 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4651,Z7621,Z4651,Z4651⟩⟩,⟨⟨Z1373,(R Z5203 u90 90),Z1373,Z1373⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z5560 u93 93),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3534,(R Z6928 u70 70),Z3534,Z3534⟩,(R Z4812 u76 76)⟩,⟨⟨Z1773,Z5295,Z1773,Z1773⟩,⟨Z2697,(R Z5663 u100 100),Z2697,Z2697⟩,⟨Z3763,(R (R Z7130 u28 28) u74 74),Z3763,Z3763⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u30 Z658 30),Z5044,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z2151,(R Z5390 u90 90),Z2151,Z2151⟩,⟨(R u121 Z2956 121),Z5840,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4255 u90 90),(R Z7483 u80 80),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩,⟨⟨Z1077,(R (R Z5135 u84 84) u100 100),Z1077,Z1077⟩,⟨Z2334,Z5497,Z2334,Z2334⟩,⟨Z3319,(R Z6476 u104 104),Z3319,Z3319⟩,⟨(R Z4743 u76 76),(R (R Z7710 u88 88) u98 98),(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩,⟨⟨(R u30 Z1453 30),(R Z5227 u93 93),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2611 u82 82) u98 98),(R Z5578 u93 93),(R (R Z2611 u82 82) u98 98),(R (R Z2611 u82 82) u98 98)⟩,⟨Z3620,(R (R Z6988 u70 70) u88 88),Z3620,Z3620⟩,(R Z4831 u76 76)⟩,⟨⟨Z1829,(R Z5325 u90 90),Z1829,Z1829⟩,⟨Z2755,(R Z5679 u100 100),Z2755,Z2755⟩,⟨Z3809,(R Z7170 u74 74),Z3809,Z3809⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u8 8),Z4953,(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨Z1928,(R Z5346 u90 90),Z1928,Z1928⟩,⟨Z2826,(R Z5700 u100 100),Z2826,Z2826⟩,⟨Z3860,(R Z7251 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z779 u8 8),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z2236,(R Z5410 u90 90),Z2236,Z2236⟩,⟨(R u57 Z3032 57),(R Z6052 u70 70),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4371 u93 93),(R (R Z7547 u82 82) u104 104),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5163 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2409,(R (R Z5525 u93 93) u100 100),Z2409,Z2409⟩,⟨Z3390,Z6704,Z3390,Z3390⟩,⟨(R (R Z4770 u76 76) u93 93),(R Z7812 u98 98),(R (R Z4770 u76 76) u93 93),(R (R Z4770 u76 76) u93 93)⟩⟩,⟨⟨Z1566,(R Z5248 u100 100),Z1566,Z1566⟩,⟨Z2661,Z5602,Z2661,Z2661⟩,⟨Z3690,(R Z7064 u74 74),Z3690,Z3690⟩,(R Z4859 u76 76)⟩⟩,⟨⟨⟨Z503,(R Z4977 u93 93),Z503,Z503⟩,⟨(R u7 Z1987 7),(R (R Z5362 u90 90) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2877 u87 87) u103 103),Z5752,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨(R (R Z3993 u76 76) u93 93),(R Z7300 u80 80),(R (R Z3993 u76 76) u93 93),(R (R Z3993 u76 76) u93 93)⟩⟩,⟨⟨Z924,(R Z5094 u84 84),Z924,Z924⟩,⟨Z2254,(R Z5429 u93 93),Z2254,Z2254⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6248,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4487 u100 100),(R (R Z7592 u28 28) u104 104),(R Z4487 u100 100),(R Z4487 u100 100)⟩⟩,⟨⟨Z1296,(R Z5186 u84 84),Z1296,Z1296⟩,⟨Z2454,(R Z5547 u93 93),Z2454,Z2454⟩,⟨Z3503,(R (R Z6899 u70 70) u74 74),Z3503,Z3503⟩,⟨(R (R Z4791 u76 76) u90 90),(R Z7844 u104 104),(R (R Z4791 u76 76) u90 90),(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z5274,(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2677,Z5635,Z2677,Z2677⟩,⟨Z3735,(R (R Z7096 u74 74) u88 88),Z3735,Z3735⟩,(R Z4877 u76 76)⟩⟩,⟨⟨⟨Z609,Z5002,Z609,Z609⟩,⟨(R Z2056 u8 8),(R Z5378 u90 90),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u57 Z2940 57),Z5799,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4177 u84 84),(R (R Z7440 u80 80) u88 88),(R Z4177 u84 84),(R Z4177 u84 84)⟩⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z5115 u84 84) u100 100),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5452 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3211,(R Z6340 u80 80),Z3211,Z3211⟩,⟨Z4691,(R Z7626 u104 104),Z4691,Z4691⟩⟩,⟨⟨Z1388,(R Z5207 u90 90),Z1388,Z1388⟩,⟨(R u57 Z2518 57),(R Z5565 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z6939 u70 70) u80 80),Z3550,Z3550⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z1791,Z5302,Z1791,Z1791⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5667 u100 100),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3780,(R (R (R Z7147 u74 74) u98 98) u104 104),Z3780,Z3780⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R (R Z5057 u84 84) u90 90),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5394 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z5852,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4269 u90 90),(R (R Z7502 u28 28) u82 82),(R Z4269 u90 90),(R Z4269 u90 90)⟩⟩,⟨⟨Z1082,(R Z5140 u84 84),Z1082,Z1082⟩,⟨Z2347,(R (R Z5509 u93 93) u100 100),Z2347,Z2347⟩,⟨Z3333,(R Z6512 u88 88),Z3333,Z3333⟩,⟨(R Z4747 u76 76),(R Z7720 u88 88),(R Z4747 u76 76),(R Z4747 u76 76)⟩⟩,⟨⟨Z1464,(R Z5231 u93 93),Z1464,Z1464⟩,⟨Z2619,(R Z5584 u93 93),Z2619,Z2619⟩,⟨Z3644,(R (R Z7014 u70 70) u98 98),Z3644,Z3644⟩,(R Z4837 u76 76)⟩,⟨⟨Z1839,(R (R Z5330 u90 90) u93 93),Z1839,Z1839⟩,⟨Z2766,(R Z5683 u100 100),Z2766,Z2766⟩,⟨Z3825,(R Z7203 u82 82),Z3825,Z3825⟩,(R Z4937 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25273 ok25273)
