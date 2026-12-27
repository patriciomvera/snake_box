import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37894 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 5682272791614206427148) (lf 155653)) (node (lf 97318390292621) (lf 1080973869248479256) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 963864886713696300) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 1130500272620437512) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 109960357789828) (lf 12483387450) (lf 7453178241490100633620) (lf 109960357789828)) (node (lf 31339638464533) (lf 918833285130780700) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 837769593363054646) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007261) (lf 1130493676758532122) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283269) (lf 954865384912748602) (lf 882787995705966614) (lf 117110136283269)) (node (lf 9224218816401005428890) (lf 100067101294636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810651) (lf 7822338331533634011208) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 1130507972423172152) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 112155286536216) (lf 7969786166841337839658) (lf 11476983971)) (node (lf 117111747289221) (lf 14227947604) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 9150611997831264501844) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 666607518621007880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138823) (lf 112159246352408) (lf 7453178237092054122508) (lf 1138823)) (node (lf 1433647) (lf 116555346771992) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 819754095341912116) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130488178260787212) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 868363) (lf 7231952420594004721684) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 1116992771199516700) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8486466144289054965814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 1130500274499485732) (lf 3195139) (lf 3195139))) (node (node (lf 117657878806662) (lf 109960223506504) (lf 747682207518474266) (lf 117657878806662)) (node (lf 12819325111) (lf 116560312827956) (lf 12819325111) (lf 12819325111)) (node (lf 105785658223678075989245982) (lf 981894677043822664) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260721) (lf 138001863196740) (lf 3260721) (lf 3260721))) (node (node (lf 99517413499013) (lf 14227767320) (lf 7969876242132420296752) (lf 99517413499013)) (node (lf 44535120453701) (lf 131956697071716) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004680) (lf 9150611998930776129622) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440987) (lf 747672311913824264) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 1138716) (lf 7010591487311040937996) (lf 1409392645)) (node (lf 12819226795) (lf 126450951569432) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540220488) (lf 9150503893848021368884) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523817079) (lf 1130488178797658132) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 1035922481624170540) (lf 972858889278636052) (lf 1695879)) (node (lf 135802505322647) (lf 1117004865827602460) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 1116992771602710582) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 1103483074916057126) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 981902375571374166) (lf 828752496087728164) (lf 50029725442067)) (node (lf 4765294659) (lf 126456051843126) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 9150666034429723279432) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 134703731245130) (lf 3473723) (lf 3473723))) (node (node (lf 127005875298467) (lf 1080958476085461016) (lf 101162049732664) (lf 127005875298467)) (node (lf 48933703852041) (lf 810742499382820908) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 1035947769519194202) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 882780299124572168) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7231862348606289805445) (lf 117657073008668) (lf 999876089399083020) (lf 7231862348606289805445)) (node (lf 1466419) (lf 14630469660) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8855464075059188760628) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 1103512760522489876) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1026919680415924276) (lf 7969741119849947774998) (lf 14161191059)) (node (lf 16711622839) (lf 1117012562409111580) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 9150548933142830039098) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 1130514568553513002) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 1080990363735162982) (lf 828753596270444582) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 119860189937736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 9150621000632472748108) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227975) (lf 6272523563778688778248) (lf 3227975) (lf 3227975))) (node (node (lf 102816082649251) (lf 963870381587218456) (lf 111056043720774) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 900814490588217388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 1117019159479009382) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391859) (lf 5534689831825006821388) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 9059926040) (lf 6789077436038792790028) (lf 155659)) (node (lf 130303739125901) (lf 963882476215304216) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1026915281496997932) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 137997836664840) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 13691347020) (lf 7010501419716539875348) (lf 106507)) (node (lf 1387137825643986964) (lf 1026919677798285340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406084) (lf 900819989488533558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 1130504671874973722) (lf 1810621) (lf 1810621))) (node (node (lf 954862087049461892) (lf 1035930177937129530) (lf 82470351978518) (lf 954862087049461892)) (node (lf 12685107373) (lf 116559775957036) (lf 12685107373) (lf 12685107373)) (node (lf 1810637) (lf 918844282260521032) (lf 1810637) (lf 1810637)) (node (lf 3260711) (lf 1130522266074546232) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 125351036682264) (lf 7453313361573549899818) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 125358687682646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 1080980466318524500) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 675614715594063880) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 116557561364504) (lf 738667311682322444) (lf 1204363)) (node (lf 7449485359) (lf 981902372551442456) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8855274923874838855732) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130500272888872972) (lf 2056419) (lf 2056419))) (node (node (lf 112159649513604) (lf 16644104312) (lf 7969822183543728963604) (lf 112159649513604)) (node (lf 34638307581975) (lf 102263037575196) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101266) (lf 1026920777712959542) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3350935) (lf 137999715713060) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 1117004867103031372) (lf 7969822186842263846938) (lf 31337759301653)) (node (lf 12819341497) (lf 126455917625396) (lf 12819341497) (lf 12819341497)) (node (lf 122610177982670) (lf 8486529204579442917448) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391797) (lf 1130534361507938372) (lf 3391797) (lf 3391797))) (node (node (lf 810742502000967812) (lf 15435874328) (lf 96764003221552) (lf 810742502000967812)) (node (lf 48933703852103) (lf 131956831289446) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 9150621006130030886998) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211615) (lf 792708305905909768) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 98965375057948) (lf 828739302619283468) (lf 4630683653)) (node (lf 16040583343) (lf 136347495776280) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540187664) (lf 8412670159695316156468) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800663) (lf 1130496974890811412) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 94567060717612) (lf 7969903248337021779988) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 1026937269984591900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426767385) (lf 8855337977568157040698) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 137999849930790) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 1117010364392734806) (lf 7969876235535350530084) (lf 50031738707987)) (node (lf 14161584323) (lf 12214845494) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 954875278302806092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211583) (lf 138003608223824) (lf 3211583) (lf 3211583))) (node (node (lf 1035927981061849222) (lf 963869282075574296) (lf 8191237178713918963774) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 9150404810258172526636) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826572574823) (lf 1080983765792981082) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342697) (lf 972852292208869384) (lf 3342697) (lf 3342697)))) (node (node (node (lf 319495) (lf 131950724382748) (lf 5682272796012252938260) (lf 319495)) (node (lf 3959873587) (lf 16643981340) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 9150620987438333214772) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543862660726840) (lf 1130494776001740822) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013756563) (lf 837769595577647158) (lf 7969786155846221561878) (lf 12013756563)) (node (lf 34638576115755) (lf 125352782102556) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224275530) (lf 981886981804605498) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 138000118644778) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 131950724382826) (lf 8781478932684030279718) (lf 6375596059)) (node (lf 117111478853827) (lf 136352864600136) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1080976069211586636) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 7453115184498247565320) (lf 3408201) (lf 3408201))) (node (node (lf 837764100167843978) (lf 1080963973643681816) (lf 118753162035270) (lf 837764100167843978)) (node (lf 113813212455107) (lf 8043699245025388494892) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 1117019159881777254) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539315) (lf 6272559594774731063308) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 1138712) (lf 7969669056758351577100) (lf 548883)) (node (lf 103915460010125) (lf 112157300195352) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 94566456573996) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 1130522262853320712) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 14630871130) (lf 738671709728833556) (lf 1155211)) (node (lf 99517816152213) (lf 1116991671687872540) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 9150503894947532996662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523604031) (lf 1130514567479771162) (lf 8523604031) (lf 8523604031))) (node (node (lf 47830836387863) (lf 1116994971229945914) (lf 972859989864153110) (lf 47830836387863)) (node (lf 1564735) (lf 126455380754476) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 8412670170690432434248) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 1130511271360757822) (lf 3260715) (lf 3260715))) (node (node (lf 55528894341157) (lf 136347495137304) (lf 8781505956480817807402) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 136353804124246) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642343) (lf 1080980467258097748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539285) (lf 693629114103578632) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 7453250294686092181516) (lf 1597587)) (node (lf 4228243495) (lf 1117010363385823256) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 7822320306140008218676) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1130514566540247052) (lf 1859763) (lf 1859763))) (node (node (lf 253959) (lf 1032203) (lf 8191210134026410508308) (lf 253959)) (node (lf 101717107957927) (lf 1026930672914726940) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621101206) (lf 1035927976967716918) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3211529) (lf 1103500666968145956) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846103) (lf 981901276059746388) (lf 6789167521225479897124) (lf 48932092846103)) (node (lf 1564857) (lf 12080627764) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 1026930674659786824) (lf 1810649) (lf 1810649)) (node (lf 3522869) (lf 138003205521478) (lf 3522869) (lf 3522869))) (node (node (lf 8412526040113556504708) (lf 1032216) (lf 882806687403638840) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 16643981418) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164155175485482) (lf 9150666042126304673878) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3514795) (lf 828737103596027912) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 109960223064092) (lf 855760900383555596) (lf 11074084997)) (node (lf 11216124826914795126800) (lf 136347898544152) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 9150539922645040398388) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 1103486372243030036) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 900818890849321012) (lf 8191327227616722354196) (lf 5436219409)) (node (lf 1515577) (lf 1117009263874179100) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 8486421110491804434490) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326223) (lf 1130525563401519142) (lf 3326223) (lf 3326223))) (node (node (lf 102264984453258) (lf 119856096428122) (lf 6789167522324991524902) (lf 102264984453258)) (node (lf 1017928978064244931) (lf 126456320278586) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339044) (lf 8412679180088710447180) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 1130525566756962392) (lf 3350935) (lf 3350935))) (node (node (lf 58827831877675) (lf 98963160465432) (lf 972885277557702724) (lf 58827831877675)) (node (lf 13490487432) (lf 837764095804915756) (lf 13490487432) (lf 13490487432)) (node (lf 61030076833871) (lf 9150621013826612281444) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 909801898499457032) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 9060728860) (lf 7010438369321756573716) (lf 1368199)) (node (lf 12148170915) (lf 954857684640038940) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 98964503085108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 1130507970141470742) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004497941) (lf 963870385144250422) (lf 828744800177422358) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 126452293746716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 1035930175990972474) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 138000521019440) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 1117024658043895920) (lf 882796793409601574) (lf 1335331)) (node (lf 125908377182403) (lf 125358016593996) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 8855401042256591503444) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244363) (lf 5534689829625983565832) (lf 3244363) (lf 3244363))) (node (node (lf 26941055131661) (lf 963872580610506776) (lf 122052770775110) (lf 26941055131661)) (node (lf 927853687049044106) (lf 9150503889449974857772) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211025) (lf 1117024657439916144) (lf 7584211025) (lf 7584211025)) (node (lf 3424633) (lf 7231790286609372577804) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 100064886702104) (lf 6272586616372495335436) (lf 1138821)) (node (lf 8707655931444491223180) (lf 963886874261880856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 6863008549512073887796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056437) (lf 1130534357481406472) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 15435874315) (lf 6789167512429386874900) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1026920777309929500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470535) (lf 8855392018564662329398) (lf 52232641470535) (lf 52232641470535)) (node (lf 1040497) (lf 137999044902938) (lf 1040497) (lf 1040497))) (node (node (lf 84023517546404981246148614) (lf 954873081225707592) (lf 6493992588950267789338) (lf 84023517546404981246148614)) (node (lf 11732412989545260630046) (lf 11543756844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913288357382577635406) (lf 963880278534307912) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3522861) (lf 1130522266477199422) (lf 3522861) (lf 3522861))) (node (node (lf 10773348927598900822020) (lf 12214255640) (lf 972870984980430890) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 131956025983066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 8855419057754612645974) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178841) (lf 738665112659066888) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 136348502523928) (lf 7010555458514021908492) (lf 872488965)) (node (lf 11879702695) (lf 1035953265466703896) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 7822338320538517733428) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 1103503963892465676) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 954857688062918700) (lf 7969876226739257507860) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 954875276826345500) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 1116992771199942710) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 134701181108260) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846089) (lf 1080980468130512980) (lf 7453277329477995986980) (lf 48932092846089)) (node (lf 1548465) (lf 116560447045686) (lf 1548465) (lf 1548465)) (node (lf 7181475939) (lf 1035937873914544200) (lf 7181475939) (lf 7181475939)) (node (lf 3277113) (lf 138004682096710) (lf 3277113) (lf 3277113))) (node (node (lf 10847144907794593103878) (lf 981879282806915096) (lf 101162049650744) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 16644030584) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 9150612001129799385178) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 855758700689211400) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 116553869918219) (lf 882782499758440460) (lf 13221601413)) (node (lf 11879702701) (lf 12482723868) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 9150566944242804670516) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 137998642053140) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 954862086377865268) (lf 6272631657866327261206) (lf 1812127763)) (node (lf 66524279119897) (lf 1117010363385823260) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 7896161328929044070458) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162391) (lf 1130504672948715562) (lf 3162391) (lf 3162391))) (node (node (lf 981886983751221386) (lf 119855828156506) (lf 7010591501604692099110) (lf 981886983751221386)) (node (lf 55530505183301) (lf 12483280954) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681093) (lf 8486529206778466173004) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227973) (lf 138004682096744) (lf 3227973) (lf 3227973))) (node (node (lf 90068884532267570048622602) (lf 837769590141796376) (lf 999906875724660804) (lf 90068884532267570048622602)) (node (lf 50032947060803) (lf 7527172396562072010796) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 9150666049822886068324) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3309935) (lf 1071931485487497224) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79791760533807327459983364) (lf 12080734260) (lf 7969669061156398088212) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1116987273641295900) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 7527109351664846848054) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 1130522263792844822) (lf 2056429) (lf 2056429))) (node (node (lf 83417800140907063963435012) (lf 100064618856502) (lf 7969849206241004863510) (lf 83417800140907063963435012)) (node (lf 105015911211163) (lf 1117024657037197340) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 102263037968442) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 1130522265537675312) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 136348502573176) (lf 909818391173873702) (lf 11208532131)) (node (lf 125908377215173) (lf 117661971955796) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 9150566961834990714964) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457357) (lf 7231790284410349322248) (lf 3457357) (lf 3457357))) (node (node (lf 1351106279510458380) (lf 954873077803057176) (lf 118754235842640) (lf 1351106279510458380)) (node (lf 1679437) (lf 9150539918246993887276) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 1130488177992351752) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539321) (lf 7969660049559096819724) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 6051207673089068548108) (lf 286725)) (node (lf 130304007577771) (lf 1117002666804314136) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495239061920104460) (lf 8486529189186280128556) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507124990128) (lf 1130504670667014152) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 109960357789828) (lf 13422878792) (lf 6272631656766815633428) (lf 109960357789828)) (node (lf 1387139475112869924) (lf 954862082686615580) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510599237781) (lf 837769594705231926) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007229) (lf 1130494776270176282) (lf 2007229) (lf 2007229))) (node (node (lf 98966046916740) (lf 963872583899070522) (lf 882787997316579350) (lf 98966046916740)) (node (lf 9224227823600260169882) (lf 102266124582956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 7896125307828606435400) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 138001057890360) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 116553869918232) (lf 792726999885283370) (lf 12013854883)) (node (lf 125907840311429) (lf 131955623329876) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857387704486) (lf 1026937271729553492) (lf 130857387704486) (lf 130857387704486)) (node (lf 3244369) (lf 6789077433839769534472) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 112159514787864) (lf 6789140486433576091660) (lf 1204359)) (node (lf 3288719403) (lf 1080980466318344216) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 8855256909476329340980) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130493675819008012) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136398098442) (lf 1138794) (lf 828743699994705940) (lf 81000834017453136398098442)) (node (lf 34638441930791) (lf 100064014286876) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511405016791359471638) (lf 9150548930943806783542) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 1103483074781839396) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 963882479503720524) (lf 6789167515727921758234) (lf 963870385950048390)) (node (lf 12819325103) (lf 117659824472116) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 8855419050058031251528) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 138001863278660) (lf 3309873) (lf 3309873))) (node (node (lf 125906229502117) (lf 14362001432) (lf 882802290967740464) (lf 125906229502117)) (node (lf 48933166964805) (lf 136354743648356) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860028488) (lf 1026938371241181270) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473755) (lf 6494019600652427411464) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 94567328481308) (lf 7231952416195958210572) (lf 2483134469)) (node (lf 16040452267) (lf 1080990361923141656) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 918833288486420532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 1103472078591655956) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 94567328989228) (lf 999880487445512212) (lf 1695919)) (node (lf 135801968320663) (lf 112158642372636) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 8043681238323460374586) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 1130504672680280102) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 981902375839809622) (lf 828752496758816804) (lf 50031738724379)) (node (lf 5033730115) (lf 12214681654) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1080973870188331080) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 138002266128458) (lf 3506491) (lf 3506491))) (node (node (lf 127005875364007) (lf 1116987273641295896) (lf 972878681561825336) (lf 127005875364007)) (node (lf 57729796874249) (lf 7822239236948668891180) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856929895) (lf 1080983764853407834) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424615) (lf 7969876220142187741192) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 125353386082332) (lf 76972793921548) (lf 1105927)) (node (lf 3691421747) (lf 15301640220) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 9150611980239078457396) (lf 14698569923) (lf 14698569923)) (node (lf 8121032793) (lf 1130534358286712852) (lf 8121032793) (lf 8121032793))) (node (node (lf 10403111059) (lf 1035926879670681652) (lf 8781397859094644441110) (lf 10403111059)) (node (lf 16711622837) (lf 125351439925276) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962530504) (lf 8486484160886587736122) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326231) (lf 138000118448170) (lf 3326231) (lf 3326231))) (node (node (lf 156132597465100) (lf 1117019160485757030) (lf 7969822193439333613606) (lf 156132597465100)) (node (lf 97926681079912863791333380) (lf 125357748158536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 1035940072937799756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 6493884492663606050824) (lf 3260743) (lf 3260743))) (node (node (lf 6862972516324592599178) (lf 981884780365135896) (lf 999910174259494982) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 9150485875051465343020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 126452293779558) (lf 131957436235982) (lf 131957436235982)) (node (lf 3424627) (lf 5682263784414951669772) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 1879244811) (lf 7231799293808627335180) (lf 286731)) (node (lf 97318390243469) (lf 981896874993221656) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9150620983040286703660) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 1130514566271811592) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 14228185172) (lf 7231862348601457147924) (lf 221195)) (node (lf 1387139475112755220) (lf 1035926877187244060) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002018649834406036) (lf 7822338321638029361206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1126034063100707004) (lf 1130507970409906202) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 954862087049461892) (lf 1035930178205564986) (lf 909809593470238742) (lf 954862087049461892)) (node (lf 1548469) (lf 117659287601196) (lf 1548469) (lf 1548469)) (node (lf 14832804045) (lf 9150503904843137646664) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1130525564609478712) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 126450682527768) (lf 828755795293700138) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 126458199326806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 1117009263874359380) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424597) (lf 675614716265152520) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 117656804573208) (lf 6789149493632830849036) (lf 1335435)) (node (lf 3154468903) (lf 1026938369496236056) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 9150422829054728552500) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1130504670935449612) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 16643981323) (lf 8191183112428646236180) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 918844280247222300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176150) (lf 8855464076158700388406) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3449251) (lf 1130514568150859812) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346069) (lf 112159515197516) (lf 8191183115727181119514) (lf 48929945346069)) (node (lf 12819341489) (lf 12080463924) (lf 12819341489) (lf 12819341489)) (node (lf 14967087321) (lf 1026930673317609544) (lf 14967087321) (lf 14967087321)) (node (lf 3424565) (lf 138002265882694) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682631049378) (lf 868376) (lf 7969849224932702535736) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 136354877866086) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098538) (lf 1035945570495938646) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277151) (lf 792708308187611144) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 100059182235659) (lf 7969822179145682452492) (lf 4630814725)) (node (lf 1450033) (lf 8456585240) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 8486457135990288580660) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 1130500273425743892) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 94567329153068) (lf 909808495569223700) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 1035944469373550620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691760790363645214744) (lf 9150485882748046737466) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244303) (lf 1130514568285077542) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 117656804900950) (lf 882795693897973796) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 109963645616186) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 8855392030659290234956) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 16442523728) (lf 3244351) (lf 3244351))) (node (node (lf 1035927981531652230) (lf 981883680853491736) (lf 104458973921342) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 819749698637578284) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856897071) (lf 1117012562812010586) (lf 62129856897071) (lf 62129856897071)) (node (lf 3359083) (lf 999873890375745544) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 136347495137287) (lf 6124994653782087483412) (lf 581639)) (node (lf 3959840787) (lf 1032220) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 1035926878798266420) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 1130496975025029142) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 7231952421693516349462) (lf 14161240211)) (node (lf 34638576050203) (lf 126450951569436) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 8855464078357723643962) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 1130534359763107882) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 136348502524010) (lf 7969849215037097885734) (lf 4228112407)) (node (lf 125907571876035) (lf 13422805064) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 1117004866230616140) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457353) (lf 630578719991365640) (lf 3457353) (lf 3457353))) (node (node (lf 837765199679471754) (lf 1116992771199516696) (lf 122052099571782) (lf 837765199679471754)) (node (lf 120410416455883) (lf 8412634126500250615852) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 1117024657037197418) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 94567328481304) (lf 8191029985643268849676) (lf 548899)) (node (lf 130303739076749) (lf 1080976068271767576) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9150666019036560490540) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 1130525561388253192) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 15301927012) (lf 6789149498030877360148) (lf 1269899)) (node (lf 101716973625493) (lf 98964502642716) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 918834387998048310) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 137999044706330) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 1116994971498381370) (lf 8781623039076013375510) (lf 47832447000599)) (node (lf 69823216705591) (lf 11543593004) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 954873079279550536) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 138001460543550) (lf 3309867) (lf 3309867))) (node (node (lf 55528894275589) (lf 8455946264) (lf 7969876238833885413418) (lf 55528894275589)) (node (lf 56630687899719) (lf 14362329174) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 1117009264277127252) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359063) (lf 6272631650169745866760) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 9329000472) (lf 7969759128750899150860) (lf 1597603)) (node (lf 7449468967) (lf 117656200593432) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 8412616116499787612212) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 134699570298892) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 1138814) (lf 882786895523250196) (lf 385055)) (node (lf 101717107957911) (lf 109958276907036) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 9150620988537844842550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 1130522264732368932) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 1026937272333533268) (lf 7453250307880231714852) (lf 31337759285257)) (node (lf 1564849) (lf 102266795671606) (lf 1564849) (lf 1564849)) (node (lf 14899970264) (lf 1035937872572366920) (lf 14899970264) (lf 14899970264)) (node (lf 3359031) (lf 138003608223814) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682631049348) (lf 900814488306286616) (lf 882806689014251576) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 1032298) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 1080981566769725526) (lf 16175177957) (lf 16175177957)) (node (lf 3375461) (lf 7969822176946659196936) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221568645) (lf 109960491499548) (lf 8191210129628363997196) (lf 13221568645)) (node (lf 11216124826914795126800) (lf 11543085084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 954862085505450036) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1130507970007253012) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 918833289358835764) (lf 972858890352525332) (lf 1204243)) (node (lf 31339772813337) (lf 116556688949276) (lf 31339772813337) (lf 31339772813337)) (node (lf 136903762043093) (lf 918836585679126586) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 137999850209318) (lf 3178773) (lf 3178773))) (node (node (lf 119857170497674) (lf 1080983766665396314) (lf 7010528451209908797478) (lf 119857170497674)) (node (lf 1613893) (lf 12483117114) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 9150548943038434689100) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3547567) (lf 1130534362850115672) (lf 3547567) (lf 3547567))) (node (node (lf 58827831894059) (lf 1080962874132037656) (lf 999906875724578884) (lf 58827831894059)) (node (lf 118760746287240) (lf 8855274919476792344620) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438324303) (lf 1035953267077333092) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506539) (lf 972852292208951304) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 9329164316) (lf 7231799298206673846292) (lf 1122313)) (node (lf 12148170899) (lf 1026915279751708700) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 9150666023434607001652) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905573990584) (lf 137998776188950) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 46731190542357) (lf 981884783653765174) (lf 7969822184643240591382) (lf 46731190542357)) (node (lf 105016045559979) (lf 131948912394268) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 8855473085556978401338) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 1130514568956166192) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 1117024658312331376) (lf 909818389160575014) (lf 2617548835)) (node (lf 117111747322053) (lf 126457528238156) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 9150548947436481200212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 6272559592575707807752) (lf 3342667) (lf 3342667))) (node (node (lf 24741897609229) (lf 981886979388424216) (lf 130849266532422) (lf 24741897609229)) (node (lf 981897982156300426) (lf 918828890439909420) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584210993) (lf 1130480481410842632) (lf 7584210993) (lf 7584210993)) (node (lf 3449251) (lf 666609715362562060) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 102263909990424) (lf 6493947545257412608012) (lf 1204357)) (node (lf 8707709976289488486540) (lf 981901273039798296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 7527091336166825705524) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 1103463281961631756) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 15436177510) (lf 7969759133148945661972) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 1035927976698888220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907527) (lf 9150539923744552026166) (lf 65427317907527) (lf 65427317907527)) (node (lf 991345) (lf 1130534358689366042) (lf 991345) (lf 991345))) (node (node (lf 84023517546408279781031942) (lf 963880280480464968) (lf 6272640667264605274138) (lf 84023517546408279781031942)) (node (lf 11732696719070832476190) (lf 100067638165556) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913148743045081579550) (lf 8855401035659521736776) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178801) (lf 1130525565012131902) (lf 3178801) (lf 3178801))) (node (node (lf 99517413499043) (lf 12482723864) (lf 7010591507102250238000) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 136354072559706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738633) (lf 9150566962934502342742) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227993) (lf 6789149491433807593480) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1409359877) (lf 136348770959384) (lf 7969786150348663422988) (lf 1409359877)) (node (lf 12819243183) (lf 1080989262411497496) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 8412634130898297126964) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1130525561656688652) (lf 2007253) (lf 2007253))) (node (node (lf 1433739) (lf 954857688331354156) (lf 8191237155624174780436) (lf 1433739)) (node (lf 105015642841239) (lf 963882476215304220) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603545) (lf 100064014712886) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 1130534359360454692) (lf 3178765) (lf 3178765))) (node (node (lf 10330573028832560988180) (lf 1117009264881107028) (lf 7969786163542802956324) (lf 10330573028832560988180)) (node (lf 1515697) (lf 117659958689846) (lf 1515697) (lf 1515697)) (node (lf 6778806339) (lf 1080973869248757832) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 134703731048522) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912192639614982) (lf 1026915279751708696) (lf 1071957873766481976) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 7822230229749414133804) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1026940570264436826) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 7969849198544423469064) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 116557561364508) (lf 972854491232124940) (lf 11074183301)) (node (lf 16174686383) (lf 13422362652) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 981883683269722164) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130522263658627092) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 963869282075574283) (lf 6493992586751244533782) (lf 10134659219)) (node (lf 1405154423445291032) (lf 117656200593436) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14564368585) (lf 8855392020763685584954) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 1130507971483648042) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 119856096591962) (lf 7231952430489609371686) (lf 15944730714125)) (node (lf 55531042054213) (lf 112163608428616) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1026932872340865100) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 5460866824533992112136) (lf 3342661) (lf 3342661))) (node (node (lf 90068884532267569981440010) (lf 900819985864507416) (lf 107759119499332) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 7822320301741961707564) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332567638062) (lf 1080989263351119972) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3342703) (lf 972852293282758664) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205138888510980100) (lf 12214919222) (lf 675621314945531924) (lf 9740205138888510980100)) (node (lf 12550824099) (lf 94566456066076) (lf 12550824099) (lf 12550824099)) (node (lf 121510330785989) (lf 7896044233139708969014) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056413) (lf 1130525562327777302) (lf 2056413) (lf 2056413))) (node (node (lf 83418980732527781374738436) (lf 100064887291958) (lf 8781505945485701529622) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 131949851967516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 9150666026733141884986) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 1130525564072607792) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 136348771008632) (lf 8781559997477323096102) (lf 11476967587)) (node (lf 117111478853765) (lf 119860995244116) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 981901275455766612) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 666607516339306504) (lf 3490125) (lf 3490125))) (node (node (lf 1351104630041640972) (lf 963880277192015896) (lf 122052770775120) (lf 1351104630041640972)) (node (lf 44535388921925) (lf 954857687458938924) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583965233) (lf 1130493675550572552) (lf 7583965233) (lf 7583965233)) (node (lf 3187075) (lf 8191020978444014092300) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 100064618266635) (lf 6272568601973985820684) (lf 548869)) (node (lf 95119232770189) (lf 109959619084312) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 1026915280154820652) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175186096) (lf 1130507969201946632) (lf 16175186096) (lf 16175186096))) (node (node (lf 13422895238) (lf 13422911560) (lf 6493992585651732906004) (lf 13422895238)) (node (lf 1387139475112869908) (lf 963869282075574300) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307415701) (lf 7527172402059630149686) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 1130496975293464602) (lf 1941725) (lf 1941725))) (node (node (lf 116558232961156) (lf 963872584167505978) (lf 82468741365782) (lf 116558232961156)) (node (lf 1548475) (lf 109962706092076) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 8043699260418551283784) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 1130514569493037112) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 117653515763736) (lf 7010591503803715354666) (lf 15235080355)) (node (lf 125908377182341) (lf 136353669906516) (lf 125908377182341) (lf 125908377182341)) (node (lf 135255434215590) (lf 8855473099850629562452) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342673) (lf 7010438362724686807048) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 116557292929048) (lf 7453223273088327909388) (lf 1335431)) (node (lf 3288719399) (lf 1117009263874179096) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 9150404814656219037748) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1130494775330652172) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 16107233392) (lf 7453313349478921994260) (lf 112711552835717)) (node (lf 34638441930775) (lf 1080966172666970140) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 963870384271835190) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3252619) (lf 1130504672546062372) (lf 3252619) (lf 3252619))) (node (node (lf 117659959222406) (lf 981896878281670732) (lf 7010528444612839030810) (lf 117659959222406)) (node (lf 12819292335) (lf 119858847760436) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 9150566955237920948296) (lf 14967070927) (lf 14967070927)) (node (lf 3326257) (lf 1130522266879852612) (lf 3326257) (lf 3326257))) (node (node (lf 125905692565637) (lf 14630469656) (lf 96762392526896) (lf 125905692565637)) (node (lf 57729259987013) (lf 15301853284) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 1035945569153761366) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 765686708141637640) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 98965106622492) (lf 828739301948194828) (lf 4630618117)) (node (lf 12819226791) (lf 126452293746712) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 7896161325630509187124) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 1130493676355878932) (lf 8121147479) (lf 8121147479))) (node (node (lf 113261375733894) (lf 1116987274648551468) (lf 81370840350740) (lf 113261375733894)) (node (lf 7010591510958326464662) (lf 963886874261880860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 8486403096093294919738) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 1130507971215212582) (lf 3326221) (lf 3326221))) (node (node (lf 50029859659795) (lf 117657073172566) (lf 7969822192339821985828) (lf 50029859659795)) (node (lf 5033746499) (lf 131953610063926) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1117002667207360584) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 1130534361910591562) (lf 3522875) (lf 3522875))) (node (node (lf 819750800901554310) (lf 94566456066072) (lf 8781623057767711047736) (lf 819750800901554310)) (node (lf 57730333745161) (lf 8412535047308448284716) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574827) (lf 119855224012890) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457383) (lf 882780300735184904) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 126452897726492) (lf 1071933684510752780) (lf 73735)) (node (lf 3959857203) (lf 868380) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1026919679543509044) (lf 14698569875) (lf 14698569875)) (node (lf 8121032761) (lf 1130488178931875862) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013723795) (lf 1080962875944468532) (lf 6494019608349008805910) (lf 12013723795)) (node (lf 136351858475188) (lf 1080989262411497500) (lf 136351858475188) (lf 136351858475188)) (node (lf 1794139) (lf 981886980462428218) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 1130522265135022122) (lf 3408153) (lf 3408153))) (node (node (lf 2080595991) (lf 126452897923174) (lf 8191183122324250886182) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 126457259802696) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 1117004865827848268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 7231754255613330292744) (lf 3293511) (lf 3293511))) (node (node (lf 783720904639398026) (lf 1026920777309929496) (lf 111057654333510) (lf 783720904639398026)) (node (lf 99740291233317385855918090) (lf 900814491930394668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235950) (lf 9150666050922397696102) (lf 131957436235950) (lf 131957436235950)) (node (lf 3473779) (lf 6051198665889813790732) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548875) (lf 9328361496) (lf 7453160222693544607756) (lf 548875)) (node (lf 130304007577765) (lf 1026932871938015256) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 1035922480751755308) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 134699301863432) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 14228217940) (lf 7969732111551181389844) (lf 352267)) (node (lf 101716973740197) (lf 98963160465436) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 8412634131997808754742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523735135) (lf 1130511268944838682) (lf 8523735135) (lf 8523735135))) (node (node (lf 116560313360516) (lf 102263910383674) (lf 7969903249436533407766) (lf 116560313360516)) (node (lf 1548461) (lf 119858310889516) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 918844283602698312) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 134702523285560) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 7113768984) (lf 7969822195638356869162) (lf 1351717)) (node (lf 8412670170696942895236) (lf 14362165334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 116556689129556) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 7969669054559328321544) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 117657073008664) (lf 6789167508031340363788) (lf 1597579)) (node (lf 4228243499) (lf 117654858416152) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 837768495193604148) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1130507969470382092) (lf 2056371) (lf 2056371))) (node (node (lf 112161729912970) (lf 16644137080) (lf 828743702276407316) (lf 112161729912970)) (node (lf 93696104730989123407855638) (lf 954873077803057180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 9150611981338590085174) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 134701180911652) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301641) (lf 963886877550231636) (lf 909811794104107034) (lf 31337759301641)) (node (lf 1564861) (lf 131953475846196) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 8855464086054305038408) (lf 1827037) (lf 1827037)) (node (lf 3473717) (lf 16442327110) (lf 3473717) (lf 3473717))) (node (node (lf 1026915284114751620) (lf 16107044888) (lf 8781505964177399201848) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 15436071014) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 1080981565830152278) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3318163) (lf 828737102924939272) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 100064886702108) (lf 828739304229896204) (lf 9463472261)) (node (lf 1369121227842879504) (lf 1117024657037197336) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 954862084163272756) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1103483073708097556) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 819754097556504628) (lf 972858889278717972) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 116555346771996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495359512) (lf 900822188511789114) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260687) (lf 137999850012710) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 117657073336406) (lf 90166933372964) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 116560715481146) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 9150539935839179931724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 16845176912) (lf 3277119) (lf 3277119))) (node (node (lf 8486322024707295297670) (lf 1026919677798285336) (lf 104460584534078) (lf 8486322024707295297670)) (node (lf 14497161412) (lf 7527109346167288709164) (lf 14497161412) (lf 14497161412)) (node (lf 69826572574767) (lf 1035953265735155812) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391851) (lf 74773770584072) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 136348502523932) (lf 6272568606372032331796) (lf 1122439)) (node (lf 12282405043) (lf 837764092583575580) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1080962874132480052) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 1130500273559961622) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7748434236364146507923) (lf 954863182198259723) (lf 828744799506333718) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 1080990361923141660) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 9150611983537613340730) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 1130504673351368752) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 136348770959466) (lf 855775195645329446) (lf 6375596055)) (node (lf 117111747289283) (lf 116561923440716) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 8043744303011894837332) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 8190984947447971807240) (lf 3162443) (lf 3162443))) (node (node (lf 1417261) (lf 100064014286872) (lf 6979977286) (lf 1417261)) (node (lf 981897982156300482) (lf 8486421102795223040044) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584211049) (lf 131949851967594) (lf 7584211049) (lf 7584211049)) (node (lf 3375481) (lf 6789068428839538032652) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106622488) (lf 6051225687487578062860) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 1117004865827602456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464516) (lf 1080958477025542188) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1666396739890462770) (lf 134699302060040) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 15301959780) (lf 7969741118750436147220) (lf 1400971)) (node (lf 103915996881045) (lf 918834384642424860) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 7896161326730020814902) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884494345342271550) (lf 1130522264061280282) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 84022336846697872777953286) (lf 102263642112058) (lf 1071939182069088278) (lf 84022336846697872777953286)) (node (lf 69823216705583) (lf 131952938975276) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 9150539933640156676168) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375405) (lf 1130514569895690302) (lf 3375405) (lf 3375405))) (node (node (lf 10773132750418740527108) (lf 11543085080) (lf 882798992432857130) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 126458467762266) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 8412697199984778100822) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408215) (lf 6493992579054663139336) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 131950455947288) (lf 765688909446594572) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 1080983764853276696) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 9150485879449511854132) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 137998105182220) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 810742500255236140) (lf 7453367392674450538516) (lf 647199)) (node (lf 105015777091751) (lf 1117002666804314140) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1035927978309894198) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 1103503965503078436) (lf 3260681) (lf 3260681))) (node (node (lf 48929945329673) (lf 1035944471588290644) (lf 7969759141945038684196) (lf 48929945329673)) (node (lf 12685090993) (lf 109963377180726) (lf 12685090993) (lf 12685090993)) (node (lf 1859683) (lf 8855473093253559795784) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 16442523718) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 954857684640038936) (lf 8781532985775163473976) (lf 1368103)) (node (lf 48933703852101) (lf 136355548954736) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177933) (lf 1117010363788755030) (lf 16175177933) (lf 16175177933)) (node (lf 3391845) (lf 828737105206640648) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 112159514787868) (lf 882782498147827724) (lf 10000375941)) (node (lf 1369155862660497424) (lf 12080021532) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430150867) (lf 9150548929844295155764) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 137998641971220) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 954862086109429812) (lf 7969687076654419230742) (lf 1543675923)) (node (lf 66524279136309) (lf 981902372551442460) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 9150503897146556252218) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 1130534359494672422) (lf 3195157) (lf 3195157))) (node (node (lf 119859250946186) (lf 1117012563415990362) (lf 765703203097755686) (lf 119859250946186)) (node (lf 55531042021443) (lf 131953878499386) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 963882478899740748) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 138003608305758) (lf 3178821) (lf 3178821))) (node (node (lf 90067113590792198824411146) (lf 1116991671687872536) (lf 107759119417412) (lf 90067113590792198824411146)) (node (lf 14497161352) (lf 9150422824656682041388) (lf 14497161352) (lf 14497161352)) (node (lf 69826438291535) (lf 1117018059967381604) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539307) (lf 999873890375827464) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40133852274697) (lf 11543863340) (lf 7453160227091591118868) (lf 40133852274697)) (node (lf 12550856883) (lf 1035922479140667420) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 1080962875072053300) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056411) (lf 1130514567211335702) (lf 2056411) (lf 2056411))) (node (node (lf 46732801155093) (lf 100064887128118) (lf 828744801788035094) (lf 46732801155093)) (node (lf 105015911276715) (lf 136347495776284) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1035930177333149754) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 134701986218032) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 131950456062064) (lf 91264834388006) (lf 2885984291)) (node (lf 125907840344261) (lf 136353133035596) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 963886876946251860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 6789068426640514777096) (lf 3375437) (lf 3375437))) (node (node (lf 26941055082509) (lf 1080966172666970136) (lf 999910174259544138) (lf 26941055082509)) (node (lf 981896882577490058) (lf 8412670155297269645356) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856716849) (lf 1130484879457419272) (lf 62129856716849) (lf 62129856716849)) (node (lf 3473785) (lf 7453151215494289850380) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 109960223064088) (lf 6789095450437302304780) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1026937269984591896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 8412535051706494795828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1130484879725854732) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 868359) (lf 7969786154746709934100) (lf 80999653353768227677749252)) (node (lf 9002857884217955877012) (lf 100062672109596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 954863185017077814) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 1130494776941264932) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 1080973871060746312) (lf 6789149501329412243482) (lf 118209782145171)) (node (lf 11732696719070564040734) (lf 109963242962996) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913288357382577569822) (lf 9150548940839411433544) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 138001460822078) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565667) (lf 13422362648) (lf 7969822198936891752496) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 14630764634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 981902374967394390) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 747672309632122888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 9060728856) (lf 8191147079233580695564) (lf 2483101701)) (node (lf 16040468655) (lf 1117018059967332376) (lf 16040468655) (lf 16040468655)) (node (lf 130856783569098) (lf 8486421107193269551156) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007221) (lf 1130534357749841932) (lf 2007221) (lf 2007221))) (node (node (lf 1695883) (lf 963864887586111532) (lf 882786897804951572) (lf 1695883)) (node (lf 100617327796375) (lf 1026932871938015260) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 9150666024534118629430) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 1130496976098770982) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 116557293273172) (lf 792723701350400036) (lf 1269787)) (node (lf 104466222612656) (lf 119858981978166) (lf 104466222612656) (lf 104466222612656)) (node (lf 7181492323) (lf 1117002666804592712) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 138002265931850) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912193109417990) (lf 1035922479140667416) (lf 909828285167910968) (lf 10847144912193109417990)) (node (lf 57729259970569) (lf 810742498040643628) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 1035947768177016922) (lf 15906480301) (lf 15906480301)) (node (lf 3539301) (lf 882780298453483528) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 117656804573212) (lf 7969903243938975268876) (lf 13221666949)) (node (lf 16174686381) (lf 14227767324) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 8486529193584326639668) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 1103503964429336596) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 963869285632622644) (lf 7969732112650693017622) (lf 10403094675)) (node (lf 12416639157) (lf 119853881704476) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 954865384040333370) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 1130511270018580522) (lf 3227927) (lf 3227927))) (node (node (lf 156132597514260) (lf 1117018060974129252) (lf 828753595599355942) (lf 156132597514260)) (node (lf 55531042086981) (lf 116561655005256) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 9150611993433217990732) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 5534653800828964536328) (lf 3162439) (lf 3162439))) (node (node (lf 102816082665643) (lf 918834384642424856) (lf 972885278631592004) (lf 102816082665643)) (node (lf 58829979639883) (lf 7896107278036934131756) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 1117018060370149476) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3482023) (lf 999873891047030792) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 12214951990) (lf 6125012668180596998164) (lf 9740205143287027277830)) (node (lf 12550824083) (lf 819754091852234780) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 8043618185729653817398) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056381) (lf 137998776467478) (lf 2056381) (lf 2056381))) (node (node (lf 83418980840614172431630340) (lf 918836587893719098) (lf 882787995034877974) (lf 83418980840614172431630340)) (node (lf 9224227824150620029082) (lf 136347898544156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1080966173606936634) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178789) (lf 134701986414640) (lf 3178789) (lf 3178789))) (node (node (lf 12013838499) (lf 229400) (lf 972868785957175334) (lf 12013838499)) (node (lf 125907571875973) (lf 125358553464916) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1026937270387376212) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539277) (lf 666607517010395144) (lf 3539277) (lf 3539277))) (node (node (lf 1351106279510409228) (lf 981894675969933336) (lf 130849266532432) (lf 1351106279510409228)) (node (lf 44535388921869) (lf 8412679162496524402732) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 1130494775062216712) (lf 132507192107185) (lf 132507192107185)) (node (lf 3219847) (lf 666609717644263436) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 117656804573195) (lf 6493929530858903093260) (lf 155655)) (node (lf 130303739125925) (lf 954875276826345496) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 9150611975841031946284) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175169712) (lf 134699301781512) (lf 16175169712) (lf 16175169712))) (node (node (lf 13422895236) (lf 13691314252) (lf 6789140490831622602772) (lf 13422895236)) (node (lf 11363446580124630417428) (lf 981883680853491740) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510330671253) (lf 9150485880549023481910) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 1130500273828397082) (lf 1941693) (lf 1941693))) (node (node (lf 116560313360530) (lf 981886982677020730) (lf 972859988790263830) (lf 116560313360530)) (node (lf 12685107381) (lf 112161729380396) (lf 12685107381) (lf 12685107381)) (node (lf 1810645) (lf 8486421118188385828936) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 138001057972280) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 119852807454744) (lf 7231952432688632627242) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 14228111444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135255904018598) (lf 1035944470984310868) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375445) (lf 7231799291609604079624) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 116553869885451) (lf 7969732107153134878732) (lf 1597575)) (node (lf 4228259887) (lf 116556688949272) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 819754096684089396) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1130496974353940492) (lf 2023603) (lf 2023603))) (node (node (lf 94567463469188) (lf 16107266160) (lf 828743700665794580) (lf 94567463469188)) (node (lf 31339772698647) (lf 1116994970222805020) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 981884782781349942) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 1130507971080994852) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1117004866834595916) (lf 8191120065332397817882) (lf 13745439023113)) (node (lf 105015844192430) (lf 125356405981236) (lf 105015844192430) (lf 105015844192430)) (node (lf 14967038159) (lf 981894678385999944) (lf 14967038159) (lf 14967038159)) (node (lf 3375413) (lf 1130525565414785092) (lf 3375413) (lf 3375413))) (node (node (lf 125906229436549) (lf 15301640216) (lf 96764003139632) (lf 125906229436549)) (node (lf 40136939708425) (lf 15435907174) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 8855473100950141190230) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162463) (lf 765686710423339016) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483200005) (lf 98959536390155) (lf 7453313345080875483148) (lf 2483200005)) (node (lf 16040452263) (lf 131948912394264) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220432) (lf 8043735278220454035508) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 1130494775867523092) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 909808493958610964) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 981901273039798300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 900822187169611834) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 1130511269750145062) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1080981567373705302) (lf 828752498369429540) (lf 50031738740763)) (node (lf 13624713411) (lf 136351656640566) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 8412670172889455689804) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 138003205521488) (lf 3162431) (lf 3162431))) (node (node (lf 1035923583015338118) (lf 900818886352863256) (lf 1071957873766760504) (lf 1035923583015338118)) (node (lf 99135754527527676485877828) (lf 819749697295401004) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856929871) (lf 9150666044325327929434) (lf 62129856929871) (lf 62129856929871)) (node (lf 3309929) (lf 74772159971336) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 9329000476) (lf 1071933684510949388) (lf 188423)) (node (lf 3557187619) (lf 16107044892) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 8855473082258443518004) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 1130493676490096662) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161207443) (lf 98965107228724) (lf 7010528442413815775254) (lf 14161207443)) (node (lf 1531963) (lf 1117018059967332380) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 8855419042361449857082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522841) (lf 1130525563669954602) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 126452293746699) (lf 828753597881057318) (lf 4228112411)) (node (lf 112713432342723) (lf 131954818023496) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820014244) (lf 112158642618444) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342663) (lf 630578719320277000) (lf 3342663) (lf 3342663))) (node (node (lf 837765199746654346) (lf 1035927976698888216) (lf 1071967769371164742) (lf 837765199746654346)) (node (lf 99740291233317385788735498) (lf 7822338316140471222316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 1080990362862747750) (lf 131957436039342) (lf 131957436039342)) (node (lf 3506547) (lf 6124985642184786214924) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 1105944) (lf 675616915288408076) (lf 286739)) (node (lf 130304007577741) (lf 1035940071326973976) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1116987273641803820) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 137997836746760) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 14362402902) (lf 8191093040436098662420) (lf 614411)) (node (lf 101716973740181) (lf 1080962874132037660) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 918834386655871030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523735103) (lf 137999044624410) (lf 8523735103) (lf 8523735103))) (node (node (lf 1237015) (lf 1080966174479351866) (lf 82470352060438) (lf 1237015)) (node (lf 12685058221) (lf 125355869110316) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 7896161336625625464904) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 1130534360702631992) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 131948911755288) (lf 828755796904312874) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 131955757547606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 9150666041026793046100) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 675614717875765256) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 119856096296984) (lf 7010528436916257636364) (lf 1335443)) (node (lf 7449468971) (lf 1080981565829988376) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 7527172400960118521908) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 137998105100300) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 1106046) (lf 7969849205141493235732) (lf 253969)) (node (lf 93696104703966975552176150) (lf 963880277192015900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068054) (lf 1026920779055136822) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 137999715794980) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 963886877818667092) (lf 6789149506826970382372) (lf 48929945346057)) (node (lf 12819308721) (lf 136351522422836) (lf 12819308721) (lf 12819308721)) (node (lf 1827033) (lf 9150611991234194735176) (lf 1827033) (lf 1827033)) (node (lf 3506485) (lf 16844980294) (lf 3506485) (lf 3506485))) (node (node (lf 1026919682161262724) (lf 16643981336) (lf 7453367412465659838520) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 16107044970) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630361895557480490) (lf 117656200757334) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342687) (lf 7453313342881852227592) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000343173) (lf 102263909990428) (lf 7231979437793722482700) (lf 10000343173)) (node (lf 1369155862660497452) (lf 131949851967512) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5839167571) (lf 8855392017465150701620) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1130504671472320532) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 900818890580885556) (lf 81370840432660) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 1080980466318344220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 8043699252721969889338) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 1130522264866586662) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 1035947770123173978) (lf 90166933454884) (lf 120409073868947)) (node (lf 15235375299) (lf 119859250413626) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 954875279644983372) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309887) (lf 138004682096720) (lf 3309887) (lf 3309887))) (node (node (lf 1400875) (lf 1035926877187244056) (lf 107757508804676) (lf 1400875)) (node (lf 118760746287240) (lf 8043618180232095678508) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438324327) (lf 8855473108646722584676) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441003) (lf 909801896888844296) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 136348770959388) (lf 6789077440436839301140) (lf 1237127)) (node (lf 12550840499) (lf 918828887084204060) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 1116991671688314932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 1130504671606538262) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220629) (lf 954863185889493046) (lf 7453313350578433622038) (lf 1220629)) (node (lf 1414164371814629402) (lf 1117019159478976540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 1026922978078392378) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 1130507971886301232) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 9329164394) (lf 8781505954281794551846) (lf 6375858207)) (node (lf 125907840311491) (lf 117661435084876) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 963886875604074580) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 630578721601978376) (lf 3195211) (lf 3195211))) (node (node (lf 26941055131685) (lf 954865381221548056) (lf 118754235842630) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 918828889097732140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913489) (lf 136347898544234) (lf 62129856913489) (lf 62129856913489)) (node (lf 3408249) (lf 7010429357724455305228) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 98965375057944) (lf 6125012663782550487052) (lf 1106053)) (node (lf 8707709976289488486564) (lf 112158642372632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 1116987274044571692) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 137997836943368) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 15436144742) (lf 6494019607249497178132) (lf 1663115)) (node (lf 9002857885867424759972) (lf 954863182198259740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 8412670160794827784246) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040505) (lf 1130525562596212762) (lf 1040505) (lf 1040505))) (node (node (lf 84023517438318590189256710) (lf 102263910547514) (lf 6272631660065350516762) (lf 84023517438318590189256710)) (node (lf 69823216705567) (lf 136350985551916) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418591) (lf 954873080621727816) (lf 69825364418591) (lf 69825364418591)) (node (lf 3457325) (lf 138001460625470) (lf 3457325) (lf 3457325))) (node (node (lf 10773348923200854310916) (lf 12080021528) (lf 8781559999676346351658) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 14630600794) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 981902373625217110) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424599) (lf 6789140484234552836104) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 131950724382744) (lf 6789194529629104635916) (lf 1089541)) (node (lf 11879702699) (lf 1117012562409111576) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 900818889976905780) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1130522263121756172) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 819749699509993516) (lf 882786896194338836) (lf 647215)) (node (lf 105015777091735) (lf 109959619084316) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1080963973644107830) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 1130525563267301412) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846101) (lf 116557561544788) (lf 765702103586127908) (lf 48932092846101)) (node (lf 1548473) (lf 112162400469046) (lf 1548473) (lf 1548473)) (node (lf 6913040483) (lf 9150620998433449492552) (lf 6913040483) (lf 6913040483)) (node (lf 3178809) (lf 16845176902) (lf 3178809) (lf 3178809))) (node (node (lf 10846928735012479320070) (lf 963864884028997656) (lf 101160439038008) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 16107159664) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 8855464095949909688410) (lf 16175177901) (lf 16175177901)) (node (lf 3424613) (lf 8781478916191355863048) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 116557292929052) (lf 8191237151226128269324) (lf 11074117765)) (node (lf 1369155862660481040) (lf 12214255644) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14698586323) (lf 8855419039062914973748) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 1130514567077117972) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 954862082686615563) (lf 8191048005539336503318) (lf 1812111379)) (node (lf 66524279136281) (lf 1080981565829988380) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885015) (lf 918836587021303866) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 1130500274902138922) (lf 3227925) (lf 3227925))) (node (node (lf 981886983751221386) (lf 1117012563684425818) (lf 6789194543922755797030) (lf 981886983751221386)) (node (lf 46734412161093) (lf 136351925076026) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727093284) (lf 9150566957436944203852) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195205) (lf 1130534363252768862) (lf 3195205) (lf 3195205))) (node (node (lf 90068884478223274941366282) (lf 98964502642712) (lf 972885277557784644) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 837764097147093036) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 125352782151780) (lf 69826438291503) (lf 69826438291503)) (node (lf 3285391) (lf 74773770665992) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 12080701492) (lf 675621313334919188) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 94565113888796) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 1116991672091082804) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 137998776270870) (lf 2056379) (lf 2056379))) (node (node (lf 46732801187861) (lf 1116992772475125814) (lf 8781478923887937257494) (lf 46732801187861)) (node (lf 105015911276699) (lf 8456585244) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 1080966172667363386) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473693) (lf 138000521101360) (lf 3473693) (lf 3473693))) (node (node (lf 2886000675) (lf 131950724497520) (lf 91266445000742) (lf 2886000675)) (node (lf 112713432342661) (lf 13691240524) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 8855419056655101018196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 7010429355525432049672) (lf 3440973) (lf 3440973))) (node (node (lf 1351106279510458404) (lf 918844280247222296) (lf 1071967769371410506) (lf 1351106279510458404)) (node (lf 981897982089117834) (lf 954857686116761644) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584161873) (lf 1130485978969063432) (lf 7584161873) (lf 7584161873)) (node (lf 3506553) (lf 666609716033650700) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 109960491499544) (lf 7010456379322219577356) (lf 1597573)) (node (lf 8707709976289488437388) (lf 1035944469373550616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 8486322028001467220020) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007219) (lf 1130485979237498892) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 1106026) (lf 7010591491709087449108) (lf 81000833945388945089052676)) (node (lf 9002857885867424645268) (lf 1080963973643681820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 8043744286519220420662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1130496975964553252) (lf 3187075) (lf 3187075))) (node (node (lf 100065692762246) (lf 1117002667811340360) (lf 8191102050933888303130) (lf 100065692762246)) (node (lf 96114251522628260181950494) (lf 112162266251316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382309134366) (lf 963880279876485192) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244337) (lf 1130534361105285182) (lf 3244337) (lf 3244337))) (node (node (lf 125906229436579) (lf 13690830872) (lf 855780690921766960) (lf 125906229436579)) (node (lf 1646665) (lf 126459138850916) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 1026938369899003990) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391835) (lf 747672310303211528) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 9329164312) (lf 792710507210866700) (lf 4630585349)) (node (lf 11745452199) (lf 125352782102552) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 918833287144243252) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 1130485979774369812) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 981879286095626284) (lf 81369229738004) (lf 1433735)) (node (lf 105015642742935) (lf 1080976068271767580) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 1080963974583681078) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 1130500274633703462) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 116557561708628) (lf 7010591500505180471332) (lf 32437673631771)) (node (lf 1597507) (lf 125356540198966) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 109959619362888) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 1130525565817438282) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952352403462) (lf 94565113888792) (lf 7969903268128231079992) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 9150395803058917769260) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080994217999302828) (lf 8855473103149164445786) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3359079) (lf 7453367386077380771848) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221798021) (lf 117653515763723) (lf 8781559983183671934988) (lf 13221798021)) (node (lf 131953275027628) (lf 14362001436) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430134467) (lf 1026919678201331764) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 1130525562193559572) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013707411) (lf 981883684142137396) (lf 6789149499130388987926) (lf 12013707411)) (node (lf 136901614297269) (lf 1080983764853276700) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 8043744288718243676218) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 138000118366250) (lf 3277079) (lf 3277079))) (node (node (lf 156132597514252) (lf 125353386295396) (lf 7453313359374526644262) (lf 156132597514252)) (node (lf 55531042021381) (lf 117661166649416) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260036) (lf 1026932873683042380) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211591) (lf 6051162634893771505672) (lf 3211591) (lf 3211591))) (node (node (lf 102815948431523) (lf 954863182198259736) (lf 1071964470836527172) (lf 102815948431523)) (node (lf 58829979607107) (lf 8412616112101741101100) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 1080990361923174502) (lf 132507192058063) (lf 132507192058063)) (node (lf 3359091) (lf 1071931485487693832) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9195012228) (lf 12482723847) (lf 6789095454835348815892) (lf 9195012228)) (node (lf 1482805) (lf 900818886352863260) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8486340043499488362550) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 1130534358420930582) (lf 2007277) (lf 2007277))) (node (node (lf 117110136283283) (lf 954865384644313146) (lf 7453367393773962166294) (lf 117110136283283)) (node (lf 9224227824150619963546) (lf 98967589650476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1116994970625966138) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 1130534360165761072) (lf 3195173) (lf 3195173))) (node (node (lf 15235063971) (lf 109955994845208) (lf 6789194546121779052586) (lf 15235063971)) (node (lf 125908377247941) (lf 126458065109076) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255904018658) (lf 8855464092651374805076) (lf 135255904018658) (lf 135255904018658)) (node (lf 3178833) (lf 7969660047360073564168) (lf 3178833) (lf 3178833))) (node (node (lf 97318390292645) (lf 109958276907032) (lf 1071975465952804952) (lf 97318390292645)) (node (lf 42336231399437) (lf 9150548925446248644652) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175186156) (lf 1130496974085505032) (lf 16175186156) (lf 16175186156)) (node (lf 3416479) (lf 8781316788803793485836) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p37894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0471a931181a210a4983425384a602e2980c16525ae388277cc1f10cf22c4c58c85c50c022c52776cb030e6e0cc412286771c520c9c15082bf262239b40338eed045e023477b80cb08524b5c743930101b202e436586a50dba0454098852f1df14c46736822f011a3bec21a931125ae3a1a988c16d00ce03649889314a62f013c03f531582da019c08d849d1de14c4e0279220a6231b7435286cb0172032c77b5309a61202e2987c7eb0db94c3636e930b8fd61b2a984c6cd1d4b491408a4737848a3a9439b5307817217d4129c6cf04a64c163538722a6074aac74b816d1cc94aae0b281691cf53c1e00283989d4b05e40388e678c5218842bf81c69c97022c0468e849c8b03440668e0e8e6f091404892ab00e22c0c33e86790cee18b430c8217064e0a8415a82bf052e031496b92af1d4a391457f8e4b05023b647378eed1d1208bc39b4e4b9c9638fc72082290e6f0594045842100ce036495a80d11cb21cdc7834e459cce3912752cea51cce4b2c0f793019d0e059473652cb9d0a05947354e679cce05947404ea58cfa19e410b92af25963a9472252cb9d0e3a847368eed1c96036439b52af81224aba39bc067050204a416d81150db21cda752c09103de3a147358ed900ce0364053803700aa013472492cb1bfd391633e8679042e02447508e671d023a9406c80a700ce00dc02a804d1c8a37ec965c12925951b663fd86d8a5ff01c403f52fd80ee02e4958d2b10d5d4bee24e811a8ddb1f5c37652f9842e029a975c67703a22d642e78b50a55719dc97c4b038cfa19e433b8b0325d6024495592f3048a0ccc10b92f9830207aa979d2ab1d763b540b98069160607b433e86790cee4bcc05780b306663bfc10b8241064e4bde15092eca5e74bcc1998efea5eb013491752f3a5563b549758091160607b433e86790cee092c10b824103d600bc94b8e9b01164bcc97780d11e9d4bce33b824125d602440f5802525e3108406252ef844a4b4e03492b4a5574bac96b8e9b25560a84581820b1dfe4bbc70c80cd00ca08147758223011a02440f6832506624b4c97880c50d3e108438192b52572059476a82bf1cfd4bc6066871b04994aae9758b0304163bfc9778e19019a01941028eeb044607b433b92ab064e0cc41228f0f1daa05dc126871b0e3e1a7c35287030d6606dc1538e7f023e036c731803b026601da977d2eb00ae48ba976c24d249e06da975cb0325d30ccc97252e78ffa1baa972c67d0cf219dc10d821f012a0904971c17b03d52c0e9618eeb06663bfc58181f11c7a02440f792cf1d754b862118f4ea43f0fe433a840b1e723ca47a7806b084a0d041d092dd1eae10dc2948493243d4b7e3fd875ca5bb1094035816925b702e4363869f0efe110a96cc6eb0ffa1b2296bc6770cea4b560498154a5a718b4310806f00e20b2c95552d181b6047a967c057014d4b3636f87d70e114b2e06692c9822a01dc36c87fb0d5d1b563fe86d4a58f014403f52c590061f7a961c677036702540d9523d812e48f2960c6a70e154afe026807e8f9b1ffc3e64b0390ea19dc5818675161a294c0aa9292a57b0adc08f52bb8e1602e435386cea56f19dc33a92b6836709040f341ab835600740d940b1816602c495cc177036d4ade0718158a56b093405c92b38e364ac63fd86c6a55f015405352ad88623ce2955c677017e0c9a954cb17254f1a5c58c52a580e20914951c17903894a862428108a53f01c41228179038d4a7633c86290c3201440298564a537007c01981a8a53319ec315861906f2122294bc6770cea4a560498158a527050c74d52918c760dcc2858488a50b4a1439d47f78c76134c33841858306061431a466d8c6e137c33646ad8d5a1fda947c14302b94a363f787298ffe1ca2945c63d2515127e3268393093d4a2e1368298a513195c31b82e10ce14a1e91f80348e67200c399528590061c9a941c45108e14a0608982ac8fc71f8c30a47358e6a0ab23cec6f50f171fcc3c546f38f3a200c379527f8c6e19ba93ec05b035949ee31b86530cde0cbc30244eb89d60bbc93cc7a50f621d0a3d0c8030f391e5e31b866c8d571e5c27486ab0f4149de24f92758f0e1e4e4018792a4e719dc17e82ff04f60792938c249018949be142926d8dea1cae3f9872aa4d7096c062526988a613aa933c02f00621522932c18904860792931c1130941498611f81e4a4bf18e42af86850911497625b925b889e11ba92cc01b00620e2292bc2fd249a02540bd824103c9495606d8102875f0ebc7e983ab1f910ebe9248fd7075e3f1a929c103005e06ba928c251249f1c0c3fd871a860319dc1848300a49b19dc18047478ff61d1a925c30d0d1549261df83a91f99491e3b192458fae1b7a921c30704de0a5a920c0bd018200d291fc17d02fe18d291ec43707ed48ee1498102a47317fc3039237847a48d621d80c4a467142420d52318846111a917c06d00fd48b603683cb010148ae3fd87a6a453036c08252278a12107a339c4e10ce5489631b8672a44719dc67c522180da020a90fc397243b110c90dc75d24331fec3bf44b18962189425552179c16139c70952158a5a1a2a909c1a7033e00d2908c24303cd483e1ed85aca41b1fbc3dac7ff0f69482e315861d0b7a4826284868aa40f0f6c276480190062002902c0eb02a5480e22c845b006948060c0823f0399) (ReplayFast.packedGroup 6 0x4f6e0bb87fea7b310c474752b3a56609529ebc3ad08914f1e9e38233046a3b129e3ced504623c7a95dc573278d1ffe95d81b88fc31ffc3f08614a7ab4d2c78d53d382ee0bac0f681d4a477016c91d53d185d60c629e7c5690bd14f3677593a91d754f2e11682231ddd4f2611a8eeaa78f0e9c1cc53158ad2071a964c0650dc21eb438581b7001e000c96446e180ca1adc3709314a55b10d4956530ba61606f29e2c7d70e991c4e3d68712a5c719dc7508ed7012a4b8a9e1c23d0bd14efe9df8e9aa75305ec9d453c18ec20e5a9dfc2eb1dd54ede0b3808b276d1d663f58758a77b08dc75e53bb8ea21d9a9dcc0910cee08040f353b78632052c3a787ad0ddd4a369469376a6774cec05c53b582f606a29d9c6c901714b6617580b925b2052a9d8c0b90892486436353af847a17fa9d6ced705d63bba9d5c09525a14ea633b809503fe07a29d3c6971bb54e9602d817903514e8e037811ea7430194063809d00f24e7e9aa86bea73b0bac0ea47f180e21fc29cdc08d03a94e662ef93978c5218842bf53958cfa19e433b821f043a4e4e11b81eaa5a319dc968473d8ffe1cf29c8c33b05914e3e3c2938d8ea21b12361c7130f5a1b0a9c5c09104164b3a9c1c3331d0d4d5e34b8c70a5a3060411f81eaa5634a8c4e88c4d01e62a32951d2a301e203d456652a3944203dc4c64c219cf61a4c73f4a6584720712450c0b9256201e244fc06d262d227603792d08d5b1ab43c747f184724a8a3cfd2d71d15055e04981568a271ffc3cf415582aa1fc474583311d12144c44f89ab025a04a49c841558cea228c33b81548fe3144c087867716a62ecc316862106220c4c5a1938b05911cee3f987f08a2719dc5a98bb3113e19f430c862d0c421cec5958a65271a0a6414b805b0a2638fc1898b4318420b2406d807f135604846fc81391d2a133c91445138e762cac316867d0c32299414c829700b603bc9c6867716a619d45cb8bb31142227c44e88a306664e3c9ab80db00fe3a1c4d5811f024237e41508325057e04e40668e831d2a08949c184a70e163a5c28a87ad0a26390636780b894cb1cec595867716a62ecc53283311c7f3a2c70f8e7094cb0c4c16e8b428e7719dc5a982650e7638fc1688285135603c45324e3f8cee228c33a938d1c8239940ac801b01ba26ac71f867b0c3218ac07a813702662e0473c8df7245a123a720c27f0c32188470f89ab05b22ec433884dd170203d472080db020d1cee39887530f221cec9c689ab0cea2e5c30c862105b22ec433884b509ba2e0407a92828e772ecc33b8b530e4e200c39d936f16864e2e170938aa723390498b8df8a71f39949ab8e3ea71b39bc70f8e888f131ffc3c4538b8d2e2ec29c4c26505094e1e13282eea70b17d467b538380d219dc95c81b7263e3a129c0c6790c054dfe98e937d8ad209542f585e2a6f717ac2f253798d3637b29bbc26505054dd678a842f1e3d4dce34b8c6e9843387c049867d0c3219d431686210cee0b24610815705314dc604986750cee00ec729815781ba055a9b7c26906260bba9b6ce850b4a3a429b5c051245d485e90b8df88a2b051c28a8e968cdf0cc430c86210cde4aa29b4c67908764d3a97dc223044a3af277cc0671dce3b7c77c816d25f54d9e1a28014a6af037494b534f8c0e179a95ec06f25794946124822500d24bbc21085e90bce15a42f5925126394bae14981a89d4b006c03f45d59d4a01a43668709017217540df46a5a6ae4d3c713469f80d208a405c86cb0d4a1c1c363869f0e364c74977856925d62ecc2e48254a6cb0254120867703ce07b4977536382ee15cc0df536180d24ae40de85731dbd4d7e05c935da6164ae29adc7eb0e0d4d660938114a6af07d40f88e9ea6ab1fac359534d80d24d329a9c5a51d954c3603380b9261a046a9a8c8030e754d3e0f78e22a69b00ec03b534b8cee18b4310833105960c9a9a4cecb0ae63caa9a3c2a125714d1674185731d1d4b162a88615258a1eca9a1c7fd0e1d4c2e9858706a68317146e0533f9d96382c98e80cd24a14cf605c809f26771b1c3fd86baa673016405553378122013405353358cee33d42e28cf0a66719dc33a8dbf19e6050c576533180721a9c03d81b90d5e004c34f875d07313c1e21784331e551aa63b380b90d521b42353c7030e161a7c35386af0eca3c1a997c6a5265b1b2c05c532b9c8a08a433b86751c963a1476f8ee31bfe10cc2fa8dbf19e6051c994c0b90d8e1b2c34f86a50d5e1d84783cf0700f54c9e05c83990d964c963f58760a64708140f3532180d201ac7644ddf811a08a433b8675264210a42fa8ddf1b7e33cc0e882510e361a7c363870301724c740a38e82a64319d47668f2f263a10cc38586a70eca0e641cd834509263cf421b8528a63f05c40f5531d82ee06e2980c345093a0e72965c02f03d54ade0348677036e4ae40b88ed71ddb09040f54e1f81264ada39bc73725ca4b0c1228071160619dc1988e1f1dae389c76c82290112032419382a1057e39ac77c93011dda4b5c9654eed80ce4c6405c8dff0d961a94776931b8dba0452980c4291dc53be606980d9252e3a12776c12900fe013c7244e1f9dda2c0c39b92e5048a19e433b8327057e3be470f93010c0638d42fa8baf03a22d5298cc067019a04b405c86c70d961a7c35286af0dba4c5603b800102294c06033822f011a)) (q (ReplayFast.packedGroup 6 0x2cc95582bf1da20ccc77d9339a5721c0c35392dd8ff615a438d8eb7a5ba1792010c3ad0dc23cfc1a28423019e0084045806526be0e642b485e50bd63adc21180b90d8e1b243fd87fd0efe1c3c99c535f9e7e108c067808b00ca1d843f586cb01723ade111943c828b19dc19382a11e92033c045806525a207ac768817102f63adc01e807b0d5e1fec34e8015028a4d7aa25c6e11e660eb41a280bd0846033c010808b00ca059ca1a8ee7045a02e436386c90d961fec3fe87eb0efe1c3c3b083990ad217942f59339888a0fe41ed83fb07fa07647938e3b03da4ce2a1ac0650cee4b440f58ed102f608c4a108eb6a84b0194218932f00ca1d843838399074e4c747634723819a10c42b793ea8dc31c8c1248221018602ec27386750dc23c4c78a8f1707e60fe4a1346e18e46091c11e8221018602ec27381690116019433a86e1284a0fcc1fb83f9068e50d42b485e30bd6512c77b8f2f1e460334218803f074e507ea0f80b8a89705a40458065019e109ca1380b91e421b1c1dc87fb288b1dfc222543582d2022ca1a8ef71e5e3c8c0668431286f0e9c994543582d2022c03280cf084e509c9ed8ec8a84b019479e8ef31d96033c21381771e0b02e43ff86c70ad21fec2f1871b25b91b863918243017e05a437047238cea509478294250bce1c8c2738f15066619e430354258e4650942738169011619dc21084391e563c54a1b8f3d064e504c06782a101b212749868223286950962738169011619d433c94250bce511404b83f7004e49ac30354458cee3c5479e8ee1019e109c04a92d103ce3b2c12e93651de5509604580bd084210e478a8f3d1dc2033c9688ecb26ca50d2977c677012a07ac012943e8e4719d4391809728891c8e391822d284a139c0b4802101160194a098f3d01b2033c21380b90d8e1b2436587fb0ffa1fac3bf86eb0e1e1d840a5944b1e7a109c06780bd01823cac1d6931525de0752391c4e702d2022c33a81490e46025c21c802707ed513604b80c4a87f0254062542580de0084391822d287e139c0b4808b00ca3cf4067842701721b1c3fd877f284a512e2f385eb1e56512621380cf27ad509604584e71e7a033c0b48065084e02e436587eb0ec21b243fe870f0dd61b1c3fd877f00de02f479583ad262a0754977814b01a600449eac39726cf124c090531580ca05c4009817707324c5476552ef8cf619e40f692ef014e02b402c8414a5df3cf42138e310136110a391c4e702d2022c0a494330dc3509476f41499e7a109ca118f2a8043051c0a492ef00421b8412493671e351b8673d808b0cee4d9c78d832705424f54199833127563bec7858ee7019a04b411186e126321eb421087230bce4b762f582549e0b025ca2140218042022c33a8f05012e10e41f983f9289208841248f1725ba3c4aa24cf05288f025c33a94458872510e1fb9441804e0312a17c1ef0cdd3c1601084e725de051c045867728263c5479e8249064e109c150934b06660cc49d58ef31e0a3b849fcc2232631008627386750cee0baca1780250042009c05f80c103d64fe2977c149028e19dc03792ef26ce3c6c1248327057e3b441248677064e0a840328f49019e4d7ca1f8f3ea6bf3d24045842328824d7c77354419e92108c0459365287b0ccc77d5367811619dc1758ee7012a4b44121943303d63b4479f817102f608c475b803d1e920194067842301721b243fe86a126ce3cca977c06f285e50f4789824909ce051c04592ef286e50fe04b8439018950de79e8427286d4bbea1e806f285e139c0a392ef1dbe109ca198f3ca87b051c273806f285e10c4977808b0cea50dc04b843907e60fe4a1e82210492509c78b543d8116051c2738431286e025ca1dc439287301bc062543780ca19dc78a8f3d0492033c19382a1057e3b2c9afc22b26bd4bbe03792ef012e10e4a1992711db54bbe04586771dc23c5479e809504824b440f380cf1d9607b4977943586663bcaa17c4e705d650bc76f8f2b286719dc04a824303d600cc33a843907ed50c62b487fea85f0bac0a394258862139c04586752846025c21c83f307f25094a1380c5285b090c771542380ca19dc7708f3d012a4b4412180cf284550ae3148621012a4b4412194298b0a17a2a13c08b25bb033c1d692dca84b0884062542383d60eb4765817b04623aaca10c0b9007a507e365935500f550767ab849d1cfd506e24e8cdea83339cc76f8f1301b2505e175814ca82b1b4405c53ef85d619dc9f754139cf6139c73a53fba7f608b478953fba7563b7a9efd3c927f53cde2f385eb1e6e4f7c79753fb9db608bc78f4c2187ee4fec1a38f108a43392c33a86770a4233a40a680d9184114869df82eb1cd63b9c349849d0a415046349851ca81f0fe41f9540d87f2110aa05c127022d502603280b90d9a1f5c3a686cb0fd61d841d383410732501e2b481cb05420c62a02c01d038d500e73d8e5f1c7603640ad814aa803127473a53ff82aa4db474d53fd8b4a0f9a9e4c22d27914fee36587eb0ec20cfc0198065074e4c541cc53f987ee3b829fbc39b0eba4fd63fd93f38efe11229f8d3550f054fbe2d2868f19f14fb611682eb0022004c0a683df03b54fae1d9932980ca4ca29f4c49d26194c6e3f5931aa7cf3c1c79c842b1e894f9636380b8a7c74f2c1138edaa7c34acc05c53df878611229eece4b1d0a) (q (ReplayFast.packedGroup 6 0x10bc045816700ca08d405c86c90ffa1c3c76885f31dce1694175817703b517ce05180211eae10bc045816700ca08d405c86e11df617cc11a93e08dc3025436487fd0d421b1c3fd86bb0146022c0328677046e4ee40f381eb1c7607b40b8803907b3515c04e83d90283050400a40a380421b840518cf528aa4ab4067941f1e2d4ab605180210dc233d4a2a8f1f045e4ab40b4808b00ca02e436386cb0d9e1fec3f587ad0efe1d843ec940d0e6e3bbc7898f170bb750dc2fa945b0bb5503601092ad01461b84a2a940d1e3d516e1d6932f0b861122997c3ad012e19d4997540d811605a4117940d284b0ccc78b540da8ba01949afc0b90d8e1fec3bf83ad0be21122997d32f28954aeea0683f4a43700f403d4cf581461b84010935f19ea486c06680cf1e2e08ec77b521b80421b84051935f19ea3c7c04b867501860fdc1a3833f04424ab40b4808b00ca02e436386cb0ff61fac3578761243608eca3394250ae6517c763521b80423c7c0328f131d8a4aec7884cf5812e19d406183f7068e0cfc11086210c52162495681690116019433b82eb243602e40678f2f1e9e1a4c67a94538ae63b3290dc6772436514a769c56b1da5514e36587eb0ec24ab40328f391e52514c1d38511072d4d7ea2d935f28c703340678f1706663bda9afc0a30042516c78f822f255a05a4045806501721b2c3f5870726be519ca3192ad011605a478f822f00ca02e436387fb0efe17c4a2454679e3e3b2434f8ef0a6bf0084956808b02d2028ca2d8f1f045e019405c86cb0fd61c1c3b086c70ff61dfc370946728d2022c0b4822f00ca02e49af9464a8d350dca2e5467a8c63cba9afd35f28b951961998ec4a6bf1b3c3d687d9045e15cc9af5463845e019433b8ecd1e2e05dc2b98327054206faa2ec3331e25516e01086e1014651560b4808b05d651543499452a8ab51540678f4ea8ab08b4956806501721b1c36587fb0fd61dfc3b08f39255a514c7a7943780ca0eb4a1b54538cee2d62a1bc0970cea1444a13c397265f110c19f83f907e9028e01080a3265e4eaca0f8edaa65f00840518f1f0dc2025c9568169011619d4997942701860884120823707ee3c4c7628eef068e15cc06694371e21509e997802101463c7c370921f284e4f1c114823306663afaa13c675012e19dc0f5803307ea0fe40f381ed0c4218a42c492ad02d2022c032867901721b1c3fd86bb0efe515ca2993b90c0651549b09333088e3b342b98f2ea6c317142e4933515d7050c5754f1f96063c7a997c0a300424ab40b4808b00ca3bac75e8edb0466509c90f932f26c1509e0108eeb1d7a08cc76f86e1012e19d406183f307f2509a9b0c707046619dc19382a126c1028e37080970cea028c061822107e60fe4a2e93ab28b5517605180c30442517411b9463019a033c77b54638042188433a86e10c52162404b83f7068e4ab40b4808b00ca02e436387fb0d5e518434994558cf219dc3019455028633e467a85c319f951860328f391e52517e01f83a700f5517637080970cea028c06183f307f20884a2dcedf284f509c77140a38042487ca2c80a286374eac9e4831aa8b34eac77192ad011605a403293c901721b3c3d687d90d9a1f5c3a68eeb0d264d7c2b4807103960a8418e535f8be2177290fc0cd018e033c7718ef7277238d2051c02106224f1c31086750dc218a42c48097255a05a404580650cf219dc05c86c70ff61aec90f869326be079c0f581ed00660fd41fc80a3028633e467a85c319fa180c9dc945328af00e405040a387f207b403280b90d8e1fec35d86210c52162433c80a328a64ee4301945595f62bdc2e18af0a8a738d47128e2f075a51462b99328a6bf1a4c01092ad011605a418893c700ca02e436787ad0fb23b7c75e85730bba17c4771521f812e022c33a86771dd6079c0f581ed006605ec1fa8ebb07f2487c01e80a11c794bbe2498124a4371a4c5ac4f438ad63d0a370c02109ce3d14956816901163cf406786e124363b849778f15048a08ec765869f1de54bbe2738f3d1e8a19e433b82eb0d264d7c11c92eea6bf139c7a2869305d618a431086770b124d2467a521ba55a022c0b48f3d019e019411080b90d8e1fec38d8f45046e3bcc793c5f504a91b862738f3d019e00847a292ad02d2022c0328f2724363b8411780b90d961b343f587d70e0e1d34370807126be3c54a0fc3330e6d4d7e7a2867705d61a4c48b80c4a5df180c77985f519f91b8611786771d961b8478a832705423c1290dc0650cee025496881eb1d9605c411993490ffd3c9e010843c9e0b019495c46e1845e05a417586930635008633a86e10042025c21c83f307ee3ccc1fc833f068e3c9c01f83a71e92022c03280cf084a3c1411082491e36059ca0f4f05884a033c2f385e90bd615a4222921b289500863708f3f011601947a480cf084600840618221047a091c12482431df63b4478d8ee702ee059c78240218dc23d2406780650cee00842f385eb25de3b9c9af80b302ce4aac78d832706660a8415f8efb1da2493e12a924f25714d7e2f485690dc23cfca278f1b26be3ccc0a2c42300ca0d140a2544f8bd215a421180cf0116019411680b90d921b2c3fe87eb0dd61c3c3b093ed1e66512e0328145875a0e62010c6e11e7e3d2421180cf00ca19dc05e8f33068a0eb4a258f1b064e0a840a28ee70042) (ReplayFast.packedGroup 6 0x4fbc28a80710b821b2c3f5876105d619e433b80c31e7a0eb498a81d503da4bbc77986030bea1a3c67e52ef875a022c0b3806501721b1c3fd877f0186097c7a3c5eb089114560ec81bd045a022c0b3806527de3b2c9a493da83b3008433c85151e8e07647a2843b2543091c9a741d9837a08b4045816700ca02e436587eb0ec21b243fe870f0dd6008433a93ed03b2030c123852909264f841cb4f478a2a06f4116808b02ce019405c86cb0fd61c1c36387fb0e3600847a38f451d963bcc21d937e9e8f06f4116808b02ce019405c86cb0fd61d8436487fd0e1e1bac36387fb0efe0bac010867527da4a84763852909260e5c1d8852f1e8d14560de822d0116059c03280b90d8e1fec3bf80210a2a08e40ec8f450876179c2f593d71e79076603881bd045a022c0b3806501721b2c3f587610d921ff438786eb0d8e1fec3bf82eb004219d433b93ed1e0e0eb40a28b51072e15a41fc83db07fa124ca02890d03b214a40f6843b015638f228ac0210c5218849778f4508761452977c1bd045a022c0b3806501721b2c3f587610d921ff438786eb0d8e1fec3bf82eb00424fb49508f07047a3d3a950c0650cea0eb45a8839707b6124c0ed852902ee10ec76a4f0780ca19d4763852909260e742b485e91e9d3b1e21d8f4e96a30eb422141bd82ce008404581bd16a2391ca198ec71d9f3ce42148f2e9d8f10cc2128f4e9c8f3b7c2128ee296a319d421b85290926025c1fb8347067e009c019831100ca19dc5a892d1286607ac9e3823701721b1c36587fb0fd61abc3b094611d8e391c7644ec780ca0e5c1ce83a70ae63b1a5a8c675086e025c1fb833f00ca3b7c76787610fd61b2c05c8221288e4f220decb511e0e2d4411a81670116019405c86c70d961b343fd87eb0fae1dfc3b0874d037a4eac7708edf1c474eac7118ee31dae17d49eb4ecf80ca19d42948493072e0eb47714e2384724eac03882351dc60eb40a285690396112415085c9063906f65a8823502ce00849708141037a059c0458ec9046a019405c8e23017e391a754c1e903da0932723c0950d961fac38386c70ff61c6c11a80650cee3bc472381ed03d200bc0b881b705420aa408f8e729c8f08d412885f51e5d388e04a867703ce07b436387fb0e3608d41268ef0837b025411a808b02ce019405c86cb0fd61c1c3b086770dfa3b2c9a481b9037a05c400982a1055207ac1ce8e75017e4bba37ec08b00ca02e436587eb0ec219d41a283d90dfa030c2948493072e0eb476646fd812a1b243fe86a10d8e1fec37e86af0116019433b81e703d607b400e802f02e205ec74e803d002a065403d80d704fe0ec41d38e471d9e4a8476343d9868a025403280b90d961fac3b086750cee15cc1ce84930a52030c0f581710ffd050604a808b00ca02e433b8237275217cc0f381eb03da05c40a08f2b0d921ff435086c70ff61aec04580651d5238bc01e83d88283022c03280b90d921ff435086c70ff61aec711803d27723b2c712834502814ee603293b89c471b243fe86a10d8e1fec35d808b00ca3aac7118345007205060a0809ca5c308d4045816700ca02e436587eb0ec23b8475e8edf0ae605147714b5180422d447a292e11dd602549688311278e059c045806501721b1c36587fb0fd61abc3b08f3926470d1499193e1875a3d3a991c09500ca19d433b839700f6124c01c803d0a5238f475d80c326454f3636587eb0e0e3bac04a92d11daa0c449e380650cee4f3411b817303d606dc012802f05420aa408f8e7e96a3059c045843b27c24eac12385e71dbe50b42f58b511dd21d741d987fb0efe112477153e192124faca1693e0a86f0aa4964542da81a3caca0fc4231e5d503621584251e794fae11382311d7d4f8621d81670116019405c86cb0fd61d843838b511dbe2d4c12193ce96a7019433b8ec91dbe025412181eb02e206e25a8c675087614a4249806528460d141ce83970ad20eb4a1685e8921310ec370c6290c42145611e942881470364154930c804318a431086770042028c7ab85151e661b84484831b1e362d4c0a383330e6e3b442c4857316a12d4e7ab8b53045e10cc045806502ee4ee62b987fe86372424045816705d60c6a484c0cf1e910c6e7ab822f1e6610cc18d8efb12123d2490fc6790cee17d43018cfd0b9e33da484d3eb1ea90c6e9dc8f571e6610cc117806501721b1c3fd86cb0fd61d84383890900e21b343eb874d0d921ff4387877f04723d2418d944b0ad2071c0e581710542076c2e7831e863708bc04b8675067e004c1fa81db07f20c6c2e2844492133d5c1178f330866019431486210cee3b442c481770ae606fc484839b05420aa424981251cf51b8601080a31eae14547998433012e022c77392d11da208cc2b9921f0dc23c6c0b393e0a43f028c77380cd243e08dc77d53e1a7724ca479953b99e660eb47a445158042028c7ab86290c4219dc79f8515019a031c77d8e3b06663c6c2f98ee70b4a0bac799857f1eaa15ac67852ad8b1233d62b98cf08be708dc9dc45158042028c7ab8f3f085e17cc78d86e11dce169428a8b53a83e3b4228ac02101463d5c3708ee7011604f433b83331df62ecc34f851516a51b860328677012a4b4412092c31da207ac19381ed046605c415081b70e061fec38d824d287917ce01080a31eae17cc9d593ef1dcd17ce01080a31eae)))) (q (q (ReplayFast.packedGroup 6 0x19433b8e7d017208b411894231d7a0d142f981e7072e38940f6876707fa4e34a2b4e7d80ca1b2436587fd0fd61bac3b08141072d06f60de856f1da2127473441bd9eaa127473e414182ce00840458011068a05341759422804306f4a31814100423cba0a0c021028206f490f93e127ee1cdc9a753f786664d3a9f0c679048e179c78983330c0d487e01081bd243e3c7c9a7833319a719e430186290c42334c778534f804206f4789521f837a050437080211e26173633c83ed84924d3a010c1bd0b9a0fb490f80210e6e3c5a010c021272f091c9b4521f87da17340a081bd0042022c032921f1e3e10cc98386bd0ec21fac36580b9028e188431485890cf23b34301857319894cae19f834526be3cf290fc3ed028206f436882491e2d1b46314862128510fb62e68675004205042948493037a022c0328425075a0fb49d58cd11e3e1cdc76d8eef045e17d422487830f0a1fac3a887610da20e6c05c8147243d3346123939687db0eb421285cd0cea00840a08529092606f4045806527623c7c35e8cd1028e02e491883ec99a31884314858919a24caa9d8c3ad084a01949cb82210492090c76d8ec502ee377c1cb833f068a4d7c78a4ddf8eba1d943fd87ad0efe1c2c22481b90bd615a42f145cd837a1734a124cd7857e0c9a2e6cddf02824f5c0de8cd7037a01940a080210cea14a42498ddf04720eb49cb8f1f084a022c33b8345072e1d743b087fb0fd61dfc365844908860f6c2e680b9028e243479145cd8b9a25bc7915397884a179c2f485eb26ff15a49fb4ddf837a377ca125307886619d4294849300ca4c1c19f834526be4d24977839aa6bf19d499ac09707ed4c1e21986750a52124c03294530739377e0de81410dc23c7c6ef857328c9377e0328141004219d42948493037a1b8478f83ad260e0fb421986210c5216240458ddf265710cc99a93f687db10cc33a86c70d961fec3f5877f0ec2110c1cb839b07f20cfc1f69348a60f0eb40de81410dc23c7c21986210c52162433a80210a52124c0458065068a0e5c3ae87610ff61fac3bf86cb0892110c1ed8ba71bbf051c05c823328c92e9e2f5867719f217246624141837a008431486210cf210ec78f81411e263cbc5d38ef10c061cdc669c5f50b122ea45d785cf176d2e9e0de945d028306f4010843b1e3e18a4310867902823c5c66986030e6e3b342c48573174e2ea42e28bac99a706f4a128141837a008421d8f1f086e108404580650cf219dc1d68141045e334c3018ddf0e6e3c5477785a50bea33dc0a393b09bbf008421d867919a6180c0de8f1f028208bc1d684370842022c09e80650c52188433b85891bbe169491880b9028e4ab66628cf90b9233da6efc0651de64d246ef52318d961fac3b086c70ff61dfc1d681450ae63afc679c5f50891334e0de8021086e334c66bc3331e29334e66981bd004210ec78f81410cf219dc2d28cf9272e33c42e485ff19ed334e210808b037a008421d8f1f028208bc032814726bd0506010843b037a050466993ab0e6e3b6a669c021087619e40a08603075a06f478f84370842030c05e813d0c52188433b85890896079c0f686fd028e3314668c573243e3afa662c677266a33ca37ec6bd0116019437e93071de51af611482331d7d112e03280731dae3af42b9932a828306f40a093ab0d7905060de802108763c7c21b80c3017a18a43108589028233442258cc5037a0ccc716444b8cf619e404c83fd0836112a668c6771dc24d240f3933504ba33ca225c67719a6335c2e78cd0828306f4210808b028e050c22581d9028233162f986bd86663b6a0a0c1bd004210ec78f84370842389c0a08e24889706f4010843b1e3e10dc2108ee11d960506119814083b300e41fe809f0d7a1ff43c08b50837b06f40678f2f004206f406380cf1c6a02440668ef71d9e0bac03986750c52188433b844b1e461b840ec8f4f0b120fcc766840b0a5e15cc79283cf19893c8e038937e8897008421b844a83b31b8479e8f4f0b4a0762767ce350be63b8a225c1bd019e031c06680211d8e3cf477b8e350be64fbc77141d98c52188433b92ad1d9906f601081d9086e48c40de844b27ae3cbc33c842925423ce2225c0970cea008421b83f7068e3c841f983f91d9e1b847788f2f007e01941dc807b0d661fac3c185fb089506f6918802103b206f421984251e9e3c8c12394469e47025c33a843707ee0d1c19f8031004e3c8a792c3b1074e3c92791c22d011601947668f2302ee00fc1d3807b0d5e1fec34e8703002a4ae406c82a1023e39da918c6750042076421b85290926025c1fb8347067e0fcc1fc81bd045a059c045806501721b1c36587fb0fd61dfc3b092311e423cbc9edc3b908854f5e04b867507ee009c9bfc239018948c60328b51072e0e9c79141d983b2503479581d9281a507a0ecc1bd03b248c49f78f2aa46307640de822d0116059c03280b90d8e1fec3bf80210a2a3ce498a92311e554c5612393691e6f08e479b5231804214540de822d0116059c03280b90d921ff438786c70ff61dfc1758ec902ee076c1ed8f391e86178c2f592311e5d3d0e03294308147059c04580a28a2b10ec79c41d9837a08b4045816700ca02e436587eb0ec2008433a81d927de1454294849325de3d0c1cd52ef875a3cf228ac1bd045a022c0b3806501721b243fe870f03b2) (ReplayFast.packedGroup 6 0x4eac0a493df0116019405c86cd0fae1d3436587eb0ec21b243fe86eb0dd208e403880210eda0bac0a68011280e512a3b6d3ab1dce10dc378c6cd0fae1d3436587eb0ec21b1c3fd877f27564f347118ee08dd30eb40a48395047201c4045806501721b1c3fd86af0dd21bc42b481c702f2486c75346f1875a4ca2374c08b00ca02e436487fd0dd6143421e83ad017a0e5411c8071004219d433b86e905d633a4a048cc3029a1a4c79480d301ae0d1c73183f500ba0dcc08246e9872a08e4a2c4149872a4eac01086750cee10ec1f381490a3b3c4c76f8f211e650f9e0b381691e35052621d83952756022c0328ed30172338c04580651da602e41d68439072a08e40388021029208b478a83450a3a17942f593f30ff61d74374876d072e0f9c249849d03a639c40a680d3024114761a283ad0042022c0328569028a1d743af87fb0ffa1abc375876f00f60f9c00081d3029905261ca93ab0116019476980b900420cec1d6843904723b6c0a48ed91e6217942f5808b00ca11243c187850efe1fac3a887fb0d661bc43d3807b0a3a000418a814c9e630eb49d580650ad205143ae87fb0d5e01f403d812d027204cc01b803f1cd63b947248edd090a48a2769c3ad08720e5411c8e7d8d8e05043fd85690efe39f2671cf1b045a3b9a0a0c6cb0fd61d8436487fd0dd60514a2581411e290e56199839492b34c2c05c452184564ae21cac3951e2e0e5429084210dc2253e79784331e9d14862908395129e059c04580650dc24f1c05c86cb0fd61d847a793071e5d253e01086750c52188433b80bd018610ec21b8ec71e5e3b3479e85890ae636f46e085a50b8a4b846df825d03cd148601086750cee1484370894f1da23b543498ce912b2256c06282eb2779253e0b3808b00ca148437093c70172008433a86290c4219dc2c493f71e6215cc4a78ce31b820bac34993f51dcd148629093c72576008433a86290c4216247aa8ed11daa1a4c7698dc09eab059c045806501721b2c3f58707018602f401086750cee3d542b98ce31b820bac18986931dce4c7c0df4f5582ce022c03280b91e63008433a86771eae4f34790c2eb0d2233a2290c167072a022c03284391e7a3b347978345046202e436587eb0ec20f941cc83b31e990f962b78f4c872b14841f28ec5072a008433a8f210a521b842498f1f1e2619d43148621075a1d9c2b985890eba37047aa8dbc9e430084045843b086e3c4c78f8f150ae60d140a2938d0ebe3c763fe876e87cb0f94290c421084a10a43708f3887cb0e541f286e1278e19d429484930dc2022c0b3806501721b2c3f587610ece1b243fe876f0d8e1fec3bf86af1d923ce40518e73094e3cc41e0844307f214847958b51812e0fca290c021011614841fe93fd1c5e17cc76f476780ca0eb478e43e582ce0e54010808b00ca10ec21b93c701721b1c36487fb0ffa1dfc3b783e51d923b2c76a8345269e2d421f2c08b02ce019405c86c90ffa1dbc38786c70ff61aec21b80c3017a008433b921f075a1454795876707ca0f842d280051e41487e045816700ca02e436487fd0ede1c3c36387fb0d5e188421d86290b1210dc0608021243e3cac3b3852107c1487e045816700ca02e436587eb0ec21b243fe86eb004219d433b921f05d6053467180d3002203642b9839726ce39fa90fc08b02ce019405c945127990e561ca8f13243e0e5401086e127ed50160a6800100f54fde33a86771e663ce43498ce912b20bac76f93f5846e50fa9f0c2eb120e03129e9c06501721b1c3fd86af00f6000c3ff521f872a487c789538da7fa0f8476d83fd0be638b290fc3950042019490f92bb804219d47998f390d262e7290fc1670842030c05e808b0cee10e47958ec9046202e436386c90ff61ff435d86eb0e1e1dbc3b383e1000a4fb4790cedf0be6079c71781ed01411d9e11880bd01160fe41fd83fd1e4238bc2f980591dbe4f4c055452180ca001403d43958042022c03286750c52188421283ad0ece1b849e38589072a3c6c7628f1f02d2487a1cac7670dc24f1c1d684250042022c09e80650cea059c05c86c90d961b343fe87eb0fae1bac3b087ab1e3a124c1ca809707ee009c01880c5046e048429043958d961fac3b086c90ffa1dbc31086290b121094010808b072a512c95d93490ae60f849a7d3fd07fa3af42f98e24a5771b2c3f58761084a008431086290b120e54a258ed51eb315bc7ac43958cea0d141ca8f3f1e8a1a4c6e04f1d872e0e6c19f834526be4d247a24767875a1094010808b00ca19d431486210ece3c6c76281691e3a3c7c9e38589243f15cc05c8dc11b7a1b1c7aac5c527e93c7621280210116019421c8f15068a3d540a2856f1e393d563af87610ffa1fac3b786cb07c202e41fe822b1c5a17cc76d4767875a1094045806502ce1d9c9e3843d01721b1c3fd877f1eaa124c90f80c1017a19d409080312575487e045816700ca02e436687d70f561b243fe86eb018602f4010813d0cee1484a0e943503d612740b893b91cd13d5636587eb0ec21b1c3fd877f017a0eb421280650cea509a3b3c1670186030405e84250116019433b876709263d5405c822d04623b4475e849d03d639a401781209eab10e406183ad084a1b1c36486cb0ff61ff43f5877f0dd61d840a0944b1e8f15a473ecf470bc91d9e21c8167018602f41d684250116)) (q (ReplayFast.packedGroup 6 0x4df49e941d9827e3bbc76b943304860c6a0e9c13f004219d433c81d92756074c39b8603089609440b383e71e3e3b6c21b85f51e2a16946e14251804204fc0ec93ab03a61cdc33c860308964f7c1d6808b00ca02e436386c90d961fec3fe87eb0d5e1dfc375876104a21af41758cf31e3d1af6010808b00ca5012225c6750cee4eb477f8ce519d2171467342518cf2180c33a8edb1dae3bac2fa8dc91b861a4c2e78ee7028a10dc77041d383b2030c33b843b03a60f9c66b92aa83a710e421d81d92756030c1d6813f0042019433a86210cee18ac128832705420ad415f84b308961bc411186bd1b2e074c66f46f1875a04fc045806501721b2c3f587610dba1e9c35e86f11e164c6473d46f18de2500235ecefb093a39b2225cee71dc239ac1a28ef9093a1b8c9dd839684a310e4061813f0116019433c844b27960942225c43903b24eac061813f0116019433c8edb1dae089c128c0b9028215a430385e483b30eb409f80210c52188433c82510c06162435e81d902ce3c7c37e85f508963bba37ec6751b92370c2e78dbe8897019475f876d0ae61a9a0ecc13f04a21af433c86030186008404580650cea19dc05c844b0d961fac38381d9064e4bcc15093631d7e17d45cc41d9827e094435e844b039e022c03280b90c4218a42c486790c060eb40ec86fd1da23b1476a843705d648c49a48cc483b3073c09f86bd00421bf476281d91da91bf6045806501721b243fe86eb0d8e1fec3578021027a4f4c03d857300023c7c9df814c8d7b4f1c35e92f2889719e433e813f018602f433b813d075a094422581e703d605ec10f81ed0066022c03280b90d8e1b2c3fd87eb0d5e1dfc3b0871f0f5610f437e93231e891eae1d6867507ea0fe420584450bea5182225c6210c52162433c860308963baa38fcebf25c63bfc0b993b884a3030c1d6813f00ca19dc21d8251016605a41f38ed11df60c9c150825726723b9a12bc0c3017a19dc0f581e702e207b497642518876030c09f808b00ca19dc12883270542095c7688efb044a02e49ae87aa84af04fc12b81cf0e3e4bec1158ebe8e3f095c061867704a20c9c15084390116019405c86cb0fd61c1c3788f051d951bc604580650d6702e436587eb0ec21b1c3fd877f075a3d1c0a242578cee030c1288439017a0eb409f808b00ca1bc40f581e7005e05ec0f687ab184208947658e9d007a01ec35786b30ff61fac3ae871f028a095c668c56926f5308606180c1027e019477992e3068a00f403d86af0ff61d741cb8493093a048473647ab818602f433b83ad0de2079c0f6806501721b2c3f58707256a1db60618677064e0a8405e92b71d7d1bc60328ed71d7a089405c93d325ba1b1a1cac2eb169d094621c80c3017a0eb409f808b00ca19dc1ca825103d605ec18d8ec51dde3a9c112942086370eb409f808b00ca4fac18d43958872030c1d6813f011601949e5831b9cfa02e2128c0c3027e022c0328ed71db63af411380b927a61b1c2b487fb0bca1abc38d85eb00f6094401c803b03da389c9578e48827f0e5409f81491e5e0524210842b27ae3cf20a4c421084a108c9eb8f2a827f04fc0a48167284905260a4813f1e5d076633a867705d61a4c6744149866604fc1ca823927560084045806502921db49ef80b90d921b2c3fe87eb0ede1d8478b81d919a20c6c9eb86f125de0d1456e8f0683b3022c0328395275608e409f81490eda4f7c05c8071004219d433b93e103b11db603285e91dc615a478b932b1e9a08b41d99326829304fc1ca93ab011601940a4836727be02e478b86c90ffa1dbc09f8367072a4eac010808b0eda0c6c21b8ec715ba3cf21b3c43b1e91052609f8395275600840a441d98d9a1f5c3d5802128224f320a4c6750cee3c5c7908ee2827f0e5411c80710042022c33a867702920d9c0b38333018a024404b89071e2638b478a813f03b10d9e1998149072a022c032836727f602e436387fb0efe30847118f132756008433a86771e724f5c76f82eb19ca3b4e2d28f2a9c474c547994c21811601941ca836727f602e436387fb0efe30847118f129843052479b839486cf05241ca93ab0042022c03283ad18420d9c9ef80b90d921ff43b78cd11db63c7c56e93d71e29334636587eb0ec21b243fe876f0dd60e549d580210116019433a831b0a52124c9eb83970de20044a0b431b8042022c7ab8ee706362b7479f4367875a0e5411c93ab19860d9c78d4cc3875a019433a8529092633421b3c02100e619d433b8ee7289e0bac1b38f3e984305241ca8239275601c4010808b00ca19d466193df01721b243fe876f1c463b6c78f8add1e2a025c6104e2382920e5411c93ab00e2008409e86750cee0314483895b0d264efa661c149072a08e403880210cf619d433c8cc3018a024404b8e2d08363c54671c3fd1249330e1ca8239029217a42b480710042022c03286750cee031404b890712b6050418a80b886cf241c66183f307ee0d9c1e841498666052256ec34527f91e9e1cb8011068a046c73a46e982ce3c4a0a4c6e91e260e549d581490dd2008433a86790cee3ce476f82eb19ca33a42e285ff19cd1ba60a483952756008433a86770dd2059c1f38edb1e3e10dc78a85a519ca04fc56e46e9872a4eac0a493df0042022c03280b90dd21b243fe876f0f4e3c6c78f84371e2a0d149c647a7872a) (q (ReplayFast.packedGroup 6 0x1dfca2484451d2e3cfc1fc809307e50f9601080cf25ae3a4a1efc02108760e5421c8421018202f40a4822d011a08f403286750cee02e436587eb0dba0f7c3d383e51d260d9c70f81591cee034c06e849d281639623d3c02100ca19d433b8e8f1c3e0564739802f01a6037472a8127022a0a8453243e58042019433a867707da3a4479f8e1f02b239d406980dd093a502c72b43df82920234116802108760e54210806501721b243fe86a1087202f411e83df0f4e3b341f28f3c87bf0234010815500ca19d433b8e8f1d923cac0ac817707be034c06e8015007639523d3c02108760e5421c8421017a19d433b83ed1d223cfc76587679c3e056473a80d305524fa20a4c23d00421e9c3b393ab1dc63a140a480931e4600847428e1f1cd619d433b809302b20374724812700760554032843908761ba4773876d16a70f7c4a7c3ad093a01e43e0c3970f574b7c35746a9804219d433b8e8b1db6024c35447678dc21e9c11e8021017a10e421d87670eda1ba41ca823107c91e9e06380cf1d9d0f960478421047a008403280b90d961fac3b083ed1d260d9c1f28e1f260239da3b6c0210cea19dc74786a91dbd1d9e01086750cee3a0c3548ebc8dd3008433a86771d223b84354d2cb02b10fb6010815507b60c6a1cac16b02de39ec70f8e968637023c1d68065027e02e42b486c70bca1fec2f59444827f019404786a90289008609f80cd019e3bdc199802082833b1478f86750c5218842c48f130ae636f2010c13f019e031c06680210cea19dc77b8f17072a3b3a09fc021027e1d9c0a08b030e6e0fb2128c065249d050609f814104a21d9c18d8421016a008404586750cee3bdc0ec8ecd24a22d3c0e88b9686371084374831a8ecf050478b876705d619dc0108675169d1d9e3b382510282253a3b3c2511c8e1bae210942a863750ac76b4251827e0c6c1288737160600841f6c6750c5218845ce8b970b9e0fb212bc06504ad1ba677182410dd1094618d8251028204fc33b8249064e1bac11187670542022c76682bf03b239dc797836701b205949f4476784a21bac111831b0cee092419382a10282022c03292b90e161c0c3d687fb0d9e1c6c05c825502d217ac1b385e68dd70c6c124825102821ba633b832705420194771809525a24b0c0f58ecd03da05c411292ec8d7b124c294431b82821af4045806504a204fc18d93ab27c602e436487fd0e1e1bac3748f170282008404586750cee0bac483814d001e035c0ea81ed03e207bc72c8e351d5e016c05346e9a7563b8a18dc31b0dd11c7e9a98ed48b9b025405c86c70ff61c6c33b87ff02e23aa218dc021027e05042e686210c52162433a86791d9a180c7a78573063636fa374c1411e5d1af60b38f168b9b17340a080210cea19dc1ca8f168b9b09440a086771d9a3b8c78b8231012a090c0f381670d790fb62c48b9484a304fc77b8141827e0504210842508523ce42e68429084a108c79c80210cea19dc7898f2b28660e5472341d385d60aa463e4141828204fc0e982510e6e334c979425184a205041f68f13275604fc33c81d30c06050401086750cee3ce476f85f505d6339a1f6c251027e19e40e98603028200841f646bd83da022c03292b48a3b19d42fa86931b910fb631486211e7216243784251827e050477841d3828204fc045813d0cee074c124832705423bc412893ab03b20ad415f843b1e064c0c73993f91dbd094609f8ef10b9a19dc12483270542022c032843b1d923ccc112816926ca02e49ae8ede83a7050409f80210cea19dc0e993ab03b210ec28e41d382821ba40a081d307da022c03282511d8a50ac1128edb02ee3d0c2f485e3017617ac12981ed03e207bc71692cf1d4d094609f86790c0e0942225c7e10f81094604580650282074c11380b90d921ff437583ed0042178c12882eb029a003c7a18ec884a305040e983ed0bce090c12883c31dd10fb60458065018610ec1f38ec91e2608c405c86c70d961fec3f5871b0e0e0fb42b48eb687db3b24032931d16a5074e09f8ef0828304fc01086750c52188433c81410c06074c39b92f30b121bc437e8ebf0ae60c6e9a08dbc83a704fc33c81410c06074c1d6802100ca19d418d93ab08960fb40b383e71e3e14a42fa86f109264dfa1f6c14106364eac9ef8021027e19e4301844b03a60eb404580650cea02e436386c90ff61ff43bf876f07da3c7c76d85f515ba254c222940f1e290fb60a0831b27564f7c045806501721b243fe86eb0d8e1fec3bf86af004204fc33c860308960eb41f682eb0d790fb66798eea863704fc33c81410c06074c010808b00ca18a431093c70b120c6c05c81671e3e1bc4777431b8c4218a42c493c70cf2180c1d686750d8e1b2c3fd87eb0d5e1d843838767092614a418d86f1283a01bc1f646f18bea1bf21f6c49300ca3b54a0e807b000606dc15081248637188431485890cea3bbc75f8eff1df61a4c2b98dc08283074c09f867907da04fc0e981d90cea05040b383e70a52124c9d841d98cf24a820a0c1d3075a04fc045806502824f2c05c86c70d921b2c3fd87fd0fd61abc37587610e0e1af41758ec527a64ae403d807d0ad20a8400285e9072e02fc2498113024a39c20a0c13f03b205049f582251d8905060ec81d3075a022c03280b904a250cc12193cf02810946045806501721b1c3fd871b1d7a) (ReplayFast.packedGroup 6 0x10f21b3c3671cfd0f667798ed70b4a3bfa18bc149022a4f1c96b86210c5216249f380210cf23a6c21e8e871d223a0c2b983d90c063a4c66285f5062e379a1ecc573011e008474380cd07b23a5c3498bac8293052418a46b39ce61acc72a46d1848e03120a4d2d702911ace15481272591145601086750c4218ac1ca86e90a51076633a86770126056406e8e1f1c9239ac28a8ebc8293052408a80211d2207641a2842b022a00847438227019a3a0c36882431d0a05dc35986dd0a5e3a5236ec6750a52124c010806507620e5c6ef8e928d670084741808f044e0e5474b87231d311aa69e593e31dad1456093934c8293045496b802108760e541f28421018601947438e911d263a3c113808f0d650456010815500ca19d433b811502923a2c71f8f1f012605649b8803101ba394c0938515011a08bc2d28f1507ee3c4c210843707ca3c5c78d83ad02da228228ac1490d5208dc76d4149822a052436e93ab0472145421e80971e451b7636e8315a5ae0c5236ec115278e052401080650cea19dc36e852909261b7c04b83f7006600c419f92971d363a0c9a28433073a1d943d6870b27260084032931d1d091b7e0a486750dba14a42498115278e188431586df1c3e1ba629784ae8dbf4f9c01080651d363a0c748843d0ae60d149d4839d1d021d940b987ad0e1606e236ec621022a18a42c493c7029200840328675072a1b7404b83f700620cfc1a392971d1a3a6c74b9345074e10cc349839912ce1d843f586cb07ca02e236ec11502924b5c31086290b12008474d8e831d2e10f43498573012a08dc4b280c48a2b19d433b8b94887b00849ff4149829210f406180c1022a145433a8677017a05640178e668bab0234986451580423a4a21ec1490a2a10f47974515818602f401081550cea19dc76384371d263cf40ac85a5005e07ac771443d8c4204543148589029200843158f4f1d263b347a485731c3e1a4c73b84b3093a36aa0a4c421018202f408a802100ca19d433b80cf029214541ca843d27564f2418a8e1f02b200bc06980dd1dbe39cc72a808d024e02e453286cb05424c6a21ec021029214541ca8115278e10f228ac0c3017a00840aa8515086e3b4c3b6443d819e108406180bd00ca19d433b83151c3e056401780d301ba07ac76f8ec91ce6395404682a9024e4c2218ac0211d1d05263168621022a0c5470f813f018219d433b80bd02b200bc9c88a64827f19dc06180bd0cea056401781eb01ba034c70f802102aa18b431082cf029210dc09f816b1cfe39d41b3c5a51cd504fe9e480cf084200840aa8065027e0c6c04680b90d961fac36e871f00ca15cc73f8e6305524d6209fc6210c5216240678421018602f4032813f1e8a3b2c3748e751cae05dc04683668293387c3168621059e19dc06180bd0cea056401781eb01ba034c01880cf084200841ca843d07ea0fe40a48021072a18843148589279201947ab8ee71da239ec72f808d0ae605dc1b3c2a9024e175465a4149a7920eb4067806502920c6c04692da86373bac2b98ebc8293188431485892792033c032831b011a052218dceeb1d7a39ac34982a919690c560678421004205540328e9b046a0c549d58e4b26da10dc1ca80b90d8e1b2c3fd87eb0efe1d84a2d431580423a6c11a83ad019e10840aa8e830ae60c549b6843703790c5601080650be64cc471041bd80423a6c74185730c4218a42c48235019e10840328395087a3a5c3498967029302e436386cb0ff61fac3bf8761265d045601086750cee08f41f281151d163c5c0498159004603140108e3f1d1619d433b809302b20374729812726e20194210843908763c5478d8f13068a253a08ac23d004219d433b8115172e04540a48021037a3c8c08a86e0837b19ec33a86790126024404b8e210836338c748411582920f9401086750c4219dc31580bd084210e421d8395022a06f474983671e7a387c0ac808f1cee12cc069849d1b3a337c18a831a822b008421d83950842030405e83e5047a019433a86770eda3a3c046822d1c3e056405c8e7301a603743658e550fd6049c36e81150f4e0aa476441bd804210ec1ca8439084202f40a483e5047a19d431086770c5606f43748e911e7e02341168e1f02b239d425980d3093a367466f831b86264c320dec1bd2756008421d83950842030405e83e5047a019433a86770636387c0ac802f01a603740e38569028a04fc3b1822d0fae3b9c7358e490dbe1274a05431b837a4eac010843b072a108405e83e5047a3a14116831b027e0fe41fd83fd0ad23a3471085e500b2097405541bd804210ec1ca8439084202f41f2823d0cea19dc0de8ecb0dd23a4479f8231011a1d9a0dec02108760e5421080bd047a19d433b8b531c3e056401781eb037a08b4610c2311d7906f61a2808f075a0f94032813f01721b2c3f58761037a0e5a5a9c02108760e5421083e51d0608c409f83df8ade3a620a4c3e5047a008433a867702923a2c78b809302b2008c06280211c7e3a2c33a86770126056406e8e53024e4dc40aa8065084210e421d8f151e362d4c789414987ca08f401086750cee0f7c0a48b979d262e56049815907db008c062414987ca0f7c010814907da3a3c0498f2287db0f941ef86e0829308f41f283df0bce17ac0a4822d011a00840328675084a0eb43708cc3072a02e41f686c70ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc78a8ec51e263c7c2b985a502920502039c621016218a42c480b527fe18b403982cf0cee0bac0de8ecb1cea3d149a482a918fd06f605a80b127fe18b43108073059e0bac0de86210c5216240e98e69054a0cec76141d38cee0aa47398e7f06ce33d20dec6210c52162433b8c8118fe169476a8f591e7102d6058862d0c4201cc1678edb1d7a39ac15480b482b3013408ac091015102d677586290c423b7c2c4831b0d1e32d2058c62d0c4201cc16780b11d163a0c73282a90c4218ac4848e8f09663a5c24e8691194902c603980b10c5a188416786750c56242425980b5022a3c547628f131e3639c424e84e7193e0a9c19d8f00822b18ac3108909096619dc1758159282604547658f2b1e7e0aa424e8c7a82b319d433b8c7d19be0cec4f981131cd20a8c73741158c561884259867b0cf219dca0984e71da23ccc1548c8118f60f6c24b8c791ea2106c20a804d245902d63168621059e008433a86771bfa37dc702921703a502c63168621059e3b6c7708ebd1cd60aa473586750c4218ac4848edf09663b9c24e84e7193d01ce058807327fe02d4037862d0c4204520a4caeb19e102d601086290c4219dc6fe8e051c16386417585a50b1233d470440738dc201bc010862d0c4201cc08a8df880e710ec058806f00e619f430c862d0c4219dc0a480b51e363b44175833b058e3c2c08f82a301a6036c4ec93b71cbe0a640788c18829301bc010862d0c42382c08ac33b058e3a9408f40b5884202c40398e4b09ce02d43fe87050f52045409f84930a3504fe0378ea5024104562739321084201bc0108dfd1c1205dc28d8493024a0a840df856f1c2d02d6273842100de1dbc08a80b51e2e3c4c1a283e107fa4afc716411589ce008433a86771e42381205ac4e70cea19dc79040b19c9602c40108dff1dc23bac2178ebd00d201bc0398115017202d47714115804237fc775842f1d7a01a403786cb0fd61d8476f834506360e641ce839f0926020400d8120810f014c04340b180de1b847708ee308463af403480211bfe01cc725843b016202e405ac0cb257e389a058cee11dbe0d147428ee709ce108c0108dff1c961b243fe876f07c20fec76e805300fd01ce039822d04563b12039cc211db5008608a833300e600840de811480e74b5c08a80210cee091419382bf275601cc981843d06664e5a010c1150cea19dc05880970042387c0ac803107ee030c9a540218162025c09f8073015e02cc08a80210cea19dc7418e87016a3a14120832703d60a84019825707ed02d609f80211d0e3a0c0588e8f00e602d405780b3022a01940a48b03268a4c7435383ad1d25052603980af0166045433b824908720c9c2f382a10bd60942058d2d7027e01cc05780b3022a008403286771d063a1c0588095258609040f581ed064e05c497b40b180423a4403980af0166045433b843d1d0a092419382a104a202c42f5870b0bca1eb42b487651d2605147474073822a01cc1f28149027e06f60de8736829301cc04b86750cee05240ac803107ee030c19f414980e604fc08a802100ca18a43108e831d1e3a1c112831516061624219857327ba22649b2407380e64eac0a492d7022a008474282232705052696b811500e619dc1228327057e0ad415093ab00423a447258e891cca04fc7438317263101ce1f2811500e608840a48e1f2695052608a80211d0608949c14073822a19d433b8149012605640178eed03b204fc08a802102aa0194039867707be2c0c1ec8433085e17442e385d31dbe2d640e8933e87bf076421086750cee05240498159004649c408a41d98292045419f824103b202340478ee083b300840aa813f022a052419f824104920f64581806501721b1c3fd86af03b2169434f8eca867f387c9a58114829304fc0108e871d223a0c0a4831788463a4a0a4c0211d22023c08a80650cee02e49b286cb087a3a143f582490e0e4d1c193413f86660456010879f022a008403286750292025c09f807127561aa40de8317015e02d41ca84370a524d7c1f9851509260cfc1a383f91c3e129c7438e8f1d363c941cb8e930eba48642ed43178cea025c01080650cee0c5c79c8ef11d1e3b7c0668159011a00c41fb83f508420fe405c8f2f0d8e17d43fd877f088d0c5e1ef92d7062d176e1d6851d8bea111218bc02100ca19d47438e651c963a6c066843301721b1c36586cf0ff61fac3d6877f0ec21f6418b935f067e0d1c74683a7072e124c24e85291d2d0f7e01080651c3e3a1c7258e9b019a10cc05c86c70d961b3c3fd87eb0f5a1dfc3b087d9062e4d7c018833f068e3a341d393d4862f008474d84331d0e033433c84371d26180c74b85db0a3906f60388439048e513209fc67502920084032813f015e02d41ca84370a524d7c28a8493067e0d1c70f84a71d1a3a3c792803f0f8201ea09fc11527d619d40a48097004219dc09f8ef11d1e3b240668e1f02b20374359413f822a05249f583150cea025c31686210cee18ac0de8e1f02b20b3c01883f7027e10dc73b8ecd1e9e3d2425982a90d26127465241bda7d60c5401080651d363a1c7419345086603340de935f068e3a341d393d30d4e002c0dc41bd804210dc0de8e92862b0084032843928664d7c0188347252e3a347438e8f1d063a1401f83a7019a01ec35787fb0e060f7c98e4149862a052418b93ab25ae) (ReplayFast.packedGroup 6 0x3bbc0108e0527563b6c78a80710cfa19ec33c936b00fe3a9c10b804f009a014c0f78e531c5a0a0478841d580423814040d3ab00e219f433c80808283095c18a82eb00e64eac12886a902ce01c433e86790cee4dac03f8217003a013c026814103b20a849e887490ffa07547798e571c621a940ad8a6c83ab4fbc77f8ebb02ea07520ecc0710c5218842bf81c8823f01c415c811e8283095c039807104a219f419e807f009a013c00e8085073e4eac9b5831505d61aa40b38e4b048e071c0e281410ad20a8415c936927a21d2c3a7874d0fd61eb43eb87610dde1c44a0183171d5605d40ec431782ce4fb421684e70732506212bc31505d6094403993ab063601cc33e833d062e007412b431b8042380470586791c32180c19f4257a756095c048867d0cf20c5c0bc92f8862f0084704824700e219d431086770c56071415c93691bee485c70984b32835095e0108e011c1619f433d86750cf219dc10d8df303e22f445e7841b04ad0c56128807300e24eac0108dff1dc23b5c33e867b0cf24dac03f8217009e01340298e491c4e1a9476e8281883a056c1ff8a6e84a301cc9d580710cfa19e41288281062a020618b8081047201c418d43158042382c9f78e18850301cc9d58071004237fc95f80732756389c0108dff1dc219f433d86190c5a19e419d8ed9062e3a7c14b92ff009e014c7248edd083a056c14083ff150109460398071004209441b38e0a84a301cc0388251062a0d9e95f8239275601c433e8679062e087418dc25f25fe007400c81c72732031218bc071258d0c56175831505d6024401086750cee3c8c21d9217169d0c560108e0f0cf619d433c86771be6106c1fe88fd199e485c21d8f2284a301cc9d580210cf619e46ff8ee304a2013c028804d253a014c7248e9f0836389c76e83fd02b63ba42a68abc84a300849d592ff1bfd051e0bc81ac828319dc43f4081a57e0872039c07301023a440a3814127fe008418d8df882833a0c74593eb0cea10ec2978e950a52124c7438e9301a2108c0108df900d24dac740817302823a3a0a3c0811d22023c0398e8b1d064fac74583951d0e01a474b93d9004237e4036936b1d020d9c95f8e2081730254908408180e619e404580811e2a3b1477780b91e3e4dd478b860301a217d41288f1f1d8a18a431085891e261bc42b98147198909460108e0526d63a9c112806904a607bc18d8eda81733b1477780211c0a01b405c8f170a5e3c6412892c71d4d094633a843b0a52124c0688423044a01a40b98f1302830d141d48ddf072d02e678d84e7004238149b5831b1dde3a9c33e86750cf23b6c10b81ef1619020e036805101050206045807302ce4fac04081411d963bcc7a28f3d00d210a406885f501721b1c3fd871b04aa3bca0a0c07301024fac0b3808b04a210bc18a831707be01b495f936b00da025433e86790cee05021efc0211bfa3914707806907b302e42fa92b2862b022c0b393eb0cfa094433c86030cee0c5419f936b042e0f6475e8e9d1d9a0bac0f785f517a50f6619f936b00da10bc0b3808b257e01a435293111c6a0d9c757433f804219dc6ff8e0f05d616949c243158cf2180c31486210cee0f649d68cf70b122e9a128c0211c323bfc7a7936b0846034419f831504a238f218dc06d012a19dc9b5831b00fd050610f814103d10d9e0fa80c925690cfe75d80c903ea0c5218bc095004219dc700936b062e0c6e00e804d272a07a218bc021245e380218ad2d31da90756175808b0e1e4fbc0ea81f11c7902060398081012a090c33b81eb004a00749f5816701161bac990831500fe19dc121809503ce07b40108dfd1c8a17346688252862b008403f8e00810301cc9f58167011600840408e0b1d963b84034817705d64bd40eccee11de638c40f880c903aa1c3c3fe86c901723cf42128f2a837b1b3405c408180e606f40408ebd05d64bd475f8ebd1d9a19f433d86790cee086c20d8e2507fa07c45e6408180e606f40ec92f5087619d429484930a5e01a49f5867d0cf619e433b821b08360c5417580811dee38d40f88bd1179e095e1ed8bcc810301a40b3808b084602047148e3701a202e436587eb04ae38ba040c42305d601a40368167011619dc06583fd01722f3436381f103e61fec750877f00a2110c1cf8080862b10ec33a852909264fac0b3808b1dae389c7718ee50192108c05c86cb1dbe1fac12bc34507524f020ecd2f503b109460f6933683b319f433d86750cf219dc10d841b04a20bac0ec82571dee3d240f884e7179d076633e8679043619d433b8e291c76139c0ec8bce84af19d433b83fd179a333c0f884e71df5094633e8679043619d476b8e271dce3b8c27383fd17d207669b586a4837b4fac0b3808b004237f47078dff1c0201a4068842305d605dc05c86c90ffa1c3c0ea81ed03e207bc6f98dfb016b02449674073816a00840398df8816b02d40108e0500e706f403940b58116059c05a41d38d36372205ac073012a08dc33b81e703da17cc9d49321285a02d40dec677012a08dc0a481ea816b008405a8e0a829300940a0c01d00fd02d60108dfd1c1e37ec6f9823100860ff406580b1a6760282039c6290c4219dc03980b127fe059c78a8ec51db63c7c2d285891e2605042b9814719e102c60588e8b12120e52058c90907cd01ce05a80b127fe188431486770b12)) (q (ReplayFast.packedGroup 6 0x382626e8df49c0b153c701c75d0f9d380614486110aa932062d98606833b150c0ce8560872332042024387870e007c1c84dff80b2102c6fec347071137ee3cb86230ac137e639882828e6f18c42b244038e6e100a6fbc737080937d62818457091537ce137924c9bbf1e243da854f0c1e11ba6dec457091d365e1bf848e99eb19742594cf38cba0b22678c37919d311542464ce786f21242672c78b08dd338e3a685ae99bf18bc2b0855f00be0d241c44cd388aa122a668c30b0d150a6e136829a999f0c2c14c47158e2e1c52662c37f0ac9330e25a853299031c5c3ba4c7f86f2497a63ec6df0f0131ee2a18541006931e622b84f698430c243454c198df22fa607b816097a71c640fd4bd184ba180a5e7c26505e12f360bd81e4974f14e42d74b9788a213b25cac24105f20c9a37bc7370ded2d4e0348765264a4b04996800b037115de00d81a88897112c2bb4b4f80b20452575cb51266a0d1c9134add8526016c0d74a6f868a0ecc536c3990f5601ea3cdc067093a1e6c923811a94cb18f431c81ae93e7038c9d149d981c60542278c4f10d3d259e22e85010a4613da4b2c0dd02a125660d581ad04e20a624a7c0cb008a100405049099212109c21891e0921347d421291e29143152431a420b86720cec9578055041e082c08a87dd0a1618ec3ff4899811a08b496c487f8a1210523a2c74505d9200e10983888fff0ce434547fd84da0a5a3dcc2a10f711fee01493a28fef00bc08147f3866a1a2a3f5d39f013d1fa635c87e78e0611223f2c01b245d1f8e29b85548fbf08bc99647dd820a043406f82968fb7134422a92908fb30d041cb47d789260482160c05f07110aee16082bb0c691f4612492348433086429047cb84ca0bb23e4c401013d1f1e22786ea8f8b00cc1c547c3a47e06b23e0c6370d151b4e08b86d90da51efe24e811a8e8b1d1430a47b985ce0c9a3dbc50b0d151c269aa807a8dd71a8c39342db86820e6210cc7090dd60b6a10ac2190d0e085235bc6b7260a0932109c34b069218d2108c21304211ec639987268f5f0b3409040a780aa029a166c65d058d0b16162862705991eb603487fe8f5301a44ac46a780d61a9a0ecc06903b11e9e046939c8f4b033c9ed479f811e2b72051c23101451e6e21693008f1f02249d0478580b6494a3bdc67724ad1de6212944a8ee70224a2b476f80b64baa3b6c3c1249119ce31b867280f7019403d407780ca01da03cc06500f101f6032807c8297022c0a541b780d206da050c0890141075e04681d6829b022c0a6439980d60e6204ec08901390f8e04783e2872f01ac1cb439d80d60e721cdc06b073506ee03481ba837f01a40df41b980d206e208dc0670235045e03381168233019c08c43e1811e0f8204fc089013d076e04681da8ed701bc98b47678fe61f8a3b0c7f30f851d763f987b6802b1fac00a475b8fd61e6a380c7eb0e011b5e3f586d68ea71fec9f2469d8ff61a723a2c7530e891cc63a987308e331d4c38c46fb8ea61bea373c7530dcd1d5e3d887a48ea31ec43c7474f8f621dea37cc7b10df11d363ee87d08e731f743e247378fba1de2391c7dd0ed51c7e3ee87b88d47200c351471790061f2a388c8030f7d1c3e3a887da8e171d443e447078ea21eba381c7510f091bfe3a8875a8dfb1eb43ec46f18f5a1f1a375c7d70e711a863fe86a08dbf1ff43ab46dd8ffa1bfa30ac7e90c291b3e3f386148d9b1f9430a46a38fbe185200ac6a300291a8635080148d3b1a7400a46cb85d6059c11683188a4301a429046c980e22992363c6530cd91ace32a87f68d53025493246a5812a49821f7c09707dd02ae04880aa8ac318e42b0429b8c7a0a6a14ec63d0539071603881c487e3025c1f843f5812e0fd20e6c0710399072603881c8838f01c40e341cb80e2072a0f5c09503d5078e04a81e283cb02540f241e7812a079a0f4c09503d10bf633b82fc891718ec24544f98cea13e227dc67509f513f633a84fc89ef19d427b412580de0492042c06d010902b604880ac824701bc091412180de04822afc6390abd159e31c85668ac718e42b145658c721592248c63b0921123631d848c891318ec244448f8c76123a14cc63d05310a7e31e829e852f18f414b46718c6e19c2181c67706050bfe33b82fe85f719dc17d469f812648120a9c09302a50546049815089ff19d427f45f387ae07522edc6530f2d174e31e92428ba3014c91645cd80e24802010c0211c31171e0108e108a37008470745158042382a223c0211c1110f60108e0287ef008470043f3804237fa1f3c0211bf90f960108dfa87bf00846fb4395804237d21b3c0211be50cfe0108df8863f008470243178042385a108c2110d1502a63ee8716814f024405480a7062e16f418dc30d042d0c5e04880a9014e16f41089208862b16f420a42818122029a12bc7ad0e9d094615392c883b308c40b382eb25720c7c38387eb0e9507561998036828302c40aa411f804237dc70182a71bf902c633a80b1023e050c57b936115e5047e33b92ac8163371437e85c91b7902063a8877280ff2bdc34b8af480e700c41c74037a5ae01cc0a08e911d1e01ac21580811d0e3a2c33e833d004237e49d58e85045a392c038936b00fe3a0400d8037009a014c0f7811f1c423a3473280c907fe05ac0584081828201cc01080811bf105060a0807303aa) (q (ReplayFast.packedGroup 6 0x13ec4834813855a2374482889111d21fec05e80bb0ce2194c48585e9064e245c48685cf1026044c40d4813a1f643dc15190e2854b0ab43fd884d054a23744488849117a204c33888671185204e42180970052006404984dd020a22ec409844f01e6044c75b906920ea1434273853109f622fa433c7fb017a02ec32988c10bd20c9c46585cf062643ec8d682a722dd212615688910ff602ec04a88b710ce074419388730626212245bc2ad112223743fd80bd0176024c49284e502860c9c29488b7126e07444a2851112dd24de04a80932246446c1519124924b0ab449f892503a2237404b809312a2251442d850109f613f449b850d089a3adc419493f8626254c74a850111ba025c04984fb09fa253476d893e92a7216c74a492591221fec05d8095064e212247ac0f31d7921268a990e7054e4612152c84d10920ab405e80bb012a231c43782a510aa25cc193897b0bce38bc4b642a59252026c15281d112d90a963fd80bb012202548169005054a0c9c81748f386160a5a26cc4d91cf923c6478900f07f6402a478c3fd07fe4402469c65324fd22de89590d7054e447a448c0bb00560712426c84911ee0ab444888dd109a234c45b48dd89ae39f2469c8fb0286139405e8095012623c42948511224e074447a4891855a025c04988f30a0213ec27e86250a5e19c2424c8491cfd21562848eca90931fec46e82ad1d9a2494743885b0c76212428388550d15212642d88610b6a212242ac30b10aa1a5c34d8091012625a4765892b01363b54742901c90ab1a6c04a809303a2224446982d52246050c42a8ecb12a5234e4728ecb11a5249676689251d0e3b6434b82ad0ff6025c0498ed712ce13ec27e894d1db714342268eb7107d3b5e34b8edb12b624ac0a18ed69db71a6c76588a69093222476b884903a2224276bc0bb012200ac049809b1dad3b6634b893e9daf071476b4e2f862638ba448c0970122025404d903107b62242492cecd0a1214044924ed7a03a40041539016924b1a5c4398697124a3b560a1895a924b1a5c3fd80bb012200ac04981c5064e24ac04d89248d9f1b3c769c75108dd3b463a886ce9d9f16cc3454ecd8d2e232a765c5b511dd3b2634d8e9f0d2e25da763c4db09113afe2a88ebb8e3e1cb274fc30d0122025412e8e9e9d4b098c07882849d43098c1424e918cb212ba740c507099e334a37ec5dd0dfa3902156c2ad128722b434b88b2924b400480b82a9203d215642a8143124923be04b80910835237e29c855091bb02ec04b8327006d236604880950126050c04d8ea5203607bc80c48618d36229a424ce9110cd0bbe29c81d10b550ab6156884105c60bbc408481989a62332177c0f110f10ab640c802900320b8c08182d10ff6025404982ef109a213c406884904d20a14393873309ba0ab443088cd8caa1e5a156c2690559216e04b80930a063a82177c88110fa2064014801905c6040c70482ee90330b8c168881711ba23a446688ef04ca0a1439786f90ea2213440c8097012605740a188f30a02259c27e88f1089a3aea40bc85b11b2205c07b882891b303cc07888d890b7203442480f510b5237646e802900320b8c08182d10ff6025c04a80931052240442d88d904d20a14393873305de259c49782ad8ca2044c46f82ac91bb2104440802900320b8c0818e8105df1fec16882e3017600ac0e28ebf1caa09a404a809311ba0a1439382ef11be044c1548943028641f246fd06d05d641a246ec09311be23740a1811320d10bbe134873326a20bbc0a189431d8b19449404ebf84d2024c40b882f050a050c393906920fa4d4415482ee9d0300a400c82e3020602ec91782d10ff6025c04985011d0213ec27e850d089a0c9c40882691d6e23744a6828506261cbc8388f770ea204bc2384ebd889e3aee25d84709d6f194408984bb01e6128493a84709d5f14e40e883db0b5d3aae2388ea9850a3a9e39887909d4b024404a8093202a445c0f891189d43115c27e4a6594ca087274fc5b704353a763a687409d331c7c2a74e9592b60c4c4794a6f885629ba749c0bb04bd3a460a189509d1b165c4534e8b803200ac0d64e859d0a21f2743c69710e5334631e8cd09d0b0b5443c4e81812e024c22e84fc8f631ec41564e7f8d2e23ea356c6ad08e139f632a86709cf708fc0c081c688f739c40bc86c90cb608e40d6825f035216cc29f855f06660ce413687ff0c6a0a64164847b245139c611c8e709cef01640554e7596fa2db41ac8b5c830f061c0c486349ce702341118e409ce305e40e34e6f8ae60e6a736c23102de4cb2100c201015539ae17c81509cd31424204868a9ccf0cec198919e9ccb166c2cb8d349a5b16442ca858d1a59398e34d86971a85396629c85549caf0ff41fd8ff0995314dc29e8ca89cab195426b87968d8707c43614e5380b60422361c09d0d864e6a725c3db204139269cf809c9c8f025412080c49c8b035406c8fe29c7f017c01a4e3d8a8a38ee32d863483af088c0ba81ef03ad38de219856b073138d607181229c63195c16f86708def1bdc0b04e2f83a217148c84e29864209d417d4e27965a2cbc2cb8b269c4b458c15290e09c4714dc2a847118e221eca710c5372589387e283868a9c33141c2444e178cae49fa086c45d09f1041e086801b020d384e317855e9c23115c9484e0f8a4a0fc2705c4570911) (ReplayFast.packedGroup 6 0x24b429184b0904301b47e388210eda3f22412c04102b603ea38ec027002e141c38e482180da3f1c0378f891f5a381c223839f004e005c4108113022214c42978fcb066e1a2c41285bd0b760e2c7e74825884e01c40368f9d104a20d411282311ccd20d67d2807100da3e7405f8063004a4cb49ad852110693e9605f806d004a023441ac1e51f49209603680d106763ea2410c06d1f5a14c441284dd066e2082412c06d1f5a381c22388391e9a0e7c03688251f7a1a6c78b8834904b0d4c7e7482180da381c223839f104214247e78f3d0d152086412839f00da009c00b882107120d5c7de50018abe3f76317848e9e5719143fa86688be73cac2f98fcf80da3f3c7de8fc7076e3f327e7c06d1f9e3c947e24fcf874a0e847a44f8f80e219642c24f2587563c927bdc65909653cae7bd83bd07723cac8f640a183ea02827bdcf2b0be63cfe79f91ce9e5f16cc4604f2b87660eb41d385f323b53bb6185829c8be717cc7768f2f1ef63cac0368f7c9ef73cbc03683ad07563e02797c06d1ef63cbc85f4f7b9dda17ca383c7910e620a2a28fc6e30e0e147a2f9c5f3073e009c01180170a12141c1c48f7b020a3e3a7bdc023002e04140368fcf1ef60eec8594fcf87620e8c7bc4f8f80da3dfc86083a721713dae28381048be717cc28685329eb30304013935f1eaf0cc401b4f4d866e1a2a79cc06d1ea23ce24a3c49d128e16744a44f339e6647441e291d49e670eec7994f43874e0ecc1d891dc8be73d0c7a685f31ea13d560bb87ac9ea30ec41d983ad23f13d362f98f311e853d160b594369e8717cc03683af1f9a01b479cc3af1fb601b41d783a91fad1c7628483888dbb1b7438e4f379e6e3f22788c027002e18ec31c838c8be73c4479c8f431e8a3d341d085f29e9f50bc1f945f380da3bb47e245158be614527a6cf111e723d0c7a28f4980da3f5a7a3cfcf07fe3daa7a2c06d07560e947768fc09e873ce4788806d1f8e3d0c1db8eed1f793d0e79c806d1f993ce679c83a7077214bc8f54f399e2214bc79c4f3f8786475279ec027002e0e342dc83889e733ce41d68eed23b13ce68e98eed890a3bb279bcfc3074a3f6a799c3bd23dd20c632e88309e633cc41e083c323dd3cc68f483c523d93c4678890bf00da3cbe7bd83c321893c4678883ad1e570ecc8674f1180da3c447be4f298cd21a8c3f64f25874a3f02790c53f0ac13c7e3178623095d161e41c86971079160e2c386230b053c6e2858cd29e3316f49254d9788aa142c6cb4f17804e005c2da85b307153c5606080271e290f861a283e09e2b16d41f84f1380da3eb41d58fb49e2301b47c083ab1ef529b6009800314d93c2e037806d1f1e0eac7c44f07854e21ea782c5b30abd3c0e29b854e9e03113c24f4eff8a0a334277dcefb075a0ee48594efb80da3dec1d08f789df3195c170927e9def0eb41d58fdc9de716ec3454ef181ea11d216fc65705be3b82375c6eb05053bbe4248e22914b22bc34c88a49ddb008c00b81049dd706fc966811a9dd30ecc8874845860e1a2a404c84510113b9e07a93890e5e1d4475e4ee59d4e4e22418c275059d20ae418881d072620aa447c80f111e044c43d4ee38b76068c39b829690ef21ec40782d310ed3b86038806f04da0b2a76fc07114cb14fc2c241bb8d0629920ccc1730ebe1d9436e92c10de206640dd82d50b411ad6917801d0389001635a8763075a0e5c00280789dbb08943d64251825a0942353c6a703713b6e0f581e504ea3b6618482fc9daf0d041d183969dab08cc0dc470988861c243c14cd7809a48823d3c24519ad1bbe20586c3868e0fba360c1850389052e17581f10d82052c000800f0d851b0637786ed0e261b043d3800301393b36273814c8d87088c3614ecb82ca036408d4eab86620cdc17d4e95869e18d2743c05d07160e3c24283d49cff05ac08d4e2f89aa14ca714c439069e0fc2702c74d0b511e8e3a687a29bfb04841674df9860a38a2581c3d70b51205640a8969131203d4564496981e203dc50e4815939a2a240798c489013202441280f7102921164b4884501ea215a4b4c0f301e223524a9c0290189254629c853d1ab1253604d884e928b19dc182868a927f115449bc65d0c69249626f9290850f0d6c23a878d0f221c7c39885550c220a1a487c35b121714e42a7460b8c161834755490588ba12ca480c3590b36153a474cb0304921792461c60f08d61552460c53f0abd22fe3a787ba917b15842af805f1bf922ee32e84a8916f14e470285a8916709cc07f829c91371ecc448c7170b5121f61b5837d0069213e0b1879d08e501ce00d80729027204c15282ad0ff602f405d889110fa226c19385e91166213c18985c9235a0a9c87d48a7a36a3edc1d391ba909f02ec409884f0056071419380950126455489082eb22d9224674f88a690cf45448af85a522d1213e1528e9f114e213c43385911135219e42782ad115a226c2c986731109213e40982a51d3e0c3415680bb109e194c19388a7115a02f405d859710fa225445988430626228c2f38e850b8a46b2427c2a51d3e229c34d82ad24fe22b2426c5390aa221266fc87bc9087024404a85bb03460872409c2a51d3e243c34d881312250a961528880902723a415687fb012e00a400c809311ba213c482881309ba2404082881b089e03cc0898eb720d241d428684e70a62)))) (q (q (ReplayFast.packedGroup 6 0x439e07b80f51325438e2e285cf18cd435e01a827d1f73118431a476d8a723ee448743af875e1db285fc5391f72153a859ca9101e6275283ec461023a33d283ac6170d1540be0ee809704ba510c80fc4390c05406e5e7928526ed3ee670185ae9f530e4c2ba45b18a7a173c2d84fa186b649721f6c3ed0a0a13e428286750c3a492a699cd331a7539ae27085329cc30e4c8604e5d85aa3a82671c7311d4125d61c18971834a15921f6c13d0a0a0fac33a81cf012e0f5c80f897113b23ee47e8902f07da3ea47d0924b0c6e187c30b8639059e394467186990d2e25d457c80f71b1d338e72e869b1bba33fc29c8ce29cbb33f465f8d911be22bec1328bcf05aa03dc39f872b0509394672886990d2e37aa728d3791bdd25d672e8e510d2639824b8c6750a0a0c24345863707d6025c735901b12e21a6434d897892e325d434b8970a0d31d9c3e7502f82a200bc01181eb27ea40861218602a03f141433a924b0c6e406c80b501d8d2e1a6c63a501b84ba3b7a80bcfcf0d321a6c63b5015a6e631c2671cbcf19c61d02807c2d505b22662383c70708e93f460c0823f03d53f3e63a869718e53ee600d81509f5303740854ce599ca1f3a735c1dd01890fb612083ed1cd53e9e30982849f4b1a5c4eb473b8e761bd27d0c2430bcd3d0e3208647184d1c2606787088297089c0a5489982ce226207ec04901f906ee33f81ba800b033c0024255844e0952793c0d11e4d39b60348e6c8f3705b43cd40a18086028235ac2390d693c961d98f249e673d0c7994ecd82d23b3249fc63b127d39be2198e6e9ccb163473247c981961f2275bc44f1d6d3b7e2da86068f3f10ac3cf478f80721e3a763c5071d8d060e0c18ede9f3f162c7114773818e1dca05fc0bf00de009c33a80c1266a01c49a580369dd309bc7744843861e210a7cec5b70b6a02b27c8cf6701553e3e02b80aa9ea33d440f24f8996a20fc422b8f71868e123a7b3c01d003e3d660f280c307e13d4612182370c093d362b986a69e9313e4319924c9e8b1a147984f3f8876090c0624f3d84c60b4c0af80f124dd3ce60c881fa9e63136c2994bd397a61f5278dc275058d3c5e07a8ebc9e2713743384f1191762272785c4d109113ba618382fa81fb11b407e4ee3805e006c0d74edf8562072276ec17903913b5631885849ce718cc16540a78416029a536c26f060e0bf2353ca6d0d4d20ee1ae8e58905b141c2454829907620a425c882c826f04dc7b84d298b3234a2734c5990b2616746e84e67875a201269ccd331a72170c69f4d338b9217146994e498cb614fc2bf4e0796d216445b243af9c0e0eba3b6ce071fae1db47ed4e079ea23cc2696cb631a5316745d14a6386ba0d6c5ad49479a720d646b149418b1616642cb8d36836f34bc6968d2880ef00e403b417382e608c40db493582f606b2498c50108ae13e2491c547006921964f689d705aa2942418c327060a4932352c1810d4901de0638e4900ed20ae02583b70a9a0d8a410c30f1dc51c065298a63032229522f2c50102a5178e2f180c30bc91a8611c81c68cd7016414045f39efe04b483c446f876a10040658425068211bc90e8ed688df0ed42008045019612ec1b08c7d0885028e2b98ed480c701bc036806301463c2c7c541978d7e1c040cb40a38146018c03783ad1dd1018e051846f074e0eb41d9806323b5161e285848e88df018c7e7441388a211ba031c0631062208405185f30826049c1cf858709ba3d24077806d0cd63c5c740852f128e3f52335c39f1e22049c2c384811eb23d322c3c027002e0e342c3853f1dbe3e3c33584e28b0f01c40368f490b0e15bc7cf4587926a03cc43244139062161c26e88211062161c335839f0146009c00b838d1dbe135c415422b82e63b72031c063106220841cf80a307560eb4788806d1ede3d642094063814620c42f980d5104203bc020893112823a04297806307560eb40368fd11dee0ff424e892280c714bc065809901120eac21283ad017e01c40368063004a48cc2de81e51f423f447d38ef7068a08ac350816d27652506410839f1e22030401383f1004e03049af894092630e7c788802701820264498935f002e0e244a0c3371cd124c61cf8f3d004e005c9198388920713cc0a948ff8352159242ec50502a5215e9cd87131ce520d61d391da90633ce405148258c5e1612410c06d10423c4c7d8482181460ecc1d691c0900f05b424e81168147028c40391b9078646da403c5f3100e028a209c0170502045429884132495201e19d8807024e0cc44038071104245dc8f691a7239a08940678f44904301c41e19175234a472c11280cd1e89201e037910507864422402cf3f07720ef48f646d38a0a106a051c06d0be63eb441080a28d4302340bb86a0814701b43698fc900de3e2406a807100da3e740378f89004614bc7e5833b066205b47d48fb91f8e089406882a9084e028c9868f91100a201c41881508da701b41cf8027002e1b4c233846d1f7a0e242848f3d00da381c2238f4c8da701b40778023106a1b4c0a98f908da701b40378f89025603bc41a86d31ece12d47038447002e045414085bd104a215c42e894102863084481485d8b7a3c6c4988143184223fa42bc06d08223f1c1da8fbc904b217478d88568da701b40378f8901aa399c7c881650da62092733c02302a520d625a806f1bea) (q (ReplayFast.packedGroup 6 0xccc80f80c49f23062433b83d722de14e40c88df9060a25143e086170c36324413182890e5a1d3485f85a91f2235828b7c677224e35728b6c50122560f5c01281891eb231b48b6809b19ee1df46ee83571cd634c28b6d10f1ad544ae280802503123d641eb8c6d0cee0c143e08b16a24f0c143e0510f8c6e25123bec0f7080a1ddc3be878b0df611cc5f4844d027a13e2636c69718da2ddc04d8cf70a02441267bc19106ba33da882c0f71bf20c146578f491cba306609e8c190e5d31b634b80f718122fcc6fc853906ba2f2c72e872d0e5e1c7c3a88c6c9eb300947ac90fb91fe0fc4871c4390bfd23fe019801f11fd42fe29e85cf0b513d662808f590cee0c143e08b2e9f2317042bf4f59804a0f5c70185390d2e2f04621809b06ba10143ba8e838e2e35ec2d44e038d2e3192354c61d0d15062635481890cee37066e083051d1e2b426e0c69715a5062635480251b8206240e783d71502380c7418bd31b153a0e0e7867707ae3a0c5d387d50e320c147478bf91a9a3c460c8809b03f53a0e5e98d809c070f5c01281cf1b8206243548a8119cb31445e9c6370a022512540ca8117a6315e34b8d8c97a71a5c6a78bfb17a6360a540c69718a51aa60128dc10312073c33b83d7060a33943548a811d1e2bd2540c3050cee2a047478c569b971c0441d4c5795822b9c6e58a7895030c1433b8e8f15211aa667280251b82062435286a90d2e2bda354c1cf07ae1aa434b8a7b1586372c57446a9839e2a045448c570b1a2a2c2c186590d521612672c305004a37040c48f671f22073c33b810b1c063a0c07b8ce50a023c426fbcc111eb2026c6fb872c9e230c1433b87c1128a303c7888d649eb330447ac8cbaa05f1cc41444ce581ee0f5c2808ce49ee32fcc6498f598322098c1444ce5839e25147ac861d174e13e43ea813d19c93d6618286770f8225146038d5d1e23026c70d4e839d063a3c6374e8387ae3a0c747c5010f813a0e5df8c631bda3102701cf91039e0f5c70180f71d1e1a5c6088e831acd3a6e182827506420bf2747c0f7039e1a5c7478ba70faa1bec28089450c3a13e474bc13d02b93a3e6048d5f1d07140404d8e1b1289380e9ab8aff0d2e310c6328ded81360d741c88ba69b9714e41ae8ba70322380c2aa4bd38322026c5e98ba69b8300bc0188f5899931d3c20241899ece062401988ff869e0d1c47f418987e206249204025861200946648dc09b8f3aec1444dc38f761ef439887511b6f36dc1444dc184ba36fe10b821b1b77015c08a4db78c2611ca6bdc5c10bfd348e3a8847499ef20ec677c8bf080933260ee80251991330e3e7878b198611d2672c6fb02b9332604b825d203e51041f84c6d8a9e198c23a4a8588ca053c27c4a8195022a24542835d174e113c25c8ce498af2a04544835d217d30a633b82751c7916c65d385b118c917a61e6805307a90f9e21c85e8804b0f9c61483e70a0a2e5c31c802498530c2433b825d042e086c80f840d04224cd430f803102a60c02012c50507d60c2433b80972496097430f821704360bec0528323018a00940d74c21831207aa5cbc67718412bc678884b095cb16545cf47a1812e00d40818f708eaf0c343e045f18f9e1d7448543ed81ba040a1f3c3ed205e3f4489592d522da0f9c8d385090be21a645698d7b19ba050c18687c10c4218a47478e831d3616242b98d868be3469c6c88acf19b635dc0a1830d0f823a5c3468e9a87cf45b481781cf07ae0f9c80b85f10d321a6c67f8dcb22de2bf22f8d1a50d2e2be467d916f1b8d0f9e81785091cd618dc96a912b1fa2073c1eb830d224e482c3108629232216241f386990f421d5c4ba922122ea17c428d475795ca30a43ab8af1156e43ec574475781ee1d5c6778da31a62374c0a183931d1d1d5e2288ba70f9e1f4c3c5875708e62e5c1ad8143199930a66dd8dc121f6349a572cc6518d6162c88247a199f22bdc3b6cc6d1b890f9e817912b22da18dc89386291fa218842c4830d241646442848e6b25aa073c1eb8c2919ee1db44ba922122ea0cfc1f384470ae64cca3b6cc570eda114457287a1174e1f543e986fb0eae13a4664851115ad332622880f708e60d6c9478cc88edb36dc6df876d1a4533de67b8af31b8631b60a1815498af37b48878d431bce163c6ed4c2998522a3c62b8c7518da438c94951a595f637248b78cfc85e349e4178516da2da40be33b8309234a40bc28487c1234f469c34c86971b1d469e6c8869b1b2546961848677039e40bc1eb850924161f0489390171ca2185c31c91a50d321a5c57c8dc701ee11443d091a6a34b14248d2869b1b962bf46ee845101ee2e9c3e7878b234f330c23851a595f637c46e48ddb01ee11445d387cf0f1611c425a84b9095236ca3d0c78d0f0e1d343d085ad0d1a13a28cfc01f035d35fe07782848183009c0604ceb88be00d2060c0c126692b966bf8ae522de33aa8c8c4d722ef195425451758c72449c314802112ea48828b7c143172e49e45e7516da25617fa8aac7510f7544ae21c8243225506260c4817b0ac1454e0a18b96a25707ac0199334a24f142492551258c5e188c254512386ea2302890c2c9223f038c0a9511b8fde1ca43c482852233184c23851178872179a3b6c58f0ed9443e6a1876d1bb544166328c530eda30da69ac5c50b9e34d287dc5930ed936162e285cf1b09) (ReplayFast.packedGroup 6 0x1cc45d38df71ee116b60c485b70b5a294a2d8cd230f7516b62d8891906ba14e40c483910b5a0f5c07b88b90d2e29cc53e87cf020e16a42e0868d0d1e49ec8584a738b6e2c5a499c68d1c0922e645c8188923306242db85b5160d16c60c485b70b6a0e442d68685150a16cc78a867f17d6302453980f70d2e301c27a85db11aa135c5e2838717be2ff4091810713760d5c08990728b5b16cc2db83d70b5a16c448c8a75126629ea48cc35d0b6e1a141eb80f711721a5c48c835d0b6e29f43e790bf162129f6395878b08ea11cc25a8613244a0b4414249199986302a45cc5b716311dde13a8df90642195c17086a5058d16c62da85b717da2fcc85f87cf0d2e1d745f888d520422f622d6c5b50b6616dc5f58c0914e6300c07b90bf0f9e1e2c34b8c0711aa2f7c1ab925d08ea11cc5fe84b5089a45da1c8ca5507ae06247ce85b30b6a16c41c885ad164e22e41ae85390542026c20287770eea1d7438b883b174e16a40f785c10b062cc43469057207a0d1c1c7801d0d9122e62da8b1e8b5b16cc2db85ad117224645498a8b126742fc3e7875d1b9524661ae809b080a1dd438b8b31217e2ca245cc5ad0b6a310c61e90bf0f9e1f4c3ae874f199223548108c2e8b5b16d42d98c3b18ca317454490bf01361f4c3a7891887230e4458d81890b6e16d43428a851e2a19fc27ac65b0cee025c74d8df909ea3d9c0c38c2900690e462d881890b6a16cc1eb85ad1836307460f8c2714fa0d741c890be8b6322e40c445ad831216dc1eb82750b6237e419081cf0d4a16b43e787d30eba1d3c4998ded199231ac34b8c689bdb195c17082c6999314f4664835d0a9e10142c6809b152133262da8c3398861a5c62049338b6a16cc61d8c651512026c48cc4050d2e0d5c63188d5186516c62da85b31bf2073c2d88c3d18ba37b4545439181360e422d8c5cf0b62310c6328a930fa60d7404d8cc891ab1a1473548b98b6e2bfa38ac2630c9e1a8a0c4c1890a0a38e438a489b8a7a173c7d4486380c6246238ac863031214141f58025221e025c44d88d5117224cc34b81911b16025c1eb85390e2a1ecc38b85a90b82180c34b893b24d524ce49991b4917322e48da48d591aa46d244dc09707ae314c6c6893d17f6360c93581910a72180c44d8714a24f098c14150699d760a2a75ad3af0c0d3a5e83490be9d074f0c3034863831214144318e398c7225126bdc65b0595232622e88ba90c7062428283eb004a19dc04b88c910c63a0c8ba8e391af53a0e34b8305128a21c48d64e39832238e48938af49c730f5c29c8e830e2935ee33b91271521257e07a897e90c7218c8da47158a7239641a9841f0bfe181c04c85c1049616a438a81fc9193062428283eb004a025c6bd80f71192257c74b916d03223ad4887850519722514131861d1c720a2275ac505221e25ac75a495f8d2e257c60881910a6612d48e582d91495474e3528f1a9b83041c7214c19a2320a22464c025031235ec07b850507d6025c4648e9723a6064429984b51b8211d42388353089a184c20f84f90512026460c51d3a21e23148da51cd9d1e0a2a6e0c78d0f221c7c37d8dc11cb1472e07b828b0e0e1cbc1a986f9083e42ce04c81629d2f14141f58097221e3a5a7accea91e2d3a5e4ae91b4919303dc28283eb012e0f5c34b895f0a72232474b81910bfe17042d48f590f9d3a5e2828bcb128a397430e8e398e5e13e437c8e96919314e434b83eb012e23240c88e391eb31cac3ae828b0cca154271cc3d70f9e38e2464c8c91d69257e4af91b49b83058c1a98099083d35ee7ac850507d6025c1eb8dc10a72472c6bd85a90faa1bec2828677060a25143e0861d09f204f4859815ca3971a5c47391b5860a25148d6c61f018a49ac191860304860bea6e0c5051b8144ae08990fb8f221b9c09d50218b1e243a75acdf927ea40840624e39974e37de0e78df89b8319dc63283050f821a5c63148499092155244dc5c1113522fe20288bf0aa9364e1ae809b0ef933963e7872b05112f4e2708796831319dc5e98dc117a606246c686770d2e44ac6c54189804a43ec5e98189004a19dc1eb8df719ca364c18291ad0a7246d40c88e389d1f0b4493f4e398cee0c148da8e8f013614047a4868b027a057c2d4868d1c723e3c75a415f8faa1bec0af4e8f9d1e35328dace8f17f146b67478d809b272f4c1eb8025031237dc33b912b1b2545be63681fc9bef19dc34b8df9060a14046298bfb1b06327434585390322098c32382d50c3e185c30d828305f61cb439383110e3e1d3439982ab0aa216a40da856d0b8216246c34c6d849618125e9cc6d1bee2bdc34b8bd315e937de01290fb004a06246368df70cee0f5c8b79175060a46b48da8539032220ec741ce830f6546d67478ae6a35b3a3c56051a58d1a16a28bac677225629e28b7c6971bf229ec5618ae91546064413182d5109220ea7c8c697152137de54986770d2e44ac5484c6d804a43ec012818918da3d6433b83d71bee3e448b6809b060a45bc7478dd4a2df0d74280877ca2db19dc607912b860a3a3a7c8cbd31ac93a561a68e949bef03dc34b8d671bae37e41ae8df69eb331c434b8bd318dd31b601290fb18d9302e60b90bf181533de79085830c0a39243f84c6d8a0200940c48f5922da44ac1eb8c6d01ee19dc04b8f91013633dc18289450f82187c4ae82fb0646))) (q (ReplayFast.packedGroup 6 0x9439a863b0a0629cc4a24735804a1cec2818a850c7625142db85b30b6a115c27c88b90fa604f47a281910a7218ec28189450b6a16cc78a85b708ae0f5c508874f09ea1cd404d88bf06b2321c79e8a028e6b14e428184571922098c325875d0f9e16a434784cf142a354c169811312661cd23aec72b0eba0a2446a85548e9f14e43ea809b0e9e22fc85f83591a6d1f566858d610ec2133c6a947d388ae140c27c863b128a16d42d98f150b6e04f454283d7180e357404d874f217e374427a8cad1e7a28f23a7c7d50fa61bec3a788fe8ec3192429c85cf217e0e4c2c787cf0ec215d245cc50308ae0f5c60b8d6b1bba064404d8539117e0d4c1ac848909b6351239dc73b11721a5c54948b98e760094281863b128a16cc1eb8e030d2e14e42da85b718862f0404d88b91e8a30da45cc35919de240239dc0250e761a5c281863b128a16d42d98ae9158614e47a28a11156e12d4267859b1202264c56d871f05b23caa39dc02508ae140c27c863b128a16d42d98f9d1e2a16dc09e8a8507ae1a5c7a28a11096a133c090873b09ea287429c88b914e22f944e28bcb120203c475d8e5c94e3140c22b809b032222fc1a98359091e281468f8c890206044c4489002917314e45f98d0d142e06442cd80f11172154250ecd5f181228fc657809b01e239744a3d26d02c11cee39d8539143a251c6068be5138a190c2c6890105b2483433449478a72026c0c888bf06b2251c50286430b1a0b6433489330fdd28766b18bf3142e16340c880f11172388a39dcd5f1ba630246988a3f0c86026c2ca80f105b21cec3344a118a06115c2448df5068e01741c549d18cb218d2499c50308ae24ca4dfd0691cb124ce3da87291cb2235414548ff813610140b088d586a603bc247473b8e760582448c50308ae212602f805b091d1f1e2d988fe8efb16cc5a883f508722f4447f477792163b4c3dd477586ba2462346c44f1b3516b62db85fe8217189c93f4025804a042c2da8b510b6e030c1fa803108721a1c04b815324e60ccc302440386ba0d6c68443919f222a4a143c35d1bbd0096012810b050e0c1404b850907222514061901f0c3e0ccc93982fb02a600bc0f243e781e6275a1c8d335003e0a045754287a1c62d420c4ceb507cd057e28485328217042c0c485b50b663e742db828702be2fdc6c68d49159a35f404d86971b1623541c38d13020e4a8c1ac8ff082bf0a1c0c485b70b6a042c2d9815f15722b4c5388ac9032214e434b8ad10eee235454b8aad1306098c1ac82d31091057e14381890b6e042c3428a850b663e741eb815f072214e420181910b5a026c45f83590d1a235408389f901e206ac7f2468d9a2a14cc26a8107144a35cc09080f11fc23fcc24e8ffa8b5b100c0c885390b6a16dc6a78d4d0eee23546458107140e340413180f105a60a14396871f0e9a39642a885a9074a1a3486144038a7216d42d985b717f62f9c5fc88d5070e2f6c3bb83591786041c4da826301e20b4c14290bb12661cb21c8c5b50b6616dc6a38bf51b02026c3bb88d5192e0e1c6888107143a205413182d31fe23fcc14283a108061cb20afc287021606242da85b30b6e1a1c34283d70d2e353c6c18bfb013614e40c883911e9237e409e8c9d04c60b540af82830b521cb42e080a922dd0e460e78a80850f06242db85b5021616cc7ce83d7177630e46268a8318a6312404d85390d2e314446a838718620d6420290570eea1a34448410b831216cc7ce85b707ae042c1c88af715c62a3453b81910d2e2bd43bb88d52546263454e828715650e462da85b70d0a0e4407b85ad0efa06446c98d670d2e35943bb88d51422323c684828785a61314143477d8b6a16cc3428d5b1bae026c34b877d1baa0d5c46a8d2a8b5b03dc2da85b30b6e2fbc6028c1106ba1a5c607877711aa2f1c5f089bf05a613147508ea708e90e462da85b30b6e30fc6388c5f177a026c1ae869718de23541c3810713a203cc7f8410b831216d42d983d7072216b43e3810b0a7206441ae883b12321ecc3dd87bd0e2e1d4439885a90b8236dc07a90e70d2e42fc346868f132223541c3898b24f64722085c7c7072206242db85b302162ba434b8ae70eee235454c8ab104c60d5c4c48815098a0b4c4a8cea908e9042e3e383910b5a062434283d701361df41ab810b0d2e29d44a84a7d8de21d9253ac5b311aa2d8a4a8c0f70b661a14697853309aa058c51e8da10dea1e2c78b410b83121a141c885ad0f8e0f5c04d877d06ae16cc698810b11aa3772085c7c707ae062434283910b5a026c3be83570b6634c42db8f9d0b6a03dc54291051ece042c2998ff31ff613540908da3093a3f823e3c5ad072206242db85b50b661f1c55e8ac30a72064434b8ac111aa1ddc5558a9506b6098c3258e590f661a8c226844f23222aea3e3c3910b5a06242db85b50b663c54342867f07ae03dc53a89510a72064448c835b14fa1f1c32991cd03561cb4083874d234a423a3e3c697150a342c27a8c910a66098c32584d505121f1c6a94a7d8b6a16dc53e877711aa3214683826319ca42fa53ec6970b6a1a146b090bf0f9e14cc395878b096a30624a8c0f707ae1a5c6ae8777191a098c3258a7d12a2176c32984b524fe11c41688ce30f2125464a88e971ab129f6226844f2322354253ac5b516ed246607b8dc31cb122e63d987bd0e2e) (q (ReplayFast.packedGroup 6 0x1a1420b4255844e39049828254a1fb0ee401f8078a1c7096406250c380ba496408250bf81e24e22858c30f0d15423e02e8388a09b09cc14c504ba51e49b49c4479d88a203cc238879d251d3a0e74185fe9f6717cc8548fb3024e43ca79bc21f043a09640f5441d8122025c20e4f339e663cda81ec11d095d40ee08e82ca9adf35846b750338c4a189c076502d8a820dc42af414b8192052a6e9cdd30acd409e2be8634a04b114423950219842087280ac56f16c93eee02e81089f73150c72e4ab18cba2ac27d4d2210b8d3e761368e3c9f232c941ed8b1e83ef07440fb4f8d8a4604327c3d147209a07cc8c74f7180b606a2337c3f70cde0d9a7b3c7310ff219a27accb21163a0d5c58f4f4f86e211642474f498cb23ee27a2c093012a4932795d025227207c48994f15a2fe44c40fa902c9c07025c7014ed39da6460481d81f322753b4e76981ef03ea40ca769d02703e244d2768c3f7006e06cc1f24ecf8b2a2eb20f3c23703cd24de22e89369d771f1c1f84ea983a20bb274bd145209607d48ce4e6ba33641040fa913e9cbb16cc2b0466fa58619bc0f883f28f9301143e44e3b82f607a2564c6971bbd05f6318817d159138e613782989c1f3a6c1988a6d05c917ce2f9813302523e322bbc02f0aed380e1a380349bbf377c5984dfd87ea15041a385649bef035408b4ded84ba087a484c249064d10b621689089bbf0b644d84ddd8c721a2c31485609baf01646e9c3890a8215826e8c24103d530ae6158bbe836706cc7a74dcba6be00da6e3c12105952aee31c89cd0c7235bc55d4db7848a071a4e6c26d126d1ebe3d782c48d1b27343468d789a7734ec8574d9b8cb6358431a4d938596363e073863498df2e1c2098b9c985730ac0e88c6e9aff47c477b91fa9afb0eac1e18fac9adf19747dc4d678ac218c414b4d6384e209cc01a4d6184ee09e401a4d5f80c6220a6acc247038d3546459829d04e200d224fc4530a22127a6a4c8bb0cba351e31982c69a7743e40938fba9a63037c0708634983f190460f4d239c0e2d9a191c323018928b65168d23098a12dc5194a2d9aea289c25f8d16945328b425c84c71451348e68f84bb1409346669d86991a7d33962608a22945b286c2608d6c944328b45104ce399ca338c26284bb1a390fa61f492329a23363c52684bb1b610fa657583e9247933be26184c914312f766778bdd099226da677c4bd098226ca516ccef145a12dc4ff4d078cb21602677c4c509763462510cd6f144212fc6894ce59ae6289425f8d1499c7280c25b8a309993309c16b89d6998744047c383ad21f930e616989ae8d57194422983db0a221aac61c4cafa74612ba64bc6410c8a36ca647c6410c8e32fa633c58d0b2e319a03bc1f500ed323670784fc9917064458b4c858a7216a2638c58f1bc931962cd859716cd317e3308e509873144461c4c4d8fde19a2624c11321e5310e26a83d2987f098c5ed4c3d89aa0f3261dc65b0b0130e62299262983b0d7460e4c2f9a8a1a646a04c298cae2f4a60fc6490c96328a3bbc35b0b321dda60ec35b1a15273622884531ae51e8e3d192068e771cec60e82d7139912862508282983706446e38e589833196431a89238a8a248a605c54700691e561a9879498130db42474c0580be0e2c601c03303592ff62688cd297f716d420f483b86ba16c441d4bf788be38f22f8c5f117bd215e11188568dd7098c16a86ea97c31ed43c488df17c211c25fac19116312fbe13182d315312fb68aa883a89433aec72c40c1850a03042504beb9da211ca5f3c26305a603d41424be181de063414e4bdf8a7216aa5edc19110991b9639486e497b31e8c2d443cf913e0f3a5e8c47322aa242a5e3c58f1c452f160c891269787084c1c54bbda6d60f425ddc05502112bd607a870695c7091c3604acd81ea2542564c55f00be06a255ec44f0d9d2aee22f9212957310dc5a84ab188be18d2378c3d706a610522d0c6f10b412aae35282b505f52a761be8562953303d47ac4a97886e0fc254ac35724b92a360bd88fe951314fc2b14a858b663c82541c5b30acd2a0607a8a0294ef0074019838894eb18e429f8e3a89572274255481d80c62072467c063119d29ce13e82fa94e3190432386431969287611b825e94230bf417f809504f9251e049809505fd24ce089910c84fb09ec13e80349203030c12f48ff846e079246ac6391d9d22fe1bf834707e1219616c886491731a943d047d5889a184c6bf848e8fa716cc3e047a1864209d46fe4795889a122237bc5b9224513d691f81a8880b37e419091d281831ca43ca407f868e0fd2012c0250182009428187a1004a18ec28187cf08ae13e409e84f5128a3d1480a807f080a304434b8c0e880b1cd431d8503128a16cc3e983d703221f5434b8d3d149235941ac80f101361bdc20247d59bde359c525809b01e20b644a3828a8fa7375c34b8dd48f9f16dc5cb44f5804a13d428387a189ba14ca3a7c2390c0113d601284f50183030439a83f5006600c400f834d0e9d1d86018801f0205151e32d85470c691d7692682fd048207923a7c5070f411cee16a8b3e8e6b18ec2da850b128913d639d8b2f0e76009439a863b0a0625142d98ae70a7216dc53c819115fa16d45608f15150a0f5c7a28ab514220d64267855513222b643de87610e622bbc27a8aa104c60b4c14147358e76) (ReplayFast.packedGroup 6 0x1894199833b05922f62414c093012e140427e86331e8a216c40b84fb0a5e00a47c68019020a3d84330802b107e0cec91781a9110200a40908095213641b44148f72907f1404049809709f600a47c6812109fa18943198f45054a216c40b852f0032041416483331ec2006401581a9107e22d426084c7125d22d6048809521523b4c16c88b4907f1a5c41f4829825e20a25ecc62f0c4a3d8433080bb005607142c084f489d30f6c5ec84e8a10b025c0488375082d3e8e0f981f121093d161828f4492f73a7c4bd470b8c4e18c42bf45a38072168c930870b0d7120161d988049ec33d844564f958122025410d80910032025401585bb035e08527b0cef91ec20ab446988129ec302ec77c8095012637cc41886271ec13d8e13a8f4492f725cc34c897a9ec30cc493f4f5f9ec23e547af81ef1ec53e560f881f31f293b563138ed492b73f942a68ff0922f140427e48d9922e256c49588cb11b221ca7c9c485071937ce04a80931be50bfe04a809306120bfa6f9c30505fd228e04a8093060e37ca440c8a322ee07444404f619ec23e4c0fa8fa2a3a7188c31391d2a5a316e42af47c18b6e1f02967c30b11653f76285837f1fba3312966c309259a077c53952cd806a053c50852cb87d6149427b49718b760e144b852b9822a087295ac35d121530de34b8c3698c338546308f4a9f4b3e94628524f89aa148c2994c758c6e18ec2714c678d2e31d2630c3ad1e6931766338c5d0b2231827d2c35d188106ee30f86830056025400c80911e8a06ec1524aef819e033477a4ac581aa04624e4c697170d24b63088282911712d4577888b158a131c49692b50d0619fc92792f526d602147d289c9188a030c95c90e3043d4ae631c863b0c7a1c040788b20a49f2bbc44581351c293e969b58eb8958b2b1495c4aef8c6e18ec31e8aef1ae728944ea80f713212bbe31e8fa515de18ec34b8a2695df03dc927492d8c762bbc4964c458d024afc0624ac58c6e18f426380f501e62a424e4c63b0c7a27246b984c7158a03c462252c9a5be1d52963c425258b48748b752c388160e3a959c16b1bed43f606790fc9ae718dc31e8c550c6e18ec9598d72a57f149c71752bb8b2228ea95cc6370c7618f46288a2501e22b4295bcad101ea2a4295ac63b0c7a205a577c6170c3a01bc2574a1995de162c57c488b91162862959c0f51461286631b863b13462de42638b90911712d431c888b2566131c4d385970b1a26b450c89a8a56712d444586370c7a2cbc07a89ae9433185c30d857f0c3a12a421d84af0bc228625bfc5e10c012866037863b0c7a205c062488d87aa17a4917488b8c72186c30b86370c7618744458b7d111a2e142cb858d17062dfc2bf84a90876178406249c98c7618f44e4898501ee286289fc049227d0f6606883d88d83196c16744ef848a1b021a6c34d09de4cd2956c63b0596364c49f81208f8b00743e252ab84e20a5a950c5bb03463c8294ec5bb0ac14a5e285837f091135be6b780348dbb19f433c82171da10656066822302ea00f40f7824d0dba0652949c63b0cea140c3454dcb9b960d1c01b52858912017492a52819d02141c267927b80ba122293bd25b089e49da93cc31304d20bb2939c5b90acd49be02a80aaa4cb037407084f89e17115478552638c7a0a6433e86349a8f18946a34f4d88663d32930c0c700f5479e12181eaa3cb142c248517b86b2153a8bcc4dd0f2d45ce8b9917923ca15cc8fb5173a3ce45cc2b5917aa3cf15bc2b691e689eb13d45d18bb50b162eaa645cba319162cba27ac4f5174216445cf525f8d362d1227ac58d0b2e2ea20cbc05109e9010e02181f5032e028292bc2930f0900b6016838aa4a71a5c08bc69b149d036606c8116a4a310dc361524f8d2e264a924c4e502a5490e1c58031020548ce96b833ea4630b8c912522d892e132a90fc03900f142061ed9080a43716dc2da8be30136342a528ca5124331a64526521782a2484600d921096e72dcc04d8b1087b308a41ec521180620e2a906c08d044607bc95a46ff8dfe1b12903c181047e0712902c0e3024148060d5814704da0b74185805b053106662b7819907311eb600680130f5947ee8e584fd09f2158c1a38a96863716dc18d51f98d0e181a8fac0db024547c62928532a3df03dc75051e3884611128f0c05f036147760e081a8a3b30c1c14e4f318a0e3cc28e9c2970d0e15825f9cbf317e147362a2858497e71a5c5f951cb8c5e13e427e834f152d472621b83ee9f3b18f47ce51b58d12122a8cec30b233946b623084aea34b0b74945519d85ba1ff2887c5390e3e1d3488785509dff19d477f519ba47a12a28c8c05f1c053cae0e781f31e55463e0378a1101c600d28c0c5730ada46e28bfc0d10a3945de04a8091042a21d2415c3fb10553b5e2188ed6a2eb109424b8ed6a2df10ac1a28396a2db038c4815155865a1a2a3dfc16d0f7d44fe1a083a308da0d823b4c7890ed144ee15491aaa273033403d51358eb20d8a899c3791e0944c6038806f0c62188c165512384ca1a8a887cbdf031a073c10b4ee18cb63b82886cfdd0ac944162d9910186f22302575cb510b6a2baa76dc243030e3b6a002c42500093c9e1148f26885b143421649758b7a25d2662c5b91989028606480a09f1b14047c6419d8b76067271cc3071c71382e2818e0a8833036c09044178832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53427283f50b7a101c34546cb88420e643bc86ca8f4f038c7f1808b016e10841178fe700d206f4376827d1ffe4cb4992801b1fea3fcc7fb8573068a05141cc86cb97b23d6a13ec0d3005e10ec21c8ffb1fea1e9c766425781c63f8c07280d3005e0c4413e86cb0dda254c21d84391ff63fd476682eb04ad1b2e76d80e31fc6059c1178fe700d2022c05b802300524bc40de427d9db609f212bc2571fd109f67ff80e31fc6059c1178fe700d2022c05b827d265a4c9436584931fe625847378ff1073e021c4ad8f5a8d9709f47f98125045e3f9c2b980e31fc6022c05b816705421ea213ec4331fe5095e0f58ed903c908be0718fe30116039c07280b71c3a386c11782a1057e3fbc0b38ff300d60c9c7b08fff04fa3f442198fe91db6390412b86ca9db717d47fb47a785ce07aa193c02f038d08be01781c4816f3d54110802f038a3d5405b8fff045e3fa47e8823506423fba08dc7a7023502de7aa822101a600bc7b5843b08723fdc7f98ffb1fea02dc0e682a11c6e0c9c7f0849d0f7e1e9e923916e864f00bc7aa8221016e073470e8e1b01c6039c16182bf1fde3b6c775427d84f2038c15f8302816f3dac7f984391fea0d1421d8ffb1fee3d5405b80d30062006c01180291c3a386c2b48ffd07560e643af92e7064e0b9c13e8ecd1ec203ac7f143279ed615a421c8ff508763fec7f98f550442034c01781eb1fd208b47f783270f4e0a843cdc79b1fc13dae11089538046254a7b0c57b204d0c0e76c86a506053d567f382251fd608c4793c3331fdd3c2e15382a91fda0cbc7f74eeb845a3fa274fc429046a4cb2745c4230885094e04681ef04a5391638184428beb033c2fa4e1387421f62387c18703d5033606685f580963d6a2eec507091d00360068fe9073a15a473d45d9854207121a1c30f251506fe212803d07860a6c35c8703019e17dc22440d188460d0c1f1404b9ffa4dac7fb8fe51fe6012c7458e12801f15a47fb823f1fd2023411c8feb048e3ffc03382210186034421485f5282a4ecc38792e70bb217742d286931fea3fec29484e509e63f8c72282eb0299002e0b5806705520024996930d26b6003c0df40098012002c7754e8d9fc238fe15f8fee9b1f03946c745a1892612742d04c7d82da05a47f089f31fc529f61cd895b875a3fda468c08d045a4cb2415c2131c7d1d9615a8fec80a7014c5ec46b58ade3ff22d0c1231fc1066600d922080970d0471b8425017a29f4025854d1fd603442fc81990ade3f9c123859f08723fd44688c7d1055167e03680c48537033c03d41998b3e0e62025ca7d1d163fe42e88ff1068238dc212936b1fca256c025833b1fda06647f386b5245e0a6c00e8d590ad22a241cc8b27134e1d9416c85a094fb3a2c7fc85d11fe20d047ff85ef26d629f2745c4b51d0a0f340424e8580a648ba72bc0d10bf2112271bc3ad07520e847ad8e139ff217447f84a7d8ad63fc44ad83a51c6e167e53e859e869b10dc1a64ce7811a3d525ecc39f24412bd60688233075a3d32565c5b50c011f9e7fe87259e4e0eac2fa80d1084a1f9c3924a8ba6d63f924b0c573068210cc1ce46e98dd212ca1d3c3a71f860eb48eb43a787420e9c7e94939852e4a2c497c05b0209247648e81f303de401a48ed00303e2436a486c3e7144d13a622984e8920f395c85b48e591ca431c1ff8ff691cb10041fd8ff491c718e431e8179035d238602f838e91b3016431c863b068e4b0a468c3fb23c522260488889043922d64cb89a101ee25f2440c0cf078211249f8807890d34e3c22248539cf639c410e484180220e5a41fc98b159603d454543e7a1ce0f9c54940e981d2054241bc3ad07423f12419cfd5076647aa417c45513a11bae32386ea90531a5c4b74823889e12e4238441d8b72107240fc45101e611c240dc1d1101b025c04880950126026c818901907b6050c486459186f2384c763441d8a160dfc20e40bd9ec222d405e880d0b22236441b82d9107e16e4842891d0b2a13244b0853f1e424b440c6835306fe2bd449c45919ec223942cb859d0b22238446886f711c5203645a880d10f1205e1bc8f0a901b22d44148f61012e00a400c80950126040c41f881710823a1416c8df9101a206c41788231066050c8404817803200a445a8103017a3d8440b887510d2167440f80f110a521a641b80f110d121d628384db19cd210600c8029116a040c7b086610122025401580931082383c19b833b1f2a06a4440909721063fa40fa88749083006401488b5020620a47b08907065a0ccc7ca8840920f025c85280952132024c83f8df3213e0bac48388fd07b6243241fc0bd107d236634d8f609113006401581ae817b215445a8f611d3e02f46f98331108106c626d882c817b3a7c05e8019005622d40d8888910aa20a47b0869711b1222645a8e9f10aa3d8419d8841803200a4081809110f22104444881110ea0b64078809b1fd902f645a80bd003200ac2d98e9f03523c8474148b5861624bc8d28e8d116a46747b58e8b0b662f627b5c097012200646688037066648bc3374e8d805200647b54bd990c23d82497c8a3054a22d674f8843107f22547468f609053025c01480190126216c082850109fa18cc7a288290616469415682989053024c04b850109fa18740148f8d024219d405e80bb1052492c74f830d0b76179c7ca8e9f0c66) (ReplayFast.packedGroup 6 0x3fdc0388003019a012c7ad80651ffa02f42fc83c3018a10840758ff30e4a3ffc006843b087207347fd8ff50542002c04780011fc20afc12a8fee8003127408d916f00024eec35c803e81d73ff47f985690842012c7ad83c300061c947ff84391fea051499287831cad000e7f580031ff901ee90387f1043900fe1d6829a80130f04004400380963d6c0018569007e3f9c7388fe502323fca01fc0030ade3fca001c003112e000c038806f1daa00fc32d833b059500fe00180711fce01bc7f0803f1e0e3fb201fc003065e012c7ad80711fce3fcc76d8fef0462028c061400380f603ac2c180eb00f63fcc3858ff700963d6c1d980bd0006387470d814d1fca1fc40bc865b10563fc4007803f27761ae414d40eb81d63f9c7388fe5029a3fca0bbc185038d05360258f5b023306fc7fb40eb80f63ffc0258f5b04663b6c7f9843301870ecc353407b817a012c7ad823d1fee03142fa8421087210ec7f98ff51ff60514047932500f629bc01e8fe51ce2030c7f3407b817a3fdc0258f5b08723fd47f9814527761ae4992808f08763fec21083c30bea030c7f3857d00f6012c7ad80031c3a386c000803f007a3fc47f287f102f220ac15082bd0f35030e7368f26816f10e411e859e81034c943eb8396801f10941d082da801b3ffc21c8ff508763fec71b8345011e05c403585f50842000c0da817903023f947f4822303de00341298e41265a215c2fc8713264a075c1cb83990b4e168424d8499093a112c7f082e91c7d003663e800b82da05bc74640098fd201ea001cff30146008c01480091ff6003c00192351ffd000e0408feb001a05347f080031fce3b6c05b8ff30ae6002c79340819fe6000c7f3804b1eb62bd47fb400f801a000c7f38ff3029a3f8405b8edb001e3ffc2b9800b1fde08ec7f587e71fed003e00680031fce05347f080b701a609241218fef1fd205ac15485d4800700247fd8ff3029a3f84075804b1eb6000c2b4814d1fc2019c00782391fd6033405b823f1fd202341228fef02d64cb49928a7d1fe5000e0048ffb001e08fc7f482471ffe023405b82391fd603340a68fe100ce09147f7816b282a020400180c301a600bc35e81b88007000c7f18ff309ca13cc3cf8ff481d7125c12b400f801a3fdc7f9814d1fc2034c017804b1eb60eb4193856907361d8c92281c5054239fc08c8fef025a1d92006cff3029a3f8424b8ff903b6002601780091fce003412285d900123f9c006814d1fc205b47f9849d00063f8c05b80d31db64c340468fe905f23f42006cfef1fe6034c0a68fe1001e1efc37193bb261e00247f3816d093a019c05b8edb261a2344006400f80123f9c150814d1fc205b428680031fc603ac01781c9038a3dec0074009829a3f8400482a902ee3fba004cff3037a3ffc2b9814d1fc205b424e80b701a63b6c004930c82ef05dc7f5814d1fc20a9c11741bd82ee3fac0a68fe102da3fcc24e80b701a608f476d81bd1e164c320dec0031fc600c4017808d011e3fa40de8ff482ef03340a68fe102da3fcc24e80b70d6a05da0dec43903d6053c99a417796a61eb41ce40038052000c7f58177004603340de400380063ffc0118029047a3b6c0dec0c500063ffc0a68fe102ca022c7f98067016e108421c843b282a3fd47fd8ff727760d1424e8e37072d05de06680031ffe05dc7f3814d1fc23fcc1248fef05520794051c4251fed000e76d8ff3086605dc7f38573029a3f840b2808b00ce02dc720941525824eec0de827d1fd608ac0518f5b0026000c1ce811325f909f60a68fe102ee3f9c78581bd9fe610cc0a68fe102ca02dc04581771fce15cc3d44177805e06f40bb80cd0d423faa0bbc1bd04fa00bc0bb81e484fb3fcc0118029084210cc3688ffe84af14bc7fc41e59fe605347f0808b02ca034c05b930d092e3fe424e81db8a5e3fea0dec13d029a008c01481e5048e4bc40a6813d03ca091c76d857b1fc205940458ff300ce02dc06980310036008c014802f1c3a386c0de924503b61efc7658ffb092610ec29484651b3607120f2d0330e1615fc31780ec83b700bc2ec41b9a61a05de15081c8829b3fcc0f281db1ffe091c7f3814d04863fa40bb80b70d6a06e20a6c1e503b63ffc1238fe700d2038c7f182491fde090c7f482eb047a3fac06682570186022c05b80d300621c149ad92e7265a053421582e683b7076c38281e504fa3fac11c8fe7046e3fa40bb80a31fe5076e0718fe303ca09f47f5823b1fde08dc7f482eb04723f9c0bb8257018602dc069803126864b9c0ed814d0b4a0b9e27293351fe909f67f980e31fc6095c04587e51eb6019421983d91fed08ae066857304562a2a12bc1e501c63f8c05b8023005202bc0b481671ff63fbc3e8804b048a3ffc7ad8fe71fe6256c7a641e5804600a40f280c4845f0cbc7f641e59fe63fdc1178fe71db607947f4842104ae3fbc03480e31fc6022c05b80d304fa3ffc21d84391ff63fd40b481bd1c821bb49608ecd0f72148213ec1770842038c7f180b70036028c2b9870d19ce4eec0b486cb1ff60d1421b8ff483cb10841178fe701c63f8c05b81e502d23fec21d804b1ffe3fcc7fb8f5b0ae638dc35341e58842095c7f7822f1fce01a40718fe3011602dc00d8e1d1c3606f499686ed264a09f47ff87a71fe63fdc2b986cb06823fc40698031005e07ac0f282e705e6)) (q (ReplayFast.packedGroup 6 0xe841a0800f25920d8a219c4330735169618482fa81a316940684def8cba12bc78f862b0c662ac25e8c64517a137b626d8deb8a0e1242460c8c10cf229d26b7d203091d2ac65588d6e9ad31a5c34d8d6891e319d431a846508c600d22d0c8f10b424034200910a9bd316f49134de5887614a26ecc411169d373e26484bd145d36c6242810699cb12e467242f7812a3cfa074c2f701d1364e94686688f6f18ec3db4d75860a0bea6b9cbf5166112b622e84ac9a1f08bc4c780f713a533de6d886991b69325664a8cf713d612e44f04cf78976131c6514c9593be32542608c9a99e33e8c00047e5a48e03623ebc7e50fad33be284841a85b70d742d882da97d703dc227835d17d51da63b08f888b53114c0a185a8878f12dc92e8769078d33ae21c86c299cf163c29b917a99c7116c0814cc1a52e18bc6624ca59ece4e22016c01900592b4e7bb812f20e1243656984c3156d0f9e1f3890d15a603c46294c7d820e2a1c0814a1b823a03b20a5c15b0295272e92c8fba845708ac50d80f7139531e6857869121a131c622a8e18989f0f9c7729282989735cc95b80f301e23142604cc091d0108961128a4c988f148c0af4c3988ea3a9c39b4c0b9d4e0a22086c10d120927660a88f8c821b129c4ec810c981325947c6470f8c4e187c31686330e1d160631886270c5a18cc0c38fd123ce16025ecc15109f92f46323864119492e5e60f865119810be613c82f8906f0eac41b482f8c7620ba36ec6770db92dc628091f096a710a48bf414b82ce052a1f0c42b07c103461fd80d092b7141c4ad43d98a120f6257cc4251c2506f62de81bc84ab196412a4119861e046205bc097016d2bd62858c088cdf4b943374ae58a024b2a567c0c7243d0c6e12e831a958f00e49304abb8cb2473254ec4951dad2a3e2688cf0942316dc5084a8b8a0631e2543c455250129f613c8d9294c70c3479b4a1f8cee3b424e6c63d139924de33a8936836719dc0d94a11861a37b23d4c7a919c5151e16a8c3884ef09dc2a349d18b362b9237ec30514211a4e02d928682cb040c083805d1c1503660b280d886570cac345424384862f321ddc6251ce50e9e0b786930df909162d985df19ed076e0ed83a707620ea41d18fc083b7076c12283bb076a3f1a122d1cf07823ef20edc1db23a1072e12281ca939f071c73885430ac11f8613087e092c309a4762495b89ba122a44bc8971f41254e21d85e68953196422a84a8928316f45cb492d8b6e492a48ed275094521fe39987868cd716d420dc87f0cd6106a468c63b1c3d225e74c878c90af14dc2c78574907f0d7422780f31299076e0ed91e883cb0c340f2482b81ee11d23f4c0f702b91f9e6e4814315f51f963f28de50b9e37aa3f2c5c50b9237823ebcde91be2170c6f747bf857e22723dcc3751e091eb66ba84c714651ea63d484bd19dd1ea63d484c1098e343a3d4c9f9097227ea3d3c50b09111e8e02e8f928bab175448e90048f3f115c74084cf0a462bc23cdc5771ca51de629f89d08ecb12bc06d8cae8e6f09941444725a0d23e7a0bbc2c9059609140bb471385c6042e08588f28e1b0c2c17182970c4e19c2383c4dd244916a61ed87a30b511c161368aba8dff09a43f04445884a11121b0c04506c21bfc04f46ed83221ed439486e5925a1542368c35301de306a365cbb50d7b1a5c5db46b58d361a645dc45fd8bfa1a2a353c63104f209dc43e8f048d431d842a49267003a040a30ac5370c9a18522fac37524e517ce2c68eee846710dc11945d99f820ff47df45a191e243fa2cfc59f0b422dc22eac099123a43640fa90e48b4f007401781048b4339d42cf835716c5167e5318e748b0f20fc2c380f301ee273a2c3ca1f01e2312a2bec0f70e0d15ee1ae8bd08ae7038467542ed8b563a74176452184da3e74605449b861a16dc949449998f6068c0c0444b80aa0452210c0f105a604ec3728ea0837f1a1434481bf080f1cdc14e439d873a162c2c98b62873b2d942cc8b9e8017002c734839d0b3616546e7439d9cd20e746ec43d98c2e188478c439d8a9639a46384399805e006c0d6438198f6158a1a7c34f07e90c9e2da920885f33a6c6fc832101c639ec16742f38b6e097430342e9861e358c14e42e78ac6159c318868705390b6e1ae854e85530e042c3427d8a7e2a7212bc30b233a016c8d242558a8a15fa129c5610d0e1ff2123c641173908fe31e830b04da467416e91a5067a0b1c02d847a84670d1c99a42318d4a1b02117c22f01e603d4547422f959e03c4627422b84562b1c0788c46845703cc07a8a8683df025c21b80c48097012c81f902903de40d2112caf901e231ca099c687067904a6094907721e204cc7c5412982523df409690a6825304a40938fb084473ecc066822320de04d47c14223825e04ac7ba41eb8c723bca0f2c25d0679076e1d383b91f91075e22a9296839b03dc7728474837f0dc41c284871aa106f633a8505037318f485841b786e647920c0c5bb0ac9053636b80fa826f098c54c411b8202224400141198342040414e40eb8c62188c16340cd8be604c409c81368187109c0b78752814703740a9404b8096460c0f9913c809707d40f89136801b0c2c8d2400b836e39944a08d40800709bc8ec40019fe6028c0258f5b000603340008fe7044a1ad40618ffc800300041238fff00063fdc3f38ff28003) (q (ReplayFast.packedGroup 6 0x2232665c4bd0992268a3a0c1010e813136283862f0a8a302c1c58e18860709d478d88630605086e10b8c4d0435166e5b5859b174931c631784b298db16d42ff4955950e2552605d27b09152f8e05e8ba78b6a21ec0af4a7d950e133c4aac38b18e123262f080c4916f132468f47ad8f5a12e42608a269003177c2c147b18e7e165c35e47a784ca0b6454c476784ea0c848908e9a8e87148c464474181fe00d239fc69b274d1a5690282ce8c97036c165461d94fa371a30ac44f01ee302c23845898d0a1222275c45f12350aae06e810483f30c8c45b41b5985e34a46438ab5199609a46a283130c9634bc0da81f91a4a126c6048a0317c6347408982ab186a0b4c3d88bc48557332c0da8ab503f2349424d8be308ae19d42838cd1243634f40e892790e8202a43a68ba703f507e6134831302864dbc3a186f903f23474288845309d507e674080ef02b906d655a8269062634540fc8c350f4e06d45f1895505121c9c9a887cb03a234f20dac1f9186a307439f8d250a020c3433a85b70d16186c30b861d03f230d413483130c9647bc393873110021ccc9a882ab26de06d409e8f8d09f23474286844f0c2a1a5469b85c10b1107e639f8d250a0219d4134831319a2387490d8be31a7a074429c927905da1d042e080a918da07e239fc2690c96050c228936f0e7e1d9c29c8d3c9a531a5c5b544ab88aa12aa681c4cf18e112ae74084cf095533d62638a04895b148c2564cc38b6a3bfa5d3c18d174e4b3c1eb8bd8837314240dc4c2f9cc630ba63dc69719111da63b48a9698eb09a4178c1d105e1313602b81ae988b061c0f44c3ba23e0b3a60ec2d3140530662db88d085e30f6c229814305e213b2558c93b0ef52a0659a82d7133929ce3d9871717bd271e22a891a92f349940b2496b84ca2f6a060c65105a6030216dc5a105b604b44b5897907fa0fec8214979a35e100482342db85b63d1c1fd84011ed125ae82491bd07fe46c24aec95d1639258e7ed812d2221257e2608d0292bb0644582495592aa30d2005c00b238525560c88be2929721b44af493d8b4e0a7249dc15301460e640014017802e34a2493c0171add0bde00b82f69247005c6f748f1802e23c2490c01715611a4e00b86928dfb005c37e4381802e0e02353c0170d4d0ba600b82e88933005c24c41ef802e07ba2b9c0170ae5247e00b89229237005c60c41bf802e06fa290c0170a41245600b91909223005c93848f9802e3112475c0172599239e00b8d9a919f005c63d48c5802e435a45bc01714e522be00b90e29153005c91b48a5802e380a382c0170e090c8e00b8322912f005c6b14893802e3542447c0171ac121f600b887c910f005c72347d1802e1f42441c01724d521ee00b923890ef005c90940c5802e031201ac017006921c600b920290db03dc07989c690c7481416441b98b7a06e2428c2b702491bfe29c86fe850f0a1c626483d8b7a1d5a16ac2d905aa276a41cc5090b6a057c1f482810836007c91e474583a21d1240ec58d16c9203e1ed88b69013345460e8d2e8f4f2a0468a47778b72489a38ec5b5244d17661b687a689bf070461d43bb97460b6459342df9b1e048216dc5d91ec904a60d185bb1acd02fe2dc80718a123342037ce65053901b62da8cd080c739a414e4027898e03cc16d4023820a0a7200bc017115e1a5c45440179cda220c03188a50046005c45482d7101d005e15082d1017e18dc46e887706160c9c00b80bf0fa649fc38e86231e09005e4438027002e0e2c44983590542223c26f40238eee21ec0118ef91071008e037806305a201c4162832d05be01bc03182d100e20b1419088a5110602fc0118ef90b662354488886d11a2140449d8955098a1e72011c8a51106018c168806f00e20eec05f806d004e008c00b8103019a14bc2988cf5025231d4193838b1df6123c40442df80de018c1688071058a0c8489883bb114a220c05f8023002e18f418582df1dc22734006832712f224444b1891f020a249c2418e1d11aa23144ae896b0b1e0d642e781d10be11dde34b88ae89bf01bc0368cc2826f113c3bb410986b614dc44b406380c604244548697026e2482060c11304c6030209bc13709b638fa09bc10911521a5c43881371c8220f44a58023002e24f4082882301e61e4437386fb02760574089813d11f23a6c00689151dce239a09bcd5f09aa38fa084c13711ba04dc339881d09be218c031891b026e008c00b810905be23ac089810500c601bc83780f310a104264318063123601bc0368023002e0424467822301ea14bc70f413789be018c17082e31caa39b448d886311d6233c09b881c9cdb138471f44df9abe137c71f4e698c6620b26dec5031b79399e8bc84dd0c4a20b2732c633091d390641e84c1129538fe03683d49c6f02bc03c4e1fa0de428c24e90aa99eb01c403783bb19e925263198298923f01bc036891f107225244b184bf07263f2409691069c3b16dc0dc4e1b8a0e14ca571c5370b16153a41bc4570d3d20d65b48ba30b1e2eaa387c8371fae20d48f6470b8c62189c31686330b0a2b8c385424184821c3a41bce67106e3f32696c5b906fe142c8004c7f8c46189426f8c7e904703cc4114d298c7634c423f869298cb150c0bc8560862b056499b850906292e866948c651a5a2e82694cbb51a522da2709c82b01ee302a6f8c401008a) (ReplayFast.packedGroup 6 0x196426884550eca2ff245fd00f16360b5c4cb44358c6609cc65743a7886a0e9a42ec29705320e6449747a784e224f22bec0bd0afa1bae3d386048afb062c05e857d0fe22004441457d8afa0cec31e818b0e1623ca332c60f0aa907e618281f88afb055c37591051e5e2a141a9818d0af9198e32c8a648afb1a5c332866314d62cc42be8b868dd74a9c42e86970cca198c0d58157031619845988ba5178a0644396871f05ca451426d818b0cc20b945988107210e4a8c29c86eb11862e1a42ec18b1cd120c632286471941201629184aa8fcf03dc4a8415782ae37ba2f4c8c91be9166e740876112a90f362de87b682af055c35343b78fce33f21b7c53f1ab10bc61b882710e81055e0ab85b70b5a177c1e641c58c76271a0d4c8051e4a3ef41db8fc682fb35f47d883b3236d055e0be859b0316055c28385b3150a067c66881c50c4229920abca8502fa18ec2d98507128a38ec797853f1ab2062c0ab836f0bbe22fc0d4818b1cd21a5c5988a6b16b22ecc5bb8b9d16320bc45c941a98c76141c4a284570aee2dfa0abc63b0b66141c4a28f2f070a40b454280bd0a7e19647408c09035217a400b81570bc218b44188dca83532a142d9853f1a0e31940d4477b8eca3a02370c5b91dfd1806083800082fb05f4353436f8c021fc42c1417d85e6166c54280bd0b6614fc0c5836f02fa067c0e285830bbe220c640436f8316166c2d98a850dc2067c0e288c506de29943108cd118f601c428086971a3e2f9469f8ab7199a349c63a8d0c85e3098c17842c184c618520bec5b30c722514182857702fa4a6c3bd885d05812dfe2808bd8918b0dbc2cd8a850cc2020c27183ae838b1fc45bf81c48dc3166c2d98f2f150a017c29f8639253606a4160817918da3b7c28485df0dc21ffa1b7c2f30b362a1479785b303160dbc33b865900be14fc31c80bd19de067c7328213118933be18286770c7202f42bb93b502fa246c926845d0d3d0dbe2cd853f0cb217a45428f2f00be02f431c818b1cde067c73288f106de200c1c48dcb254a2aea1b7c5b306de4cd46774e6f8b6615dc94d82c119de276499a4e698d2e2d22732c63d0e1539261b792d0865339ec1944e419a620412701c7311f4d35661bf92d0981b19848d3487d90fa158a5d6c4d512ce2dc41f84aeb93621a644d646bd8d2e26c20c5c18b0d4f1a6c35e45898ac6159c31785888b5315042a187408b3b4b4469685958c4618c4314862f0c7210640bb4329838e08e410b42db8c863032122c2450cc2348a122c59d0b2a2ea2118c99d05b62d6a0e6c3290d15062e17981cd031616cc11885ff0b82181c75a80bd0d4e18e412b800d233a0b740cf8e6901b6037474d8245139e35647208e03058a18843dc832b0a021a5c5ce8bb316ee2eb45c98a6b16b214f42d441cd95d6062c2d982311d6a223445c84b5017a16442bb8bcd119e37e4782835303992bae0c582310b6609142c885670ac239941a9862305f2223425a81cd8cca1a5c5988b8714d607345ac48b980360df45de8e64848b16cc12283cc8463062c11885b30bfe181c28386391c3e22e421c85150ffd22e62d98eb5117108c65758def031639242ef823095d7062c5758dee9c0716cc2a1874f0c4618c470182cf065e3202575c639017a3cbc542805f15d600c41b78349068e4a6c73b852126d639b2575cf2f150a017c29f865b0b6618e405e85850582223c0e08c6d1dbe33bc47885df27162baa736cd45006d39a605e887d119e157a6acd19d033e095c05e86a70b661974720922f10fa0f423a7c1c71ab21d3a732c5b3017a159c7dc887c9c8f14546404e4185ba003406d8e029c7f197481e42c18b663c1416085609c3f020c04385669c070b2c1648c651b6d37be34b8ecf16d52c0e63685b5160633ba0c4cc6d0b6a06246774b038b822c0a6cdc5010d15363e019801f0359062e0c589d193a235be34b8ba49ac724c421b88c8989f106416249d18d2e16345d6481d93a220744e88b628f6336f490b89308317358c3d8818b05e6313a26fc0bd09be3cc26b1c59b09b62232697c26d05ba467490082c6989f041c2d3919d04ae06b2464c4570a061b065ec80dd09f9118e69482ca879b02f44418b7f0189062e3d8818b0b6a02f475a85ff0bbe0312118c0bd119216b20c5c00d0f620bcc0c5827506423a6c6fc86a50d8248141e6852304610f3601289671a5d062e2cd818b08c60f323d3c5df1191062e332818b096a1e9c0068c4e8f4f1e9c6b0c52320fa27623d3c18b001a1a5c5c38b9313622d643d38b3088c7062c1c3888d0f62062c1c38d1d00e60bcc00684b508c634bc3328c4f8d2e2e1c5ce8b59189e2cc245cc0bd0189118e297850105e6196c23188b91bf1118e0a884f9239617a42314d2f84ea0c8411845e98bbe15fa0c5c18b0b371a5c2cd418b9bda02f4798800d0f620bcc0d584db0316137e19987d10c09062e1b98df524a202f41b4837b111e00dc26f8d610315137e41785e91e3d08c674d8df9223e08c20c5c65b017a0da41bd888f1a5e070426f818b059e02e49028e9a87770eec4d34d618c5e06c26afc63b0c6a19ec2454d518c7619d422b86349a8b14543374d2f8c7621c447345e9817a047425385e9123d13ee186821c88cb19fc303446388c611941f8815109f5192e14c864b127134a613682b70242036c14c4d1d89aa)))) (q (q (ReplayFast.packedGroup 6 0x158c5468136843344448be82a7043124265ad813b05a20c2c31e84e30f52280c6628129034e33a445385c7135e03344b18291020a038405f925912123ccc7038d40921329d4699833d254a24242c14d3388f6097c11e8582998b020c5ad813702760b4450187a909c62a365d0896294070c2c66c826d124d04de3d4813714050d462a28583222e0d42512c1a9185d07fe0ff8a8c88c70c2c136865b08c60b1a09bca4d026e2892231c26d0cb6118a5adc13b05a20c2c6628ef9244a49fc25a86250c42189c14b829900b6041401880dd0a6214bc27c8d2b07122d6a695c0bf1b892d6e0d48b5a998b0c2c4534b5b966a2dac5af8b6116b61aac4ce4cb7807600e40004cb596ce1c3e34c8b6a89b334e426c41a983521c3a658c66f0679323602e805f053d0ef61de83b9078641621ded063077a4152642c9af097e2e42156c2dd11460ab2516c6b5176927ee4d78b91168e27ec089910893f72e441c98baa80df4c4c041808700dd0aa6242836d0551229e9898083053d170e2dc87b6896f0c2c3f892ab0d9105f60be8fb523820eb48dc43b18e820a6209dc30b027612d43d48e3105c6336433886270ca628b414c85e326260ec469a90f723763edc24b812f13f50ec625b83b11f6d12de2e28d850b9e12dc6d3413b82761ad42e147a382262e42373cb7507b62e6a09bca31026e28f22e1cbb502770c2c1718ef90276170c469927f0bc634e431391c7052e46ec76e901522d1170e09d82e31df2336418588d3244a49fc2f186210c4e0a5c14c808300b6041401885c3071202fc3d145c3914e1b9c2e185c51b5629140898cb4975f1a6451f4aed8d3228ca520cb3902262de2513c699144d1b9e87a90eb074a43b22d8c0f30b6104ee09d8b8e8b630d6c2d8890e82773be41718cd9135a04ec54f811311a62bec2f18aed0b9e43da09dcef9148226b447a80f30f221b9c09d4a419ae2364451182e319b2326408988d30bc6361487b413b8276044c5a244d99a6a350a1d8c3b1237502c626c80b0924f0a5c14c805b24510c0671c85d304de028c18088c489b31364728427d86f209f48808a890d0a0a4c49344d985c6136425a922489b30b8c26c88d309c22ebc9448cd90bc643cc8e28a410b92292c65d81131b5d29065208cb102263692624d1bb22d215bc8e340b1816231245d84301840e0c02624c4b5246102c60588e50975f291c17192891cfa336465b8c491b59100e41081a3073b358c14f40b185c602c491241559a6634fa058cbaf09ba2e0417188dd191a02c426e8155073a0c2c094927f19d2189c31191d30532069c08292590abe1a14297926519090e766e68d5b1b3e34ac6628593087e0d5c1e341558a96100c1c3839d236502c626e82e30a1237142dc8cd10bc605540588f0e9b8b0b8c185927f0c4e0f6442e4c8d85c6234a642c69914962bdc67c879d1b89242e34b8b768f9b141c1e784908de31ed43e6890b0de232121f4c3e902bd247e22b8c8d068e13f2473ce3d123e239a004c4270011249e0cf892697c30254048821c880f4a0c20980ef06a6101a3f0c6690fde14e43f08be0911316dc04a88889dab3e342918ce49da31a24343910c870b3d3c037838511253b3e0d18843061e208414b836b06fa225a3cac19b05d1153e29c854f0f2a1a8a13dc27b03be3b36051924c9d9737b468f819b00c50aa61548298991b115c64689309d4f07440f490349d4b141c40b4e9d930612e44c24e9983460de424c446988d2242a746ca09097a27da73fc985097a25fa73acab9006d39ce141860d0cd139be44b829699d30c1c674826f0ba638e43ae81a70555387633a85011c393816468862b087a123c76393129a1f0f6c702878c845f343c1178a22886b189c21a477b8cb21154267877a998b37341c98d2a929721b44a58a7e98e3049488845a9998a10742d48fdc89330c3c4598499030218c408c42a98c660aa241ac62318e1207640e8834972f19145cb45818c3e1602724c2d31d490bd62a08e4884830bd412045218c7a148249cc26d127100260678008939f08e44e7494781323caa475c947231d1266421849885ff0bfc4754d6380ba1f7266cd1f5024609cc66749f18b7215824f7c9ef0972131c4f849ef93de130466c4af58c660a3c57a43f191920fc44b28d629cd31a6c5584e65842601741c74e4b86b60d645034bc38c7a04645e14caf8cb211542688cae9c8f347c7634e11898613245134def8c7a11547408a8701fe246a6bec3530aad356601b8d27846612ca57acaf5055309c43a082a9112d08668cc91c3043245f268fc37b06d21d0443881b09a1b122424884590e81341e385829899df141c4614ce9833e1e9a672c9f3096133365a282d7135932861ba92d10a1216e43148cd098f7048c8fa845b105931b626d8c659c1638445b885e906d20fc2254c4d10951302664c84c713d109f60d3827c97cb0d4c61e4bc59b66114c6e44ab78d2e2bea558cce51ae2131c517495192a21a9a515c0dd02c927462688ce8938f0de4541441f86e6107a4aac37b00b61242094c30f0251254617981568e17187c38548b98b1a28aa418c1431c9515f6321883082af055c2be8951117232042d985ff1d0610e431c888d245e391c29887fe92a315f44e8493d81ba000a462c5d304de2ac2011c0330062007c0d6802281d303a44b282989187) (q (ReplayFast.packedGroup 6 0xdc47ab832686e3002c6818e8105ba2014171877b0f8a20741798e77054607a409d41bf837e0e12146c4890d0a159209dc04b255103b620c8a46816314fc2ca406f85ba4804231400b861602c4005850700dd002e00580b1061604ec247858105260a34277848108ee18142d9837f06e22354949807f25ae00dc42880ec8c0b002c247858102760bcc60285e786763b7a2c0c48f0276002c15682e305ba02c418592cf0a0e13bc2428477053a000c1c2827115ea280c0f4870b103a16042d8c34700fe2a5c3d845819cee141c1a98bd90676181402585c1160e2c34587880f162513be00582e3096f0ebc0f9448f80160b8c1d8c1a903e50aa619882a886db0cec30242f180fe00dc6dd92e48553028c53642a384de0c2c118c0a30eb9080e4d787a3168d04ee00582e31211002e18588a7001500b690282c4801700b42e9919d06160a7c058800b0a4223cc11882f1090a1c340da862d04e207a4313863319b209fc101870b06da207409d4231816200b447986331c321374283862d0616174c8ce83b111aa2d6a101c30b0c7a12dc277833c823f16c47cd402d801608c429082a90162141c185811f00be00b4101805f180a25649578580805b121401682990c5a235208fc30b04620aa405885070016047c70c8e0b0c4a18ac33888d5054623140da42a386da3cca08fc2a90616002c0588507091e0a4407f810104621fc42908cd90c7a137423c81a9023e363c49a81b50cee0a8c32f880103f1047e28385b311aa381408f8a81190d08c615480b10a0e002c185800d01fe4abc11884850b0230141b8c8d506e20c5c05e88768b0316d494983e8846302c400680ff04da0aa4283830b0462235479786210482371a118c0b10552002c00692af0e3a03fc12b8d8f126a37e41f883f50352048411842a9801602c41d8805f05521c1c26cc3af185d0aa6283830b090a003414c85210c5a225c1548cd106e216fa1d8c0b107621362290c8a30549136670c86250ce228921d8c0b109ba2892124c5e3035205541248d2323e6477c8338fdf084a0114200870884933f648fe906512a2381c2d14241a53e39c419e42079146204a09dc13b2385080e0cf817d86e20c02016c05f090a2562005c0b1061618f413f802d233a23cc2e9829f0fa633643168271040e07242838a21037207ac389881d036a0db40be8203001612140d4417d82fa04ca103c30b005a0a7c47982710c5a174c8ce81b90b02081c2258214840f18c431386c90b0905f62258241042900b617980b1005a068c185863d04fe1c1c40e8317144206e4103820d02664a7c65a836d02fa002c6948c7a82fb02c41249211024205f21b6cccb1909002e005813b92c604ea0bec707103a12140068e39036a05f44fd83518d363332124c1a91969055626c8154805b02c40168097049209742db81e5203e2444301424983420c2c0cd8097060200c431e834710e2386426e81a317420c5c5108521041a04cc3f8858304920d42180c897076100b61798a490342066c0d180b106160c041b686790b7a04cc016921110e214843f885e70b0609244a98e1a8bcf1214683436d833602c4185863d14420cf431692e9053202445a7836d0e810c060d0819b034602c41858a530d0a16f424780ff06023864626862508b221c492080bb0bce15fa180c30b01621a14247867909ba14bc54583011109123e4a4848e910b03fc23c888516b706a40da48858a4206a44424a539492066c058830b0c7a141c19e89451ba210546df4a49834602c431e825d041a234c5d083171443141c925456d8ada458c09790de8adb04e409690e08ad715ac2b6856f237515ae8ae856b22d124263538a2c8b6345741d691608217242c5ba40b1810a0c2c08587a701621c4c27187a90b620bcc4848f3303e516c60588a21190216c2510c0b102160c2c19d85b10b66359a501c31b23ce16b22d8c10b0e2646742718a20871b16c44ca4023851e0174011838c93ff1af44d745b1961e2c4c52985b116111f4e18d81e5048223ca085c083016227fc3e9923102160b74146833b19020ebc0da8eab08f705ec7a8410b93fe1f4c91880b10616042c2d9885d04de2d6a085ca0313fe1f4c91887a90b8e02c4185863d1d6a181c5e683331dd231c40d3847b058a042c1d78c8713b6055c5244c7190ba2d6e1368a21875e06d23e9c0b10616138c171927f0a62188431387d310b927fe17980b08d27189c42e42a380b648fc31a86930a8206b20f9cb6b0d2e2da209bd12f205607cc8a8410b821604dc89d90f2826f0a9c15190f8821738948b540b1810a04dc0858a2116b61c3455989ff05a2317c0584b5b826e2884085923115663f6c4ff82d105ba0a4c05890d316b6100a4ffd231149227fa559c951176129265018a4792c6470a4ffca4908071a6c523410b89c60b8c08584e305c612d409b830b080649fc31286210c4e34ac42e8299034e33a4861810501ba14c429784f9035234845598d1313fe1e746634403826e346418584e305c6100c93f83d9070e06a2601cc0307191fc63f892a5067904de042813696b7049c6384137826e198427183af1cc52a36018801f020908660c085bb0432492a53ac69b0d2e3052484c26f00061d7402e82aa84333764531413b8432470a09bc30b02760b445ad890911e60a7c31887dd09c61ea4501805d009e) (ReplayFast.packedGroup 6 0xc41a7838280e71ba4375801b1dda0374070800b11e60dc4039922f07a10dc616880ef17a225441b88a851e421a148fd86ad0d2e1a6c5e2437192a20b4400580ef17a20dc454183530e1a19a43f7878908ea2722386c4b511190dc6168870d06e113be5348b9109de2e123bdc597176d1bfe34b895117a21eb433487ef0f1211c466e8d831b1a1bfc64e470d951a03bc5e889510a02123c22686ad8d2e469c3d686ad0cd11bae77686e9020a013c02e83d100151ba60058eed0dcf136c44f83d48dc3084c2d446dd919e23c2364c63d0f851b065348b7501362c5a34fcd5d1b720f6c6ea467194e6237a302c69f0eb916c61378307127649322d4d23f114116063ca8034876309a41d8457d88a21f822bacd8115ce32b46d08eb7147913be47a89ae8603072476e92aa82330464187829703360c02275c4eb1946193465944eb8c9e19446d4437185a20dc2201cbff0136354a1c1cb1717362ec45348b91168e2d5c63a8b7486e30dc434d838286e325442be86690fde1e24289869b06e213ac2018a3507b6284a275c4eb09de207c57983db157d13be6c483db1a950dc61b88a23146a27d48a9898e86e313ac1b88d71103e2b5a1b8c45306e213b40a18a6689d736646bb882315bd071608081c489b3230c65786891165123e3608a9712ca13e2151c393054512062d8921116fd0a46148880888f72fe46a6809b15a1118e2aa8e590a6e37821f9c7c50426152201fc03d007d0d3e0708501069d00b601682fc878b025c20d43bd8c8e0a1a1b8ccdb06e211c21d8c4c708a23ca21c6c43b0a650e166768a3d195a25846d04383956234421b8caa519b603cc4fa434fa4ca2a5c36042e78202068a153c5990b1e290a151c5370aea1c442a8429990660f0c77b8fca85230a446c0835706b63572148c35906b63532124c8c703a2244a11fc58b1499068e4388e4682fb19d46cd41578d32284a011c8711c81002e042802300160c2c46e81570c5a0a5c0d1823f0616008c0ab862d052e0a6402d800b11ba0d3c9578cb10526067c749817d0c4218ac91486e88347068c1798292847f0c2c01181570c5a0a64310862b06e1055e011800b0616055c8ce823f0cba09b40dc81a3049224e449384610dd109265e18d02847f0c2c011823f067a002c0ab865d04da095c006919d0c7a09241658179052236dc29f882f1c810a460ab919d00161974011826d0492480416542498616002c8ce865d04da095c31e892708aa340c49f923f0ab606b211fc00b02ae1974136919d00460ccc124823f1a0606e40d18bc2849319741368257001a4674185863d127239044938029059639c429f883505ce149c457415782ae0a4464082f30616008c31e8157064e0e0c151800b180a340c12442918616055c011800b04ba148444182a30a4e12ac14888d50a6212c2148c2a30493092442e41578046002c46e830b0706055c0dc81a30fe22e8461782a305220e1c2cf9171220646cc7e282a7025a2662148c4cf075d055e011800b06160a8c0ab8299049318cc31386e882af0c2c01185210706002c148805b255e0e1405f819f02ae05f4861854b049105f60be8d02870b237442e84cf09b1092646e82488707008c185829f11e6189c319837180162274374434f861618b414c92af19620ccc185862d052e188467982c71a5e00dc08e81791ce2245479742e784da21720abc63d02ad0a8e44e904d27450a4e5d08316851f348c8ff42459e3e157a011c33b004508ce51d835b14450866318929c8353121486141958a4e220a0a5c6e71761008e171800b00460a4c0ca81a90cee18a496b833f07ee0e541988037063e08640d18d9725a238ec6ff83f302960d9a10cc3170cf2181c5d041a9832a02fc1718219032a008c149800b1d0206e4617823300be06a2119cc030351086676f8194836b173c4d8419580460a4c0058e81066206540da86790c5222f401b41b58046065417184b70a6233442ae83b0832b008c149800b1d020e1c1718a2506620b8c16e82f3035206d423d8ee882af067c29f8f4909d600d209dc8e5120e42d2011c00b061618f4011813b0a1202fc2dc85a90dc2251431586210c5218b43d38565053a0e0c08280db1a4e00dc6e886dc8277008c171800b061618f40ab8e81053a000c17387a70c5a18c410c8e5d03d239dc09d89511459055e01182e305ba002c1858157099e1e9c8618a830ace2a242b185bb0c4614bc44e844b120a178c1a782a303d204ec55982450dce1f5c58b905f128e465a0abc02305c60b74005889d1e3e397426c402385ba002c1858023053a18cc313827327461ba2011c00b032a133c25a82e302ae2e8418b823303720c2c01192af174230bc1c6828f077a0dc41dc914b03ea468a1b8d14f03ea46a2147cf991f5607d47b7423380160654267838702ae0b8c512419585c613640abcedf061608cc3d382ad05c60b740ab84b5032a000c0da8a0303d202b4375881d00960e320cac233070e0c2c3d382e305ba2d6c14782f31ea23aaa0abc30b04660b8c16e863d04fe065414e80030c6618b431381b50c0e16dc62280ad02ad065618582330f4e0b8c16e800b04fe0bcc2258ed5054606d40f48157870e167c1b881571f8a452c8d1819523290dc67e191a1229206548c94157878a055c7af8b1684670b74005830b0c7a20142558d030466))) (q (ReplayFast.packedGroup 6 0x21405f827d0a0e02b403084b50c7216cc54281d909861bac5ee857501360d9c075410d84fa074c2dd8f210219074e03080bf04fa0aa420381d300c202fc13e82a9096a0ba420385070b6615642f485331bca180a174c5071d3620dc4168c0b07d90aa6154806084b716ec12c902080c3126403041e7959212e2030c0610d4d071e13a8305064237e4352802c80c3071c0308339066612da075c32b1cba273c07541d9865e0cd425b41cda23e0b120e3c06104fa18e40e385bb061a09641b5821d10a64a7461086310c460c840be84ee838f01840ec81cd03ce02b40e38a75017e25445648f8683b30cec03041c795061a9c92c81cd02a2018419d8333067229dc0f380bf015a09f415089510c7216cc12d817d010e071c03f86970a2a23542988ddf231a46ac16d813703b244a20e6c06104fa37e447f8a770a86158a0d4c2b71b79018624c827d021a1a9c05f8ac904fa01840e680bf080e16cc2ac8085143e234417486390a0e25144a882db0d2e06a44d842e98ac6165476841a98b6602b474b86390a0e251420381a90c0602e478a8cf105d203c453541cd839a1a9a16dc5870c820b6a261c45519a60e066058380839b16cc05f80610a0e18e42ac8085143e073426145878cd21fbc3948697138a29ec5eb90bf178115662d9901f1d75130e0308337096f16cc46892931bfa00da203ce81150e115426783819c7e040a086c5bb061a043410f436b9bae159a086c36b021a188c94e436b8b76159c0ce836a821b37e40ef85bb05f20c147b1832104ea18e419484ef0dba01642b3406184fa043420380bf020e01842b186230c7219e42dd862f188a16cc05689510b0d018634385bb1ec602b42b180850c46018417c8380880f159c086c10d0b76130a086c661021a138c04384b6821b39dc086925914ee09f44a886390cba101c33c86870ab21e5437f82750c0a18d23cac9d904ea24da203c63924b2043473b8a7704fa254420386ff83d2161e0258a74821b16cc2618e77021a496453b827d0b6618e42c3840703d1161e33084e30dfd043613e86390b66043405f835312a21a5c6ef85870c8619a43f7878918dd161e2c38d870dd231aa37fced3254d043632e817d0a021d0c291830502191bae73f84c909822aba2bace8d0992257a261c30d169e087a25cc6610d36405c8d3822f0dd1101e4a285e51d350dc634c8b3084fb15d413e8407139109f613e84c3096a0dc434b888d191110ee07b86e884fb10ec1b8827d150a254425c835315051ba6305911b0cd112e625c87ef0cd2183432187e7153512e63c4882b14ad10ee1b880bf0d2e309a1b8c371087602fc52a443b817e0dc4323827d12a210ec33487ef0f1212e458f8b1d06ae11d4367c0f3132d12e6541888d06a6135492d8b22887702fc25a84c3111a30da1b8c27d080e0dc44a886470cd21fbc39491ef0f1216cc72e8a830bfe0d4c714841324b61a5c530896715b50dc625a8371111a1a5c4864371897212d4131864723de1c9c34b8a850b6639742ff85350d461144741843b16e244946ce427d880e02fc4a8869b06e232646118a9f01ee323c60486690fde1ca43c4827c86e3101c60680bf0d36319c34d8ab712a21a5c32391ef0e621fe41b88668880f101c1bc84db0b11101e2038575817e22fa203c085080e1a9c05f85b30c72141c33082e5087a1ffa24cca850d4d101e64086a685d32c7457f8b2914aa2c8c58f809b0726411215bc76107e109f675082852232326210cc66110ca33220e9c69b1b9e346c2608a00822f197431a84af056e00da05fc117043202fa08bc0bf022e0c3c14e800b142217d422541178d2e02fc1748499022e02fc1748499030214fc8ce827d061e29c42dd882105a2254431c86690fde1e24203817d03a513be61d8ed885d302fc0058e9905d20df634b811686d72d3c53142e986a602fc421800b06fa0dac17480ef1d9e0b448ce92a114e2254433487ef0f123a6434b847504f9045e08b84c704f90d3e0f081f8817f467405f42a98d2e0a1e7088cf51a2d02fe34b80be84fb1a6c6c840bf850e000c13e8a8d0016174c168867712a229ac5a48b871362191c26386690fde1e2447a881f17262e7405f8bac84fb0a1c2e9800304de148433092cf0202002c467837904fa159434288170cbe354415442878a42198403985f5001509ce261841280e71a5c1c1807304e60d3a013caa3193a27b401384c70c120a1a1cec287170d0e1634d8697234e1e541b8c4c7149d0d3e34b8ba516ee2d2432389b1069e2e1c26386ea869f29ac5bb8b1901362d649678805095605440568b9d157220c45d9427392a21a5c3538b1914d62ddc5ac8fb9013602b47538bb280e701cc13082730dd21bfc1a783710616048c1c282d1053e0e749378ba314d22dd45c28b1704060d7404d900a870b2d5c2ba8385170a13bc6518aa11792324441f89ea89df2e444d784ef10fe25821c2cd81147a3684573838510fe23d22bacc1f0d220c4c2ba8ca31922326c64a844f06ba1b3c29c8cb88f5b140427c47a39a9a026c5fc46ff97721ba61a783710d5a1a5c37f86e88f2b1a6c6c882871ad11bfe3d68bd1170e2ddc375c951050d1ba634b8d83147e368c574844f01e61bfa356c697070726c416b8b4886e301cc005863304e2391a1a7c0730c6209cc138887d001501ce37580731dda) (q (ReplayFast.packedGroup 6 0x784005863d0d2e14240dc82f10d3609ec1b9827284f714e42de863d0a122514185817d04f60bcc67e8d91149e0ec46e442f195ee0bc491142a583c2009c15286a686470dcc7988ec71bda0d349578416854b0c2c005863d0b6a330c19382a50e3a0fa41e58316854b4cdc18b427b993a27b465384c70af9078601381e10a1618ec13d86970cc20a942de830d144225040be832b0646098c3538647109a063431d85bd1442142c29c825d04324e0418d872d0d9a17040e787d506a617c2191c63b0b7a288496b830d02fa142c4a08c8315460c8c653432ba5ae19845498c2d18b60c8e0a182e51d110a961f681e104f61a5c013869b054a1cd465f8c3f18290a961528bcb12d6320a0f0c9c903c209ec34b8a6b0d2e0df41ce41e18d2e314c013869704f63d0c33081e1202e08643fa832b0cd107863309017065616d428483230cd2316c3f781e10b821bc21bec2630c8e14e48f7843b0e5a1c9c38f84690d450a961318bdb163109ee34b80270cc209ec2de82a50a162bdc1be87351ca10df631d8cf905e30c34925817d0ed90a9659586971b1a2bdc07b86e9098e292a13dcc5f05e2009c5958735054a16d4285869704f6057c20d843703de220c3018cbb1822178413181910be6378a13dc4b5099e2f4413d86690fde1bb45eb8c010a2a2712178c2f1093629d4376869b0fde323c1be866889370bc480e439d993a10ec26389ec8647314c33487ef0f120f9c94142f1804e1a5c59592a31976191c75087310ff219a425a84c284f729ec5498aa917a206446c94273861a482c7634219861a16f410ac25d0429078642a85090b6a180c20d83eb1105009e2a5802683a70d6c13940279216254434b838303c2002c03980270a0e136c4aa81d303363b240d141d3804e078434b852100e6141c00584db12aa24d46c7818d1e6207ec1a985570f661c5c0e985b103f32c645ce8bb31d5e2d620e9c1d30a4a07e20fdc4db0f99009e34b80270c8e0e745c384c71361009e92f86ad03c2002c03982f30d2e07ec26d802683f7063465d88df0f7a1c6447d8aa31796026c0fd81cf03a2320c2d88ee916e20c8a0f0c1e100e635a417981aa83c3086403981e10355086634b82190d2e15d4039827b0d4e06ac186825d093616dc468862b05e21e142ee457b8f8a478213dc073031a09ec5c3457580e606ac330856385e6405a2acc44b1e6d13a628884e88a4f0d74239451581e213043228ca489e3407416c925280e701cc031919d15910d4629380c4853f133c2cd407380c60d44039806305a20c34508844b053e22fa039c06305a222fc33085210ba601ca245c48b1816490c24444ef899e1d0a261c855174d12f6281891e886b09b421a44999942002a240c5b30b210fc62498b96877b11642ec43b798fe19b21d3c37f0b390e1621b876886d724ec96a432f846a0e9a17fcd2902490ba628189791be90ade38d874706310a0e34b83e684fb026c0e78f3883b3098c1328b3280c701840ec806303c31a5c0f040638d2e0764031827d16b21a9c535830d0b6e2844468849b02b248cc0a18b9c84fb141c31d87cf0d4d018e174869700c62ddc5358b87176603dc95a857b1c061ef213dc27f06ba155c3de873106d506a622b8c6d056e12040d440638d2e0764030806303c30bcc3bd8ba480c70fb4005869703b20c3433082f304f64b3c26d80630896078463692950d3635a472888611b920edc17383db00660fd4896427b83b20fb413d82f3233a198434d8c8f070909ee34b806104fa0bcc0ec42158b5a170488741e1861a002c26d80630202174c45182e7006609ec0efc1df05fe0cbc10a41d983c246741748697077a141c1f88bf50316126437687ef03b21ef4398937705060a2c30680ef0cd212d424584bd1e6213c474d8aa901e226c225ece81030107660c588df0aae15441a986091a0619a425a87cd03b112de6d984c1149d12665fa818b14f612643de8731051603c44e2449991be30421f8c1e1233a0fb634b8b30877b2cc40c583bd1a9e2b0c21d84c7142d0ef60c58bf506d61cb438f855706ba2e1a1b5c3e705150cae26389d683c325440f042e980c235ba16dcb0f0b2e2c520f0c66105d20c2c005852103c2018434b8b87174a2ddc5a482db13610ba6030866105ca1a5c5d28b3117ea451a16dc4c707790aa626a8e9084e30d742ab41e189b6018c173807304e2174c7558e0f03c2028c5b880c484fb1a6c6ed425b8d3608ba11cc191162107a6280924e82ef04740bb41e784ea1a5417e41d98d2e36bc25e8d3e839b140c0a7891e8303060426084bd1409060645b8a32821b114c89140bf9bf23a6c73d81cc80c30184386806104fa02fc31c81d906f2141c26d881710ea4a647638a890c4a18bc319845b021a040c00e8db706621872086c06103b20de4763862f0302271c13e810d12023a4c06282390676351a086c06103b20de4763862f0aca060422d862509b621d42258e0b151209f405f8951021a04cc1688103003a07a476982da83b3079c19981d903ce09f42d98a851cba3ee431886230e9e0cec16341e79902076605f895103cd043674d82f902a5018608680610b76159c5a7830d0c720aa4510867704b5074e2f48df51c160d1c1f840eb8efa0752030c2a9021a141c03084b504fa02fc0758e9312023c8c199833b058a351c942882c81d7) (ReplayFast.packedGroup 6 0xb440d286a70342033401680eb052a012c16881a58482313c1998c8083431644516419d8726026c82d40eba33a00b2066c02d04da0b4466740bf974a1a5c5d1404b805a0c2c005826d00560b44614804b10ba0bcc39f8ba280971764016c0eb005a30a41798ac9145900b601582d1005a23741dd80eb0b76012c79081a505e6387c0ce830d0c7205f429f80bf0342041c181845f157609540e180cd12a622ea0d0c5bb1e42069474081db0342040a066c10705a2237401583bb0b7618e40668531249503361418394805b00ac1688e170776012c32d80eb0b7614fc2af8a651e4206940168e1f0c72076c3d484e3020e075c2e38803057a03320edc1c30b7614fc2af830d0c7205f4510836f184201fc17f803683af16ec31c850903ae3ea4925404b81d60b441a186390b76076c0ce8e1f05e60aa414c81a102ee00d42af845f068e101c32e828f0096492c15d84b30a5612ba147c30d067a00dc3ff92150a6235220edc0eb068616ec31c82d1033a387c70b82f305320aa41a683670f52138c16281db0652178c14742c5820e387c1688e170f52138c2e38dd319be18e492c855b058a189c3d782bb019b03341d7899c858b0d4c083818d05a2385c3d484e30b8e200c13082c5057603342c342c585be0b121b3ca210652178c010434d85a2385c17985bb0c7214241d3924b0f52138c19485e31ea50d0e0158ef907750cae73d8db705f50ca63eb834d070617246ef4303911e00d449092d7032d05de31c862f0c5215040bb42838506312a17fc30d066636fa154c30d04820ca214cc19d061a16ec0d285670ac20ca402c862306563cda0ebc5bb003a06940528a6282ef197444781770069068e33a85051079068632e857481d72b2407581d703420a62075c0eb0532101c0838ef918962c5c0eb81a3015a0aa20d1c5b30c7214240d189450836358404287c7072a4cd43ff901e85530004534809b16e9065e13c83b081d7075c77c82a9145a041c6258bb9032e320419980eb0a5a14c444687a918f1065e0838c4b032e1ea42718085219a43047bf83ad16d103ae2d986390ffe19d407542a983ae18e477c8507053216cc2408085055202b458b82d1135e2cbc53480f116ea026c1b3800122aa1ffc20c82c51cf64e9427842a986fe1ddc9578d2c85333be4516422f86f23b1a0ebc02b1df22e8a0d9c4cf03ad06b632b8f1283470dd45de85f4832f18e41ba85f50f7218bc3148623032e0f420d0c65b1e5e2a14532805f23b9051e14c8d7e828309d443182fc825b06cc1f2404b820e0e5447483e7045e17140a0402b8606152c096802b0032012c2c8919d12f606b2096c1a3025a0c0c13682d1028e0d0c18787fd0342066c2b982ff05510fa618787fd03420d0c0cd857304da0aa649382a900150bfe18783e8828f068c096830304da152c1688147061621720a3c65b04da3a046f78455150e133c277867d113e1ff46c7814723360b1c9578d44834704b4181826d0b22012c2a582d1233a095c005800d113e0fb40e09201034600b417f8675246629a45cd814316ad0bfe54681b911c20f42011c63d04da18d412b8023001904b618182d1025a0b2e32e826d233a002c185824105960b1c49383250a0e4afc062412d86061764168830304da46741858241001a313c17f889f0b22012c2a5885d05e613d452885e30fae3f7c09691148bb30034373800a8baf136c1ea41c581fe07121f6c65b07d9175617992008b5b1a3c5ef459da4da058a05fc321017e196c3b343038b22012c59783030b22012c16889af05e6071c5d88b57162e074429c819114d203c439b872d01521d347888b0316e90a4e14983cc860716440258bb50b221ad2016c30d04ea0c0c6fc83210cb639ec016459ba5620e522cac699170d164632b8e8e8b0f26844be8e13132d11a64cf835d134110162348994838f101432e81c68afb33fc34c8cfa8aeb09e481d45159d2a0fd2278cf5f025a1752261c4dd25110a8e0c882a2893718bc319861c88772fb4293439d8c9a163c487871111350a8e2c782a284a331cc2c58c6883f3033c2eb82508123061c95c404b873a07e42a58019005606b48ce81f90a960e7400c802b035a02ec0488095031610ec039885504be012a0fcc667073a152c564830b04da0b4442e854b073a2b2424d919d04ae06b40bf89351bf248040c682d126d6002c136818b09b6171c95686251c324a441a985570f661c5c34b81f916ed126e8ce8257035a05fc90082d10616002c006826d0c7a24dc24d84db10b9126e20c8b71058a0c9406244698322265a21dcaff05b226521f6cd7b01b6371a1cecec9073a0c3c16887fd03160fb42de807126d60c5a1f6c3ed073a0c3c16887fd068609b431e818b0a96002c9b58317087619747328c4288770d0c18782f31cd21ff40c680ef0cc235a48d3883b1ca10fb61ce830f05a20fa63fe819b0686016c0d1800a8763118450d439d85e613c21c1c9a905b22ca21bbc0a506ee37a21bec573124622ec3df8e74869b26b416c8b2c86070c84181432b86423c6a178d29119c606da0d9c1b307ed0a96310907484f70b9478642738066467a125c1ab00c5009e34b8383004d07861258ede804f2544013869703c218f4005830b054a16f413986471546191c5e887db193a14244a2817d13da320c12384c70f3909ce01382a50b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x27cc88e815b2746034c018801b005e0ccc8ac81671132454411b86fd0139025604a80a081a308f4a1d40a1a1262374740800d1896062c8b340958026456c02e80391d86459c05e809506920d2c4e69254812b0174199815480970f0c8b34039a2ce004c8ad8e851f36455c815803907862b1c35c8703012a14bc0254095a44a25445b44039873e455c8158f9b00720a6c1ea86b90a5e1c0c025c04b1cad01460658869013d011601c87088027004c021c39f077202147cd4013a05610041a9801300860144199804480a30d847cd840100a207b44a786c50e061e92028c33322b20d847cd80650802032c04487a50f021dfc78e805104be088411b823d0ea6030c8a8916902d6059c8b280d121be44748b6915e80a30ce41b080cb01123b04761888300a245a411a8753018605ac0b3916521be4474292911e80a322a42fe8531027501168ac8093012a025c6f9911d22a2105c17588fc8087004c7cd915720560eec20086bf0f061dcc0508b5303da07c4897916904864542009d02b0802011491780190036014489791670a9a106c8ab80a100861afc0099134883745742008045068237c41b1856b0eaa22a496f916515f2127424983f78242437a1b0c429084e45a4454916483c710041b0409d8112078c8f381ed22d2027411a933a87df14bc8b143e98ba2458a1eec49315f10efe249916e87774d5456343b18bde459a01fcf9b007e44ba09ac13521250ebe1df9166874f240c88e43758046009c39d42f585c60a9493f42cd94ba2c8407889a082ab223c16640218c5225d42dd82f5253a157c1ba80212716335c64083f70a360c5c2fc8b670756111a010d2210cea18a431083171cda4cd4223851b08720eac2ff857f02aa008216ace810da2340a148c2e51d45087627a91c68327003416e8e7b189d04ee446800b00130b5410e819302be14cc00480731b76223404185011c3604ec1d3810705210e9e21c8e2907de3c14139413b8a6614040af813b08722d4209dc00912a2057c70d85330a0222340048073010636ec10e819305aa17ac0838001217a04ec86590cf1f020e9c8628d051a120f74237888085ab08740c9815f0a6600240398dbb111a020c2808e1b0bd6272c67580010522254486290cb219e3e041d3842507fa22042638d008523000486890cd1efe43242168cb707fa1c2210ec88d02be00241d780728327386c446819314fe21b4618419392962ab407889f880130eec004818d111a386c0af81930a960a4410e82d51582353448c8d6485ab087470d815f111a064c2a582910012063462582d50762149c3078dc30aa90ec61d887bd0e620a2c144802304c6326a1d8ce591b150b563c687910e3e1cc4700421d832600240c685330a02386c0af8c591882314410e845108762caa0c9c009111a064c1d78c34843b386c62541939c3600240c6888d0a6614040af81931896386c5c2815f1c3622341d88009031a08746858ab5020e0b54145872f0df2058c04c840111ca429c1988294843b057c70d85330a0222341d883e900120d5c10e87912506131450a43e99af2355c1ab8d248763002444685330a02386c1d88d7915c2349407b821d0f2211d42628a368763386c0048c4b043a1e448128b84875f020c1d7421d831a1cc414582890046098c5a3419385222b9c6dc8d8108a203dc23987910e620a2c144802304c632b2004c88d0a66140434486851c36057c2e083b107760a440048ae71aba318c6dc8d8108a203dc4278473129a02643c68c07043a1d340e7920f1ba900261dd8b2f02be386c44683b107760a441c38e1b0bd6041c6258085211642ec85b90b91ef2064c00443bb8a661a14303833b24490ec629986851bf6057c70d888d0a66140434285c1150615841a980870a6a44941d7868d186a342c55a8d151a4a34f407b8d0f08e50e9e01c80411f010e0e59182d313450df627991c886df0a84089812522110d9e34c89d284a30944631434d803a1fda046c08d0fbd0d0e65e802719550ca626a83d4860706ac6458eb885ff018c0a542d580460b540118c1d190d0bb60058b1d05bf267401182d316690b6672a8b5e859720645af42c586260bb215ec3ad05310aee0c08d03050d0aa62128448853332dc03c42958b6617fc71484391e0a1b0c6408dcb0b6618e428087fe851f002c172425580be0de449a425383221f8a0bbc63902ed06de26d81b6849319643b2424188460fec3d241db874211120ebc6d925be12742188841100d07165198699145d070e34c8b92838334ec569813502563e120d2c62522f10686438848c82ef16e490440eb80ca01ac7d640b18c4a126a025d15d08624592016c50109ed00ae124896c804700ac011802900320b44016800b061648bc49c84db06f20f4a016c0231df221e440882d9115900ae015889500470b44016863d04da008c32e80b101d618ac314867d24c61ff402d804b033e002c33a86f70cc613541be40eb8162008c01682d101d614fc382825281d702c4011865d005a467412b80eb0d92480441240eb805a02c4011826d001a071416883e8819b095c0cf81770e0902c6011802d05a20b2a011c0cd05a200b4136800d07da07048ce936b00160c2c12b865b0c7a03ac95080b10dee23c40118f8f0c562304658807f03a903ae16880cd11a600ac05f40cd819a00b407582950096) (ReplayFast.packedGroup 6 0x56c88e804121be00fc8498013008600c68b284f3120600c491e4043892e10940b681d7013a1e6434b84cc808345b407185e50a6500468b1915f007e424c7cd803b002645841e0842700f2220435792df008601040084043a2be10e409a4041a2c645847cd83c1084e004c01f9093007601e435c870308860fe436184e51f36458c8b083c1007e424c009803b00f21abc91584271102457424a86990a3100468ad8a9d22b9001e8b0807d000e455c8b385f914cd001e028811f00a23e6c008804b00be00fc849804301ae447404980d521be001c06991610196010400980b3159e0fe41fe935522be0d1c452837d02f645948a8842701a20ccc8b4915902de0232025c0111d0a01f40298f9b0026047c3c74043802201f48b0803f21260104009804322c6012c1a383af00a23e6c0598acf0f1e0fe435886d501f6119c029805f07aa0e22029c1ed013201dc50e813680a33a14008404b8086458c0089161007e424c020801322be0ff40258f9b00a600fc849804122c2457c1fe80cb013e1b143818e8a80970f040594043a2c200fc84980410026010c7cd805122be0ff402580b280a3010c7cd801122c2032c01f909300820264009800522ba047c15e80b30d5e0fe436c852f22ca201c86f8121240a039c3d6807e80871744008d16122b6010c8b0915b0f921afc36b9325002600fc8498041002211ac05080f922ba1f2435f8759264a1aec200808900d601441a08af9001e0d8c34e864d031e162c1338e20814300fc84980d501ae437c88e920507ba4572008c7c90d7e1b5c065804103c6004407d407da2c2032c01f90930082004c03e91630142456c1da846d0f92078c35f80110299028603e803f212601048b0915d084a458c2f5801311023a147cd4051884a014203ed15d0bd6458401f90930082109403e915b00a310041d0805080fb17442f591610196004c7cd811f159e1ae438182a922b901de7cd912f002601dc8ab4005868e124c04b8013011202841cf83cb22ba3e6c075916122ce033c567842500fa1abc3c192df072e0e6c008856b000a10e486f84a722ca02bca1c40a1a2c204ac249834722ba02840658013007e424c02080790d721c0c21286af25be0e5c008800521be129c8b2806b0112025c0518439018a02be488822101864562051d15d084a124c009803f2126010406580790d5e4b7c1cd856b22cd00160098005248a109404b803f212603649598807223a45648b281ef06fa1f4411d83f922d214748ab40a1a2ba0ea41f4811e813b035424e851f100d02562979164810343f49f88240807f457401f915b018e458c00983a30102119c283848901c2025486f8497245a1e6496f86d903ae45bc06c9165074e457a04ac0810a0e00fc063848901c2340c09040819d860254040902b255e027486f80db03722eea04ec0c722c600fc8ad83a3092e02741e78b5e813b031c8b18497021e00fc8ad80130962148c051911d0142458204ac44b205602068b080c722c600fc8ad83a3084a027406580b708863e6c3c1876b264a45d486f403fa2c24574063916300260ea401f878326aa02548af80af20562b3c04040af8816112a01fd15d007e2a3406391630752109444f8f9b019e110c1fc83d5211d0256063916307524c94057916e807f457406391630752109404a8347077a457c5a7902b01960ff42218783007e4c941df4095827e00fe233915d018e458c1d48425002602545af84cb0ce60de43cc916725be00fc1cd413f88fe119c8ae80c722c60ea421280130926132c3cc875b25be1e0c8b7915f15e2148c21b91c90dde0fe481580cb088504d61d891688257021c7cd40c7913e3e6c8ae80c722c2047c21280cf016e456c242812b07f2110c03e8782825702dc8ad80cf00262d3c847902b068e2b3c8af86b907fa3912063d15d22c2136c0838a8d073e227c7cd8425019e02dc8ad805d22ce01f43c184430892395c1fc85eb0bde455c1c79169047a3b3c12f40b78026027487e93f10f4902ce56780c70fd502be249809480fb3e6c009935500f902863f28af8813b0fe4200844b2055025624b841921bd020644f8f9a80cf019c95d8a3c80cf163411f403f917228c201cc00b18f9004e8b0801300724bd47cd40398072004c298850922c6112c09a4039a2ba10940098ec11d86011401c8f9b023e02bc0338039015e02cc7618ec1002601148ae81ed2496084410791570d6e00fa01cd15d084a004c7608ec3008a3e6c08f80cf0072019e95780ad0502424c1fc801b00b2049c221915b21be1e0c1a0808080733b0c7608013008a3e6c067915d084a01ac108924b225e08241078038808b056478c93368073455c90691508027011486f80392056004c8b1856d02563e6c849931322ce0e7c033833322b1019e8ae8497017a0d8403380cb011205ac04a9165115245a42b58e9f264a10ca04ad15d0196022404a80b722be0ff49624095a2d215ac2f7832e80273b04009915b0072011486f85d11f36049c849848500ba3b0c19c85310ffe04143ee855d041a0e62022c039012a04fc7cd809d023e40ac090802906c204948b3818b008a457c068856b0b06385c69b409d873e02548158039024200a41b0812522ce062c022915f01a215ac2c18673175501161fe8044812b40ac04a8039274600a41b080cb22ba01ac44e90930082)) (q (ReplayFast.packedGroup 6 0xb4493f86230c42489425a87071caa005c029801b04c6019400f89c1144628bc30a818d032227c451d4065807e014c00b801b05a21c1c083927f0ca619cc72a8aed00ca1a645224065944e0bb41c9859301ee431200dc01713ae006c1b34053807e0b44028c673001500fe0238043002e0b4450a85090076002c1858499007e0144191885d0c5a1a640368bb480a30bcc90c4047808e0144021801705e6293434c803e80a3011c1798047009e0b4493f86530e0e19cc72a801707f20bb40e2838700a2290c51d823307260a9c8ea405187f210fc5d78e4b054e476a027c2d124fe188c31092250ce6395400b8129253a16ec01f808307061d5c280852b05da051c28889a4808f0fe4021801705a2011c4e18e550ce64894383927f0ca627144db89b3096a26d431286230c7e26f454a839306ae1e3493b86990e3e143428889c119ce26e44dd804d8a0216cc45e84f6808f026c1fc8043002e0b4401f8699008e26bc72a8673244a1c1c4d1800b096a26841608996808f010c00b82d1031a26bc4d6870724fe02b43898623132e041c2028e5d12d2000201fc017136100c66258600802f005c72a80310077008c45f8b2f0a8e2d1a018c017001600c49b583288063002c26a82d1086a23ca00bc047006200fc02180170076008c1688b4717222ee45c28eb70a1a14445cd85010e16333c4799265125d011e018803f05a2008c66c800b0616010c26d8041113e013407680bd00964abc19182030d82011a026c2d10616002c0988139008222b402592af1eba0c8c360404b89b63b2c08082e70066066c737403f808600c401f82d3165d011e63d9010807f010c018803e808b008c5a3804380461ab200bc0230d5a00c400b803f80462d1a00bc03100460b4416982d7175613ac5978203115a0c2c0058cd90602197c01f8017008325240d8401789b60404173889f00660f7c1e98e6f02fe005a01fc03105ae0b4c5978bb905a2008c66c800b06162e44101803b170a113c07988f509763adc3c3850d0a221e4c5cd84a30a0200fc9328105191a013c1e8403fa0f615bc835403b80760b5c534403b8046295a018c0230062295c01182d10e0e19cc005803111a600fc93f8625244a12d458d802316762d0459c8b4911ea1e1c3c887930df63c0424f850d00762cf201fc023166900c6168867300160b4c58e82d10e0e19cc005927f0c7e489425a88d305a62954594838300622c8201dc50109f204f43f44031889e23d408983931239007e76f86370a1216d43ff401b8046006c45f89d48037142416885b50c6e49fc76f86210ffd004e62e8250802314f42e781d104d20b12007d1811891001e18681ea800b4584003915d000a457c7608ec3001e004481580cb07fa4b1c1d591668023056402284110629003e8b0800522be45742158f9b023e004a003c00f0926001c7608ec3024a02c40084013800a457c01f9093002600ec067808100f2456c35c870308860fe41fe804a802300fc4169163000a424c0098125240a3a6c944800d223a245c6258e9d1452050c4f7400f8926001c002915f007e424c0098121240a006c07380e50a5e4474667916509fe48bc273811f13fa261c26d822a800f457486f8011001e001c86f800522be4574018916f003e1b6c78e83e109ca01048b284e7223a0e7c0cc815280834574002915f21be001c018916f0a5e45841d49162803f00148af915d21be001c018916f073e0d14215800f007e424c06a806b011e004c562880701b24acc1509165223a4564041912f008e007c1f18771002a05d45ca9150803f024c3e88005003d00c601f909301aa00148af83450856004c3af87631e3a49141f18ac5100e036495982a122ca44748ac80930fa2007e5ca8866801f437c8ae800522be00fc84980131f3600ec00f811f001e45ba00fd0df22ba004624e9165092e0fba003c00722c1003e3b193bb248a1ae471b8df6800f0fe4002915f07fa0fec8158b4f22b500168b0915d002600148ad801f1f3643f435c87030d5e4b7c9aa80cf00ca00c4003902b0022003c02090df0242481400d911d0116010c0b4809480871094002915b012e4cb411080c5087245a404685cb045245440ed915707f20802020c01100620104009800522b6007c7cd90fd0d5e1b644038094808300fc84980d301aa0fda018c00522b6004c01886af21fa007c7cd4031892600148ad92df15f2457200fc00725ea40aa003c00522b6001c249915d22c2032c2008af9084a0e8490e4007807e424c0218011240a437c2979165007e424c06a800522b6004c8b0915d07421094403849d0dc64eec3ec4005802200fc8498013003e40ac002915d22c2001c065815b223a17447cd811f05321abc90290df03ae025200fc05908160452008c04120560044026801f22ca458c01f909322ba125408a83f9081645848ad8af9259244fa008c01f22ca0f5c0089160803f007c020902b0062103c2068ec11d86492a018c03f21260104815801f0816456c8b091e507f200c488e80d7050200fc849916308da01241da8013009a015c7cd912f21fa1ac436f86d506ca03f40c88b08803f014400f8a9680a3010408a902a80972d3c81540318062010481583d722c200442868159081a14ca008cf9b019e0042021d11d02b6001a020d16322ba45841d4915d22c600fc8499161000e) (q (ReplayFast.packedGroup 6 0x19c5218a390b2e2eaa064d2f51d0a489a063c4550ec9030e2d985b706d502f602f87c281772cac4a888de816f141c68f8d0c81670b3407980f514a902565a48b37167a2d046548b430b9e13a2046c00b09ba141c0468009034a122a046c09f0d3229aa023c9ff008e268405b84b5012a267c0598997011a269c3cb863f0ca6195432b89a91346266429b826317d625f205bc9ff016e03bc0598e67116902de4ff801b012a02344d3804708d2268423a87910e6202cc4cb8ea10175011e0238e6713fd011e35e89af012a267c059810709ba2bac059808d134e011c2ed89a8812b26c435e89af0d32027c05b8095132902ee77c8998816f18dc2da8509128a266c4be81a307b224b44d28bd325ae050c042833e812b1af44d786370d32027c2da8509128a266c0598997011a269c00d8095135502ce4ff8aeb0166023418582e324fe0bcc34940b3801602cc35e82e3135d02ce4ff84db244902364d8806580121a6404f4047808e20644d140479356023429b83f9016626c44cb897d0a9618dc2e780650a0205f4182924b0352011c3ba89a0811b0fe44d8899712fa193429b854b0b6e26ac4ca80470b9e1dd415180651342027404084e1011a382a059c675135606d403240b1964e2ca4170858f07260dbc58d40af819a14fc38240a189b60282035c0e500d5028e05d834e81430c3c765409f935a1b2c05186cb014209fc08384c3168a098c04f8b8f0ca203bc1698ea10e4e02bc5cc84530d461ccc08982af1d8a1e4c8bc8653176e2ea43488571094902be36580a101de09fc08384c3168a0b4c75087270e66098c04f8b8f1d8a0c4426e87611c1602045db805d06261bf45aa40a181423be45a240a194ce395405080a380a22cb2050cb8f02260a8416982631c9203c4393872f0e661be43a88ec511ea0c445c184dd12b6382463d8633173241bc0ae8337027a050c17e8b54813f3954365405185c60142047c26d058e0b240bc808f11d502760f9800b163a027404f8b5d09ae2d7c4ce8bef1df22cd204fc0a3013b2dac04e81f325122cd40058b1d14b62674724872726a21cb438f80090bb62d8c5b285370e2a113404f8b0512ba094c2a8835317c638642cf409f83e62dac04f8637061a16dc18d817d039e2d8493c845116962d742838944813f027c0f980a105c22cd2050c70f16ce00240f980a116ba0b2c0058b1d01421c3c5b380b116ca063404f82d1224e1c9c5b185370e2a11341398b5d08a602bc0598b611c322f8c448838a816307cc05785da8143002c58e809f01422cd40f9899d17de0b62050c2e103e5027e65a80b10142027a058c1f316ba06b40f98b5d0d662d7c005800914b62c7459a80b1133902ce29b872d0e4e1c7c38a855308a60d4c7058b6081633b8c16980f102261e14091906e815f2d74051c4dd03e5028670b81f2813f296c0058b1d01ee119c0f985eb031a198459a826305121cbc37c809f062207940d5879b0a960bb404190ad02c6168c7ba409f80162c7452d80f7031a098c14487270e6607cc16f899d1d8a23745af409d8d322d9a04bc32103ca071a024c1910a7209940e89377203612843968727009202a43a693511e7207dc2d585af0f9603240ad83ff046a10bc0b3933c812b09940c893770e5a1c9c3a6935105de1a3c754408f84de0c1c33b863d06560afc1618bf70281023622b850309fa102425e40819c121374515407d88062b6203ccc4b004e205203bc5d7113e399a036c509128101ae159812280cb26c44cf89a509d226aa02bcebd1de20d5c5af4009801216cc03286070a6218e419987ff052a00da004c5b300ca17fc3038531001218e43ff938b00ae2fea032c5b30c720194296887b0c0e025c0ea87fe80cb16cc09d85fe80af0ccc01b84391b95014e2a085648013320419d8c810b660ce46b385ff1bba14c429680088007015402b8002809f18e43bc400f801e001201fcb1b1602064459f402d9ae62e9200fc5050b6a00b433a803f004a007c43d85b50a0a0f12026cc8b1d45011e20289a68087322c8a3403f8c7a2112016c5050cd6007e2da8309003e0974016821705ee180a016c02d0b6a141418486750d1623540de801f007e0814369403f84ba187c18488890b6a16943e88602805b007c18485b50a0a19d427983eb0d160c2430f8ed9110e493200fc01f0a0a19d418485b50d5213da00fc1bd0049006e01182d1002e010c00d89eb1caa19cc912870724fe194c4f689e113b612d44ef86250c4618fc4f38393089e007c93b925d0d32143428885170f1a1e1c4f489e30e461ce43c984a3005a27942c7853710ae0f1c1e481f90af100b628084f70b6622f45728e82803f0d4c1ad835713ca4b444ee401b8086005c168801b13223954339870724fe194c4c9898512fe260c4c5801f13120e744c6401f802e010c00d899105a249fc00f804f0ca6264c34c8189131d007e00b801b05a2010c4c8867312fe49fc329898b1caa26141c9863f0c4618943838983244a12d44c98981152a0d5c3c6869924ee1c7c4c7850d0a22339c4c3804d1311006e00b82d1008e00fc72a8673244a1c1c93f8653096a1894311863f003627dc5078a171412281c00f802d06a63c140ab402d802e27dc1c98a070d3249dc509850d0a2216cc50588bd0059007e506858f0211006e01f82d124fe1884284883d007e) (ReplayFast.packedGroup 6 0x8640e8083062d0076283801d0c76197400c8455247e001c424800b035d007600c84551a0619d4314865d0046020c21e8585056a0ae46ac4019806e1f6c00380b10cba0c3422a863b0032007449f802117fa025434280908043007400c8007016224fc8ce86a0803b467401b84d10162197422a86290cf60e046af4019806e13443ed80b10cba008c22a8e910952047400c86290cea357c55c876b0041006601b84d108aa3a4408e919d0fb602c432e830d0c7638f413b80a70032239c0b2911f18163a6c342801c803300dc26884551d2204748ce80190205029e1868bfd13a21a141bd8be1006900de01b8e8080c7197431d83f3127d00de00380b10cba115431d80370cf224fc0318185014e15241098d0280c7018c053c0370b7a001c22a80b10cf218ec71e8a7c80c702c401b86790cba03042de85b700461e7c31d851500c6178c5d582ff22e500de01b8d030cba115424284ae806f0c345f080b10cba008c22a863b023a340c242805d244200dc1098035030e029c27d40378cea00841a3919a803b00742ac4021887a4af401b40078a0e001c267867b102e18a44b880210cea02c401184550c76122403f8117244210f2040c081020502462a485a9003b007404840c189a619743cb40b1950e09e413681031d0102561b489d0811b135404081970cba118408e8e9105f212b496a4081823a19748d684d5023a19740058db1235901de9b5843c80eb3934727868a80d705240e44065983e0fc46da405980d601940238059097e02740fd8e8507a901660359225008e019424982e32512020402c830d00ea47d43b08077011a0254315847d01a2027c1fa80b101fa044c21040b19636033c4994095a44a01d403580b1076e495c3638059061a01dc046806509264a248fa80ef008e112c508809f012a178c08991130bda03b2058d22500ea4c4c2e3806b00b20c3403b82e30a0e001c2454077879a18ac2e38925262501d6073806b00b20c34040804700ca01d408990791cf20f3403b815b20222d3c6f540778226435441b895a80eb02040359225008e01941719289163603c483c811100ea1b1c912928916820194035804701020b8c58d80f101822cfc6fa8b3d00b207b416883310676412c857909d1666089c0728319212a1d2c9e2935b0e4205cc392824e80eb4a24912806500d6011c04082e3163603c40608b3f00b20c3472d83cd166e41e40888df5167a07b4168809d06b242e40438f7f06620cec03a904b0382427411382b704990166040806b244a011c032849305c64a24058812500b22c6c07880770183176c1db8b411cc2027202cd289244a0194249806b010202c4092804705c6044c060907901e20cec19b90e901a64044056828100b24792069ce79013607d458f90dd0b8606aa060c0470226124c57f80f101f102c6040806b244a011c032849305c64a2407791f5069a1dbc06080d302264374075809d0bb602c2075c34d0ede124c8fa80470226437406086c701f603ac59440fb892647d40238113069a1b1c0e490e101de03b42b7910681a74a249128065008e01ac040849323ea0b8c1a6876f018203bc1688b1b16022cfc01f828b0e5a1c7c06986c71682094c1a983ce81a748941719289163603bc1688065008e01ac040849323ea0d343b780c1007e0a2c396871f167e02745e385db1681030607785db076e330404e926f01822cdc580819d16810306249811301a62dcc808408da44a0b8c3b0806b0a06059422b8e0b039a123a040c065244a011c9448a570226124c07d91f51cf201ac171850701822984174808108ae382c48b808d24ae4374380883d070902361db837f0119030607d80ef244a0b8c52a928914ae011c03284530182144453540fb9cce01aa07ccc7b20f101ae91282e3008e02cc083806509264a2407c806b1636044c092907880d74a2491282e300ca124c07c80fb020e011c0598e5b05a201ac284883d0212295c47a8ee70f222ccc3988305051605dc01f410997de011a035d289244a0b8c032849301f203ec02380b3020e0b4478b8ee70f0e1ccc0848a5714b2044c1318ec5060a41e4188806a82130194944922505c6124c07c80fb008e3c5c3c887310df602cc08382d11d420a2c59b818d2166000404d8b011422027c07ec6991691039e032849301cd03ee0238a5d14822ce42108b2081f3489417180470166019416892890c6e12ec52e8b3916423a84131872d0e4e02a43998ec506222e1c34c8313013e2d3400487970cee0c145be862705e60c9c17d8b0904fa2db2035ce3500d60bf2076d11123ea434a058c49301a602c4075c239173d01de0d59079211a044c01f406580ca4894466833b17261a6476f8b8e80cb233403b8b8900ca2e4a03bc8cd244a2dbc03b8b7906ba0b8c591804701ea4a2459d82d101d62e3c2ed8b8b1d421cb438f825305e62c2a03bc8cd01da01dc5af40eda44a23340768b8925122cec2ed8b8b0c9e0b4402382e31646297c0788ea10e5a1c7c39382630b1e339c5b7850b0a9e2e32076c009013e03ae46681c281cf4a2409240e58b9a060c0e58d7481c30cdc90a40d9818e041a06bc0872626124206ad2f526d6087a069c113072612fc88391f52181034618687c0819f3e4459540cd8d2e1c340c0402f805e037c11840cb8a0e3a0479881b109b60e3422b852880cf)))) (q (q (ReplayFast.packedGroup 6 0x27c02580750bee3bd203ac56900ea027c2fc8f2d076602741e8807900bf017c471407980962bbc31c86830c6e19fc31e8ead007a29bc79d88d91c66087c0fa82db191501d670685f9013d018610d81aa809b3ae4017807880970cec02586370c7a00ec786818b00c1012e31b86390c7a0134645825d0c6e011c31e803b00961a0431c861b0c2e187c34186190c7619fc19d83331e1a13d47138b8501ea161403a820b08320b2403d404d8c6e011c31e803b0d0218e4341863b0cfe013412e833b1e1a3a8c7138b851dc6025a026c6370c7a00ec19d804c807f3a8401f406b8c6e18f401d8eb91d46062c172404b80d60cec02586810c721a0c31b863b0cfe18f4786818b009a09747138b85008e03d40838074809b18e431b863d03560132025c095009609640dd88f880c31a0431c86830c6e18ec33f863d020e0182025c04b0c7218dc31e8ba104f5025e72980f500e9025602586390c6e18f40d5809519160a4204ac639014d012e31b863d05ca18e431e825d035618dc02540798c7218dc31e830280d718dc31e803a80c7322c721406180f201d2025cea3009300bc64540438a1223ba01cc1ab008500d62a18f70805f1a5c016401f9556079a00cc02f0d36062c01186970096007c017869b00461a5c32e8861149e012400c830b233a095c136936b087a02bc364845510b9006634b869b005e293c00c84c700690066017869b203a062c0118697149e007c53a86690032018c39f8d9103663a940308e810aee00e2024c02f003e29d434d818b00461a5c16e901d009219a400c80630e7e36440d980611d0215dc91d40498d36198426384c91b2230bc75287db049500d62038d90803f00bc34d869712ee007c017869b0316008c34b80350092012e64b84b70cd1012634d818b0cc2008c0038a4f234e131c25c4035861a062c0118697001609b416e804b124e293c67980491b65007e186802f003e031c34d818b00461a5c330833115f6293c0248db3000e469c263879d0cd212e412380e91f1900be1798009005e062c34b8035099e1354005802d0356041c1f39090806b008c34b801f018e00bc04b80090cba0324784809500e600d412b806b08aa1b22064c00900460b74125802d03563acc7588337064d025e0048493004612d404b82dd049600b40d585b502be032419b83e501c21edc4458dc0812f12d404a8743173a025c439896f1196206c4954097896a02540048073012e033c3038685026614cc1928350819f01cc0048023032a3cc4035824a812f002c2bd82ba812b311c41c40358046092a017c0cd0046062c34b86690c8a2e4a00cc1910031007e13a869b0316008c34b866106420c147a2801f006a19a43218c971bce293c01791a700c6407416e809480c703d4305402f84ea19dc31d84551d022a1c00384ef005e246a01ac2751e8a37e41828677019a197452784c71b2218ec22a8e81150e340c00384ef0426061c0178034803f09d47a28e9b1bf20c8433b8697003e033432e8009019e034416782bb050e038c31d8455150e1cd448d8062803f062c01186690c7e09d474d8df90642033c1679205012e0b7400482751e8a3a6c6fc802301a6092c00f911e81a716dc12e81dd223e031480f896681a307a488f82cf019f0bcc35240c78d2e2d62024c645098219a2014c029009100560148014816335945f881d119a902067408a87010102ae8da829c812b0c2c04a833c814f009c39f40958ba607fc77440918d322e72045c4c5159902261318c1a8107138402c407f89ba016200ec375168d004e009850d1e61004e0a1801d061e22b4050889f01de0cfc60c801319ed00ae74c807f10b6228c20e88c710de255c494802b101901fe1bc807f01fe08bc22c847910ee162203fc37900fe067c0d384db034101fe76881be80d70c2c13682dd0cba17543254003800602aa033cc411522026c5df403785622aaa014c0290d2e22c2014c8ab00b2138400584dd0116022401488d7104e216477c8f3d11d900a602c84e10016135c25a8029108e016425a84d709c2002c014880b00b212d426b84e1001600a401b87910e622f9c77c884a806f016407a84d71d7a217a014c0290dea1cac3c5803701ee11c4309801b050900de4cb88f511b500a6045808917d21b3c0b04021860e467412b82dd1bf20c840c9865d011d00660c580230cd239cc3048ebe802705743799268801f001c677850717fa0074681837b0206037406f80070042003c013837906a600643ed830d0c761a8425e8d3100523b343e781cf0fae004c38b8bdf1ca1004e0138bab0f661c9c7818ae300ce004c50c8e49068500a61a680ef006e06342ac85b7005100de23187bd0e620a942db857d0e6e405a014c7d70bc60b9401d821c801f0bcc3ed8d0306f2008400e836909a2001c7408bad001e1cfc5d5400f869a01fc2f1801b07aa01ac007917315ba01cc34f402189a2016200ec007003a00a44518caf1025007600e819b08aa391a00ecd0306f60da4003830d09b2081c449800709b2081c68183690e821f6c225830d003a001c26c8d0306f60da41bc84d10fb600840ef8c64804301cc03f88cd142213d42f187d7029647da00ec4d1086a0a5a00cc4d1000e188422a862d0c52031c6af40078032001c268936b07a9001e31d84550cba02c40038019003a030401086e11a05) (q (ReplayFast.packedGroup 6 0xccc1988e2b01da40da0a8c047002e4104716833b066e40e4076c0c90bf63f3a012cc3300ce06042838f311c36011c26780ad002e04cc0c1806b1f9e002408280bf00da06141989053209e1444908847701ce054401280ec830b005c821857b0092408a0c1d051066241220c0c0670061010e02180be806302b4018417f873e110204ec3ad013905f61d9809c82f70e9404e4179897e02720bac393013905ce2cc809c82df13941fa404d89f201320b6c4fd009905ae291804c829f053c02641698a0601320b3c5010099059622e804c82bb19d402640eb81d6002a04bc26d012d0076011801c816f136c05b415b86160bd2010c305004100ae1db802a82b306348ce804882af0d6404e40a9832226fc05e83530e5a1c74054809903c207f2071cdc3204a15543c88611205d012e1fc83d707b6013446480e280330064025407b803201ea01cc019007102c600c80b080cf006403340138032004a015c0190055055600c847a80cb0064032407d803201f2018c0190061054e00c8baa829b00643d1414b80321b020a4c0191855051e00c8fa4828b0064112414380321f5a0a0c01911ed04fe00c886a827700644374139803225ca09bc019194504d600c8ce08267006462a413180323532095c019192104a600c8d5282470064534411f80322b0208dc01914f1046600c8c24822f006464d411580322ee2088c0191ad5043e00c8cd4821b00645ea41098032244a082c01918ed03f600c8bc881f7006455340f980322d5a07bc01915f9039600c8bfe81ab00645c840cd80322efa063c019165d030e00c8b468177006455040a580322e12051c01915a1023e00583050cee028c46881fb0b62030c12a8e0f0ba5023600c8bb080f300646098c0f0b8a305a039c01918ee01e47e7406388ae0132021c009202d00be8ce800d2402313a013c5090129006600c8d6f00121a9a00cc0190046009a00cc027031600643f787b5008601cc0c688df011a018c22c8633005e023c414809785ba0462047c027031600643f787b5008601cc0c6808e80c7009c021807300321fbc3da818b00c606342ab8353011a0d64763809c80e309b416e865b00ee01c2047c72901750236013808d00321fbc3da818b0086018c138818d00e5018e03180431ad10236606806385e600ba021c08d0086141401785bd0cea025a021c043004e00643f785130e7a1fb415083f9009a031c03180e508a614e429d869715ee050c9348bcf270e13b4287816f045a0c741f18f1d0e91018e01380c7005e018c0038a5f0d2e010c01380190fde1ca49c480f1005e001c5194063804e00643f7878900c6027402681d31391018e021802700321fbc394802f011e02949c4869b0d2e018c67e40a580aa023c021827f04b5023e021827f004e00643fa818b005e0ddc02a810701ba0864917859a8087009c047800b00aa010c546800c8087023c013818b00321fbc3da804311be06348ce408d80c600ba021c043011e009c017830f0043467412b802080871984017808f008638747284043811e002c284802f00aa1984013804301aa02942de808d082a4cd421c919d2716180c728408d809a002c00c87ef0f1200bc1a9808d019a104c62b40d5811e00bc0058055004e035418785bd1e6e489c0c680190fde1ed40c58d7c808700bc2de8042811b02340828580811f009c00c87f5031600bc2de8b2b011e085480e408f861a00be34b802f182200bc01380190fde1ed40c5854b01ee002c8ce800d031a4804711855706a6378c61e808e81ef009c017818b004600643f786ed165500be01380190fde1ed40c5854b11be06348ce802e81db13dc02640eb85ba0c2c798893881cf24c402640e58c8a043205dc6e50175038e25e8dbc8147115c0058e470236136c0198b7101460312070c0f311ea12ec89540dd8b7a142404b40d5861e066c3d3408b89c2027426b808b06ae355450b8bef1df2324a045c0470116098c77c8b488117022c26e8b868117006c270809d01162cc205ec191051502ce05988b4807b00f405e40d3807a24b2068c03d0ffd033e01e87c2819300f419340af807a4552053c03d0fe5025e01e924a812b00f44a24091807a1a2a038c03d0c69015602a85bd064501560db850b083e01541b98ec70c56136c03882f0811f09b416e83ec80f731540788ad880f3171459540758b260272036c35306b207ec04e402185ba0084190865b011d01ae21f809c80bf0d6c04e404d809a017a031c03d00d9013677c804c80c30d743328526809b01345cd8061164a024402c84d709ba020c04e84b500c6327c56a8d6d1b32098c00d80090fce0d6c6ca4063808e018c5f78b3c80c7016426e8b7a80c3014402fcb9b009b1a5c5ce404b8056002a01ec03d26d6012c02f86370c7618f4625404b807a227c33f804b0d06013410f805f0c7218dc31e806280bf00f49b58697007a012c31c86830cfe18f406a802d00d5013697a803d807a012c232403d809a00f430d86170b09013602586390c6e13d477e8f4b0bf6027a01ec04b0c721a0c31b867f0c7a00f427a8e7b009a3ae410b86a71915013602586390d0619fc31e817900c100f603a803d0c7218f40d5804c807b01d470a80751e6a01e403a856900961a0c33f8f4b18c202741e8805f043e3ae446c803d22723d043d5814480f301d40258efc80eb) (ReplayFast.packedGroup 6 0x9c00480bf06160bcc0528005008e217431682610192042c1ae808d0542019429c80d509762af2002c0450186000c1858909233a001403b80c8800b24241798009233a363c12b8935001a49f40468003240200140348171073203ac017831102b2029405f838f002a039409a812903a20d748c34015811a242400480bf003e113c21d844f1212002405f808d0a72002c00182f3071e2a5c0888bf30162043c8c391890c92462c1af8355084605fc3c1801504d61d12013c00906160bcc137885c80070294013804705a2007c01a80d50226000a01ac2dd0185009e68e800a804b01bc8ce40238976011a007c965001d00461798908801f05b454b804c8003242400085b5004d00064848011001e000408580092552007c05f80070322008c131811706ba038a011c0bf0322007c00380190512028c0a6859c80330d741448dc30e5e1d44030401184ea197474d8df906421a941678001023a4922007c909018e0024000830704de001c42e8e0f24920e6449e4007801e206400880bf000e4aa4061808d0046031c13182d4801f2064008800f00320bcc5d04019804600d4008800f103200941868e810032227c1494025804620640088007004900d640c800f000e0a3c40c80230076004440c82f30071008e007800a80330044007829e80233a040048047001e002c0088819000e115400b8a87099e040c06b828f01be10f4027815300ea0262008c00708aa1a1424384830022006414680530c46150c3fd874101b1006600880db090e1a14003805b0abe1fec46740118906121c3428244801f003c011801100562a3c8998035138d00467408019001e206400380c3006e04540a980230a42023c04692a9002203e201bc8190076206400780bf0092031c40c8d03003e0d4c4df808c806301b408540239032242200cc4d1000e115412440078182001c68180190101001e32e800708aa101c018810101fe467401180cf247601da018c65d000e1154136800b17fa13444e8867b007a02aa012c01b05ca00e2000c0010245000e75e84bb21f500060468305008e005c00f80010042071c74d8037027a000c018802500122422012c0bf02b2009472c8157021500c66fc81cf1d3604f40108321008e005c00f8909001202fc0ac81ab004a39641a9806b03f60a2c08381150e5a42243a685ac804b1eec3de86f90e6205841458066800737e40e78e9b029e0c140ae801f019205dc05f815900062e8427a8e270cb626fc5f287a0800714e43388079016601ca000c001060a057406489088003059c04a8047002e02d400080670136002c29080bd02aa000c070807c8007059c0b5816509aa33940264001816a059c04a8305008e007c01281190282002c1378003017a000408b85a70eba04f40b086f50f163af409b816b1c5d009605a8047002e007c02e80bb05ca041401889f3004a12ac05c4025808e005c08380250d2242aa05dc01f0016000c000889d0176135425840bb82ce025429080bd008e005c06a80e1014901760b38095060a011c00f850d02d6049405d852104de000c00080bd151a169c54b875d0556017406a8eb70226168409840bd801600ac04785be8177011c00b82e5017304cc08980ad201102d60238017003e030c750872f0df2052c0b14087a51e021c0b1403181ce00c204dc0fd013604aa059c1911d7e02f2043c0870219029e34c8138810f026c0874043a15a010c85090a302fa021c7ba404382f6428a00fc0430106007c05280430106011c079812280f70cd476f4043803e010600580b2803f03bc7408047003e01046f684db0362116c0908e850445010603f80470082007c00b82f3014e02b4004800b009206ac0a59022803f010407780b900fe011c02082f3001203bc740800b00f601240d5801f103a054c0ba914c803f010405d807f01de3a04023800b00f605e400f80f10085029e03f80410012015405a8055001601042da807f05e600242838085009206ac1f280c9014e47e205ac00b00760bcc0428049035645047cb809d2285010605a80ef00160c2c020850701de02d400582ad00aa21d40d880a10c5616fc66840b580fe051405a8046817701fc2f085df12860312021c02900fe0234179850706762b2c6198067015a010c2978385105a41741ed80628173032c1b6401f81de00a403f801f072100a6005830b01960db4020401f80fe0bcc08d813f001202fc0468047002e03bc7408191005203ec1828735023e01b4250826104c602ec32d81c70642007a05ac699020a03c407b40af85e613d203ac075013d026600d91c1010a3ed404e91b8812346fc7d7812f083243ba035cc33001202fc0368146808702440828563186602640568f3100d6055c021406b9e62386c023856300ce00943488c3320c2415c0358db10ba23f3c0008f6d0012049c9088121202502662b181808123158c0488067202e002404c8f310061026614f8030812304140128509008e005c29984cf0506041c80b86910b6a397c8558337012100962b18025008e005c06680b50132405c28485330b6a2fec2e880b9066619bc05740b98a1214cc5fd85d10b6a002418f80c901a20cdc0d58e6a816b158c0128509008e005c07680b5266e04b418f90170b6a032404a80d10c060cdc05c8149230904b61968333025a032480b40ed808e005c0c18151065a))) (q (ReplayFast.packedGroup 4 0x41c00d801f010a002c064807b001e429a009c0830001004604f800506e1003e7ba809d21450036000805909c2000433d867902b60214005c007020e001c0208394800f01fc000400580a20002001ce550003007c00180110d6a027c046801b0012012406392a9001202fc00080a9006226fa001c001000e002c185804700aa00ac05f8003233a003416e8021031a003c0128d8f02a614dc484802f26d603a4002816f09be023407780170002015400385510f76136c37c8091010e012c08f400f85e6000c16e8001008e005c005802b001e116400980af0bc6050c8e34013a33a1514038400f80060004010800d0016015404b800501260424009813a800b05a4031800e800700040058003022a0bcc05380a1113e00042eb800a8007002c283802b00aa148405680b70066000c66885bf005207ec44f8e868007136c02a862b02ba20b40b7889f1cd9000635a89090032002448482f30006012405f8005000203e405280c7003e048c61c801509aa017a00cc005014a000c48482f3096a002400f8123002b031c00080f904ca02fc02480190512042c397815f0df24a3c0b540058006242417980a501aa002400f80490046113c063812308e218543c882630e620074145400380062424179800500161354004830b086a2172002c9090006) (q (ReplayFast.packedGroup 3 0x2e0400080070016003c04f800916fa2e1c1708b3907f2011c02c800d000612d472a801f01062de42cf86ab0112059c0698b08801f003c0038594801f000402c800d0006001434c801f0106022c06e8011005a06ac00781731749004600080590016003400286990006022c0238e5505c20b440bb830503b22a645c9400f800a001c0839090801700040418005000e007c00d81070085000e0008083000e002c001838700120042001c001001e0b840028007020e000c00f89971646004c58d8113024a41ca009c00b000a001c7ac400f8002001400381070006007c00d88d316522c8c0ba90a28017004c0088005000e) (ReplayFast.packedGroup 2 0x80050016003c04f804705c2000c0038e5500122db459b8bef16dd00262f3800a800b00040018047001a03d41fc800f013e002402c84b5000e395404183870b3e015c3c8873105e600040058005000e041c007809f00120b841688003035600fc845400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37894 : (runProg 6 (evenMask 217) (s37894,get4 s37894 0) p37894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h104 h112 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s37894 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z6901,(R u1 Z5 1)⟩,⟨Z1105,(R Z4846 u76 76),Z1105,Z1105⟩,⟨Z1937,(R Z5284 u127 127),Z1937,Z1937⟩,⟨(R (R Z2926 u116 116) u128 128),Z5988,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4136 u20 20) u84 84),Z7062,(R (R Z189 u72 72) u76 76)⟩,⟨Z1302,(R Z4941 u78 78),Z1302,Z1302⟩,⟨Z2173,(R Z5427 u117 117),Z2173,Z2173⟩,⟨(R u126 Z3205 126),Z6240,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z486,Z4384,(R Z7267 u104 104),Z486⟩,⟨Z1498,(R (R Z5058 u20 20) u84 84),Z1498,Z1498⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5653,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3491,Z6536,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4740 u76 76) u78 78),Z7639,(R u65 Z849 65)⟩,⟨Z1756,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z5777,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3690,(R Z6746 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4006 u76 76),Z6926,(R u65 Z24 65)⟩,⟨Z1129,(R (R Z4864 u76 76) u117 117),Z1129,Z1129⟩,⟨Z1977,(R Z5323 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6040,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z270,(R (R (R Z4175 u20 20) u84 84) u117 117),Z7129,Z270⟩,⟨Z1341,(R Z4964 u78 78),Z1341,Z1341⟩,⟨Z2212,Z5476,Z2212,Z2212⟩,⟨Z3319,Z6360,Z3319,Z3319⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4510 u127 127),(R Z7330 u116 116),(R (R Z541 u76 76) u79 79)⟩,⟨(R u96 Z1580 96),(R (R Z5078 u20 20) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2427,(R Z5683 u117 117),Z2427,Z2427⟩,⟨Z3548,(R Z6604 u99 99),Z3548,Z3548⟩⟩,⟨⟨Z907,(R (R (R Z4758 u20 20) u76 76) u84 84),Z7708,Z907⟩,⟨Z1819,(R (R Z5180 u20 20) u84 84),Z1819,Z1819⟩,⟨(R Z2690 u20 20),Z5805,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3737,(R Z6816 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4052 u20 20) u78 78) u84 84),Z6992,(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R (R Z4894 u76 76) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2051 u48 48),Z5371,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z3019 57),Z6108,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4236,(R Z7154 u99 99),(R u71 Z329 71)⟩,⟨Z1386,(R Z5010 u78 78),Z1386,Z1386⟩,⟨Z2252,(R Z5508 u127 127),Z2252,Z2252⟩,⟨Z3376,Z6410,Z3376,Z3376⟩⟩,⟨⟨Z606,Z4590,(R Z7524 u99 99),Z606⟩,⟨(R u1 Z1663 1),(R (R Z5097 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5705,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R Z6666 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z958,(R Z4781 u76 76),(R (R Z7761 u104 104) u116 116),Z958⟩,⟨Z1836,(R Z5207 u127 127),Z1836,Z1836⟩,⟨Z2825,(R Z5831 u127 127),Z2825,Z2825⟩,⟨Z3786,(R Z6858 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z87,(R Z4088 u78 78),(R Z7028 u104 104),Z87⟩,⟨Z1235,(R (R (R Z4913 u20 20) u78 78) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5405,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z6166,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z4292,Z7223,(R u65 Z422 65)⟩,⟨(R u96 Z1427 96),(R Z5034 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 Z2285 112),Z5557,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3428,Z6472,Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4700,(R Z7592 u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨Z1734,(R (R Z5130 u20 20) u84 84),Z1734,Z1734⟩,⟨(R Z2608 u116 116),Z5745,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3645,Z6719,Z3645,Z3645⟩⟩,⟨⟨Z1060,(R Z4804 u76 76),(R (R Z7818 u99 99) u104 104),Z1060⟩,⟨Z1893,(R Z5254 u117 117),Z1893,Z1893⟩,⟨Z2858,(R Z5864 u117 117),Z2858,Z2858⟩,⟨Z3835,Z6884,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3974 u76 76) u78 78),Z6907,(R u1 Z12 1)⟩,⟨Z1112,(R Z4850 u76 76),Z1112,Z1112⟩,⟨Z1956,(R Z5302 u127 127),Z1956,Z1956⟩,⟨(R u57 Z2939 57),(R Z6004 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4148 u20 20) u84 84),Z7086,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4946 u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2183,(R Z5453 u127 127),Z2183,Z2183⟩,⟨(R u126 Z3209 126),Z6256,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4402,(R (R Z7276 u99 99) u116 116),(R Z490 u76 76)⟩,⟨(R u126 Z1535 126),(R (R Z5063 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z5659 u117 117),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3503,Z6556,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4745 u76 76) u78 78),Z7646,(R u65 Z856 65)⟩,⟨Z1760,(R (R Z5159 u20 20) u84 84),Z1760,Z1760⟩,⟨(R Z2665 u99 99),(R Z5783 u117 117),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3708,(R Z6757 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4012 u76 76),(R Z6957 u116 116),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z4868 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z5337,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6060,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4182 u20 20) u84 84),Z7133,(R (R Z295 u72 72) u78 78)⟩,⟨Z1358,(R (R Z4978 u78 78) u127 127),Z1358,Z1358⟩,⟨(R Z2236 u99 99),(R Z5495 u117 117),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3328,(R Z6376 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z549,Z4548,Z7358,Z549⟩,⟨(R u96 Z1633 96),(R (R Z5083 u20 20) u84 84),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5693,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3564,Z6628,Z3564,Z3564⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R Z7725 u104 104) u116 116),(R Z911 u84 84)⟩,⟨Z1823,(R (R Z5184 u20 20) u84 84),Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),Z5809,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3752,(R Z6832 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u78 78),(R Z6996 u104 104),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R (R Z4899 u76 76) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u48 48),Z5376,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3030 57),Z6124,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4250 u127 127),Z7159,(R u7 Z337 7)⟩,⟨Z1390,(R Z5015 u78 78),Z1390,Z1390⟩,⟨Z2262,Z5529,Z2262,Z2262⟩,⟨Z3384,(R Z6424 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z618,Z4614,Z7542,Z618⟩,⟨(R u65 Z1694 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R Z5713 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3608,(R Z6680 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R Z967 u84 84),(R Z4790 u76 76),Z7773,(R Z967 u84 84)⟩,⟨Z1842,Z5220,Z1842,Z1842⟩,⟨Z2830,(R Z5836 u127 127),Z2830,Z2830⟩,⟨Z3800,(R Z6865 u99 99),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4112 u78 78),Z7037,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z5410,Z2138,Z2138⟩,⟨(R Z3095 u58 58),Z6184,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z4316,Z7244,(R u65 Z430 65)⟩,⟨Z1458,(R (R Z5046 u78 78) u127 127),Z1458,Z1458⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5565 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,(R Z6488 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4712 u117 117),Z7596,(R u7 Z720 7)⟩,⟨Z1740,(R (R Z5136 u20 20) u84 84),Z1740,Z1740⟩,⟨Z2613,(R Z5751 u127 127),Z2613,Z2613⟩,⟨Z3653,Z6725,Z3653,Z3653⟩⟩,⟨⟨(R Z1074 u117 117),(R Z4810 u76 76),(R (R Z7823 u99 99) u104 104),(R Z1074 u117 117)⟩,⟨Z1898,Z5260,Z1898,Z1898⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5868 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3841,Z6889,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3980 u20 20) u76 76) u84 84),Z6913,(R u1 Z16 1)⟩,⟨Z1119,(R (R Z4855 u76 76) u117 117),Z1119,Z1119⟩,⟨Z1968,(R (R Z5309 u117 117) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6016,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4160 u20 20) u84 84),(R Z7093 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1322,(R Z4950 u78 78),Z1322,Z1322⟩,⟨Z2188,Z5462,Z2188,Z2188⟩,⟨(R u64 Z3221 64),Z6272,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z500,Z4414,(R Z7288 u116 116),Z500⟩,⟨Z1553,(R (R Z5068 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2413,Z5666,Z2413,Z2413⟩,⟨Z3522,Z6572,Z3522,Z3522⟩⟩,⟨⟨Z882,(R (R Z4749 u76 76) u78 78),Z7659,Z882⟩,⟨Z1764,(R (R Z5163 u20 20) u84 84),Z1764,Z1764⟩,⟨Z2671,(R Z5787 u127 127),Z2671,Z2671⟩,⟨Z3715,(R Z6772 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),Z6976,(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z4874 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5353,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6080,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7142,(R u7 Z311 7)⟩,⟨Z1369,(R Z4996 u78 78),Z1369,Z1369⟩,⟨(R Z2240 u99 99),(R Z5499 u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3352,Z6386,Z3352,Z3352⟩⟩,⟨⟨Z556,Z4558,Z7502,Z556⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z5697 u127 127),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3570,(R Z6640 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z915,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R Z7743 u104 104),Z915⟩,⟨Z1827,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1827,Z1827⟩,⟨(R Z2745 u61 61),Z5814,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3763,(R Z6843 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4074 u78 78),(R Z7004 u104 104),(R u65 Z64 65)⟩,⟨(R Z1205 u20 20),(R (R Z4903 u76 76) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2089 57),Z5380,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z6134,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4268,Z7167,(R u7 Z344 7)⟩,⟨Z1394,(R Z5019 u78 78),Z1394,Z1394⟩,⟨Z2270,Z5537,Z2270,Z2270⟩,⟨Z3390,Z6440,Z3390,Z3390⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4636 u117 117),Z7568,(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1706 u99 99),(R (R Z5110 u20 20) u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5719,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,Z6692,Z3613,Z3613⟩⟩,⟨⟨Z1032,(R (R Z4795 u76 76) u117 117),(R Z7799 u99 99),Z1032⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5231 u117 117),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2837,Z5855,Z2837,Z2837⟩,⟨Z3806,(R Z6872 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4118 u78 78) u127 127),Z7044,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1270 121),(R Z4927 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5414 u117 117) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6200,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z452,Z4336,(R Z7252 u104 104),Z452⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5050 u78 78) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,(R Z5577 u117 117),Z2334,Z2334⟩,⟨Z3449,(R Z6508 u99 99),Z3449,Z3449⟩⟩,⟨⟨Z811,Z4722,(R Z7610 u116 116),Z811⟩,⟨Z1746,(R (R Z5142 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2629,Z5758,Z2629,Z2629⟩,⟨Z3665,Z6731,Z3665,Z3665⟩⟩,⟨⟨Z1079,(R Z4817 u76 76),(R (R Z7830 u99 99) u116 116),Z1079⟩,⟨(R Z1920 u117 117),Z5266,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u64 Z2886 64),(R Z5872 u127 127),(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨Z3860,Z6893,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3992 u76 76),Z6920,(R u65 Z20 65)⟩,⟨Z1125,(R Z4859 u76 76),Z1125,Z1125⟩,⟨(R Z1973 u104 104),Z5313,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2950 121),Z6028,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,(R (R Z4171 u20 20) u84 84),Z7108,Z247⟩,⟨Z1337,(R Z4960 u78 78),Z1337,Z1337⟩,⟨Z2200,Z5470,Z2200,Z2200⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6288 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z517,Z4474,Z7309,Z517⟩,⟨(R Z1574 u32 32),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2422 u48 48),(R Z5676 u117 117),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3534,Z6588,Z3534,Z3534⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z7683 u116 116),(R Z888 u20 20)⟩,⟨Z1788,(R (R Z5169 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2678,Z5793,Z2678,Z2678⟩,⟨Z3725,(R Z6804 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u76 76),Z6983,(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),(R Z4889 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5363,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6090,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4214,Z7148,(R u7 Z317 7)⟩,⟨Z1375,(R Z5002 u78 78),Z1375,Z1375⟩,⟨Z2245,(R Z5504 u117 117),Z2245,Z2245⟩,⟨Z3359,(R Z6394 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z566,Z4580,Z7516,Z566⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z5092 u20 20) u84 84),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u57 Z2512 57),(R Z5701 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3585,(R Z6652 u99 99),Z3585,Z3585⟩⟩,⟨⟨(R Z940 u20 20),(R Z4776 u76 76),(R (R Z7752 u99 99) u116 116),(R Z940 u20 20)⟩,⟨Z1831,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z5826,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,(R Z6849 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4083 u78 78),(R Z7014 u116 116),(R u65 Z68 65)⟩,⟨(R u96 Z1210 96),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2117 121),Z5395,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z6152 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4276,Z7203,(R u1 Z398 1)⟩,⟨Z1410,(R Z5027 u78 78),Z1410,Z1410⟩,⟨Z2276,Z5542,Z2276,Z2276⟩,⟨Z3422,Z6456,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u79 79),(R Z4646 u127 127),Z7588,(R Z651 u79 79)⟩,⟨Z1724,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1724,Z1724⟩,⟨Z2592,Z5738,Z2592,Z2592⟩,⟨Z3635,(R Z6712 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z1047,(R Z4799 u76 76),(R Z7809 u104 104),Z1047⟩,⟨Z1876,Z5247,Z1876,Z1876⟩,⟨Z2848,Z5860,Z2848,Z2848⟩,⟨Z3824,(R Z6877 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4128 u20 20) u84 84),Z7049,Z163⟩,⟨(R u121 Z1277 121),(R Z4935 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5420,Z2166,Z2166⟩,⟨(R u126 Z3197 126),Z6220,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z461,(R Z4366 u127 127),Z7261,Z461⟩,⟨Z1487,(R Z5054 u78 78),Z1487,Z1487⟩,⟨Z2344,(R (R Z5583 u117 117) u127 127),Z2344,Z2344⟩,⟨Z3456,Z6520,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R Z4730 u127 127),(R Z7621 u116 116),(R u65 Z840 65)⟩,⟨Z1752,(R (R Z5148 u20 20) u84 84),Z1752,Z1752⟩,⟨Z2637,Z5766,Z2637,Z2637⟩,⟨Z3675,Z6740,Z3675,Z3675⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z4839 u76 76),(R (R Z7844 u104 104) u116 116),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1924,Z5275,Z1924,Z1924⟩,⟨Z2897,Z5968,Z2897,Z2897⟩,⟨Z3864,Z6897,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z6903,(R u1 Z6 1)⟩,⟨Z1106,(R Z4847 u76 76),Z1106,Z1106⟩,⟨(R (R Z1948 u46 46) u54 54),Z5298,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),Z5992,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4142 u20 20) u84 84),Z7083,(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4942 u78 78),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2175,(R Z5430 u127 127),Z2175,Z2175⟩,⟨(R u126 Z3206 126),Z6244,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4386,(R Z7270 u116 116),(R (R Z487 u76 76) u78 78)⟩,⟨Z1499,(R (R Z5059 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u126 Z2380 126),Z5654,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z6544 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4741 u76 76) u78 78),(R Z7641 u116 116),(R u65 Z851 65)⟩,⟨Z1757,(R (R Z5154 u20 20) u84 84),Z1757,Z1757⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5778 u127 127),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3691,Z6754,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4008 u76 76),Z6949,(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R Z4865 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5324,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6048,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z271,(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7130 u99 99),Z271⟩,⟨Z1346,(R (R Z4965 u78 78) u127 127),Z1346,Z1346⟩,⟨Z2213,Z5479,Z2213,Z2213⟩,⟨Z3321,Z6362,Z3321,Z3321⟩⟩,⟨⟨(R Z543 u76 76),Z4518,Z7333,(R Z543 u76 76)⟩,⟨(R u96 Z1581 96),(R (R Z5079 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u112 Z2428 112),Z5684,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3550,(R Z6612 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z908,(R (R (R Z4759 u20 20) u76 76) u84 84),(R Z7710 u116 116),Z908⟩,⟨Z1820,(R (R Z5181 u20 20) u84 84),Z1820,Z1820⟩,⟨(R Z2692 u20 20),(R Z5806 u127 127),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3738,Z6818,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4056 u78 78),Z6993,(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z4895 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u48 48),(R Z5372 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3020 57),Z6114,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4240 u117 117),(R Z7155 u99 99),(R u71 Z332 71)⟩,⟨Z1387,(R (R Z5011 u78 78) u127 127),Z1387,Z1387⟩,⟨Z2256,Z5524,Z2256,Z2256⟩,⟨Z3378,Z6412,Z3378,Z3378⟩⟩,⟨⟨Z609,Z4592,(R Z7526 u104 104),Z609⟩,⟨(R u1 Z1666 1),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z5706 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z6668 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z961,(R Z4782 u76 76),(R Z7764 u116 116),Z961⟩,⟨Z1837,Z5212,Z1837,Z1837⟩,⟨Z2826,(R Z5832 u117 117),Z2826,Z2826⟩,⟨Z3787,Z6859,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,(R Z4098 u78 78),(R (R Z7029 u104 104) u116 116),Z88⟩,⟨(R u57 Z1239 57),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5406,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3088 64),Z6168,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,Z7226,(R u65 Z424 65)⟩,⟨(R u96 Z1433 96),(R (R Z5043 u78 78) u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2292 u76 76),Z5561,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3430,(R Z6476 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4702,Z7593,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1735,(R (R Z5132 u20 20) u84 84),Z1735,Z1735⟩,⟨(R Z2610 u116 116),(R Z5746 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3647,Z6720,Z3647,Z3647⟩⟩,⟨⟨Z1070,(R Z4805 u76 76),(R Z7820 u99 99),Z1070⟩,⟨Z1894,Z5256,Z1894,Z1894⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5865 u117 117) u127 127),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3837,Z6885,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3975 u76 76) u78 78),Z6909,(R u1 Z13 1)⟩,⟨Z1114,(R Z4851 u76 76),Z1114,Z1114⟩,⟨Z1957,Z5305,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6008,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4150 u20 20) u84 84),Z7087,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4947 u78 78),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2185,Z5454,Z2185,Z2185⟩,⟨(R (R u126 Z3210 126) u128 128),Z6260,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z491 u78 78),Z4404,(R Z7278 u104 104),(R Z491 u78 78)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5064 u20 20) u84 84),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2391 126),Z5661,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6560,Z3505,Z3505⟩⟩,⟨⟨Z859,(R (R Z4746 u76 76) u78 78),(R Z7647 u104 104),Z859⟩,⟨Z1761,(R (R Z5160 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2667,(R Z5784 u117 117),Z2667,Z2667⟩,⟨Z3710,(R Z6759 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u76 76),Z6961,(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z4870 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z5338,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6064,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4183 u20 20) u84 84),Z7134,(R Z296 u72 72)⟩,⟨Z1363,(R Z4991 u78 78),Z1363,Z1363⟩,⟨(R Z2237 u99 99),Z5496,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3333,Z6380,Z3333,Z3333⟩⟩,⟨⟨Z550,(R Z4552 u127 127),Z7359,Z550⟩,⟨(R u96 Z1634 96),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u112 Z2481 112),(R Z5694 u117 117),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3566,(R Z6632 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R Z912 u84 84),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z7737,(R Z912 u84 84)⟩,⟨Z1824,(R (R Z5185 u20 20) u84 84),Z1824,Z1824⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5810 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3754,(R Z6837 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u78 78),Z6997,(R u1 Z45 1)⟩,⟨Z1182,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1182,Z1182⟩,⟨(R Z2056 u48 48),Z5377,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3031 57),Z6128,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4252 u127 127),(R Z7161 u116 116),(R u7 Z338 7)⟩,⟨Z1391,(R Z5016 u78 78),Z1391,Z1391⟩,⟨(R Z2264 u48 48),Z5530,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3385,Z6428,Z3385,Z3385⟩⟩,⟨⟨Z620,(R Z4618 u127 127),(R Z7544 u116 116),Z620⟩,⟨(R u65 Z1695 65),(R (R Z5103 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z5714,Z2560,Z2560⟩,⟨Z3609,(R (R Z6682 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z968 u84 84),(R Z4791 u76 76),(R (R Z7777 u99 99) u104 104),(R Z968 u84 84)⟩,⟨Z1859,(R Z5221 u127 127),Z1859,Z1859⟩,⟨Z2832,(R Z5837 u127 127),Z2832,Z2832⟩,⟨Z3801,(R Z6866 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4113 u78 78),Z7040,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1254 57),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2145,(R Z5411 u127 127),Z2145,Z2145⟩,⟨Z3107,Z6188,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z431 65),Z4322,Z7249,(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5047 u78 78) u117 117),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z5574,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z6492,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4714 u117 117),Z7601,(R u7 Z722 7)⟩,⟨Z1741,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1741,Z1741⟩,⟨Z2619,(R Z5752 u127 127),Z2619,Z2619⟩,⟨Z3656,(R Z6726 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R Z1075 u117 117),(R Z4811 u76 76),(R (R Z7824 u99 99) u104 104),(R Z1075 u117 117)⟩,⟨Z1899,Z5262,Z1899,Z1899⟩,⟨Z2878,(R Z5869 u117 117),Z2878,Z2878⟩,⟨Z3854,Z6890,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3984 u76 76),Z6914,(R u1 Z17 1)⟩,⟨Z1121,(R Z4856 u76 76),Z1121,Z1121⟩,⟨Z1969,Z5310,Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6020,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4166 u20 20) u84 84),Z7097,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1328,(R (R Z4951 u78 78) u127 127),Z1328,Z1328⟩,⟨Z2189,(R Z5463 u127 127),Z2189,Z2189⟩,⟨Z3231,(R Z6276 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z503,Z4416,Z7289,Z503⟩,⟨Z1566,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1566,Z1566⟩,⟨Z2415,(R Z5668 u117 117),Z2415,Z2415⟩,⟨Z3524,(R Z6576 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z884,(R (R (R Z4750 u76 76) u78 78) u127 127),Z7663,Z884⟩,⟨Z1773,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1773,Z1773⟩,⟨Z2672,(R Z5788 u127 127),Z2672,Z2672⟩,⟨Z3716,Z6794,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4036 u76 76) u117 117),Z6978,(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R (R Z4875 u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5357,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z6082 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7145 u99 99),(R u7 Z314 7)⟩,⟨Z1370,(R (R Z4998 u78 78) u117 117),Z1370,Z1370⟩,⟨(R Z2241 u99 99),Z5501,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3353,Z6388,Z3353,Z3353⟩⟩,⟨⟨Z560,Z4566,Z7506,Z560⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5088 u20 20) u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z5698 u117 117),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3572,(R Z6644 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R Z916 u84 84),(R Z4772 u76 76),(R Z7746 u116 116),(R Z916 u84 84)⟩,⟨Z1828,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1828,Z1828⟩,⟨(R u126 Z2809 126),(R Z5815 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3775,Z6844,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4076 u78 78),Z7006,(R u65 Z65 65)⟩,⟨(R Z1206 u32 32),(R (R (R Z4904 u20 20) u78 78) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2095 57),(R Z5381 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6136,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4272,(R Z7168 u116 116),Z387⟩,⟨Z1397,(R (R Z5020 u78 78) u127 127),Z1397,Z1397⟩,⟨Z2271,(R Z5538 u117 117),Z2271,Z2271⟩,⟨Z3412,(R Z6444 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4640,Z7569,(R (R Z647 u78 78) u79 79)⟩,⟨Z1712,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1712,Z1712⟩,⟨(R Z2584 u58 58),Z5723,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3620,Z6700,Z3620,Z3620⟩⟩,⟨⟨Z1038,(R Z4796 u76 76),(R Z7800 u99 99),Z1038⟩,⟨(R (R Z1868 u99 99) u116 116),Z5232,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2839,(R Z5856 u127 127),Z2839,Z2839⟩,⟨Z3808,(R Z6874 u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4120 u78 78) u127 127),Z7045,Z141⟩,⟨(R u121 Z1271 121),(R Z4931 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5415,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6208 u99 99),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z453,Z4340,Z7253,Z453⟩,⟨Z1475,(R (R Z5051 u78 78) u117 117),Z1475,Z1475⟩,⟨Z2336,Z5578,Z2336,Z2336⟩,⟨Z3451,Z6512,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),Z4724,(R Z7612 u99 99),(R u1 Z814 1)⟩,⟨Z1749,(R (R Z5143 u20 20) u84 84),Z1749,Z1749⟩,⟨Z2632,Z5759,Z2632,Z2632⟩,⟨Z3670,Z6736,Z3670,Z3670⟩⟩,⟨⟨Z1082,(R Z4818 u76 76),(R (R Z7832 u99 99) u116 116),Z1082⟩,⟨(R Z1921 u117 117),(R Z5267 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u64 Z2887 64),Z5956,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z3861,(R Z6894 u99 99),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u76 76),Z6921,(R u65 Z21 65)⟩,⟨Z1126,(R Z4860 u76 76),Z1126,Z1126⟩,⟨(R Z1974 u104 104),Z5316,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2951 121),Z6030,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z267,(R (R Z4172 u20 20) u84 84),Z7114,Z267⟩,⟨Z1338,(R Z4961 u78 78),Z1338,Z1338⟩,⟨Z2206,Z5471,Z2206,Z2206⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6292,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z519,Z4478,Z7320,Z519⟩,⟨(R Z1577 u32 32),(R (R Z5073 u20 20) u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2423 u48 48),Z5677,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3545,Z6592,Z3545,Z3545⟩⟩,⟨⟨Z895,(R (R (R Z4754 u20 20) u76 76) u84 84),Z7688,Z895⟩,⟨Z1790,(R (R Z5170 u20 20) u84 84),Z1790,Z1790⟩,⟨Z2680,Z5794,Z2680,Z2680⟩,⟨Z3727,Z6808,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4044 u76 76),Z6988,(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),(R Z4891 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z5367,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6092,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4216,Z7149,(R u71 Z325 71)⟩,⟨Z1379,(R Z5003 u78 78),Z1379,Z1379⟩,⟨Z2246,(R (R Z5505 u117 117) u127 127),Z2246,Z2246⟩,⟨Z3372,Z6400,Z3372,Z3372⟩⟩,⟨⟨(R Z569 u16 16),Z4582,Z7518,(R Z569 u16 16)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z5093 u20 20) u84 84),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u57 Z2515 57),(R Z5702 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z6654 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z941 u20 20),(R Z4778 u76 76),(R Z7753 u99 99),(R Z941 u20 20)⟩,⟨Z1833,Z5198,Z1833,Z1833⟩,⟨(R u126 Z2816 126),(R Z5827 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,Z6852,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4084 u78 78),(R Z7018 u99 99),(R u65 Z69 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z4909 u20 20) u78 78) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2119 121),(R Z5396 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6156,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4279,Z7204,(R u65 Z415 65)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5028 u78 78) u127 127),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u112 Z2279 112),Z5548,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,Z6460,Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4648 u127 127),Z7589,Z657⟩,⟨Z1726,(R (R Z5127 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2596,(R Z5739 u117 117),Z2596,Z2596⟩,⟨Z3641,Z6713,Z3641,Z3641⟩⟩,⟨⟨Z1049,(R Z4801 u76 76),(R (R Z7810 u104 104) u116 116),Z1049⟩,⟨Z1879,Z5248,Z1879,Z1879⟩,⟨Z2849,(R Z5861 u127 127),Z2849,Z2849⟩,⟨Z3825,(R Z6879 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4130 u20 20) u84 84),(R Z7051 u116 116),(R Z164 u20 20)⟩,⟨(R u121 Z1279 121),(R (R Z4936 u78 78) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2167,Z5422,Z2167,Z2167⟩,⟨(R u126 Z3198 126),Z6224,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z462,(R Z4368 u127 127),Z7264,Z462⟩,⟨Z1495,(R (R Z5055 u78 78) u127 127),Z1495,Z1495⟩,⟨Z2345,Z5584,Z2345,Z2345⟩,⟨Z3458,Z6524,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R Z4732 u127 127),Z7622,(R u65 Z843 65)⟩,⟨Z1753,(R (R Z5149 u20 20) u84 84),Z1753,Z1753⟩,⟨Z2652,(R Z5767 u127 127),Z2652,Z2652⟩,⟨Z3677,(R Z6741 u99 99),Z3677,Z3677⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z4840 u76 76),(R (R Z7846 u104 104) u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1925,(R Z5276 u127 127),Z1925,Z1925⟩,⟨(R u64 Z2898 64),Z5976,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨Z3866,Z6898,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,Z6905,(R u1 Z7 1)⟩,⟨Z1108,(R (R Z4848 u76 76) u127 127),Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5299 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z5996,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4144 u20 20) u84 84),Z7084,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4943 u78 78),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2177,Z5443,Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z6248,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4388,(R (R Z7273 u99 99) u104 104),(R (R Z488 u76 76) u78 78)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5061 u20 20) u84 84),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2382 126),Z5655,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z6548,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4742 u76 76) u78 78),Z7643,(R u65 Z853 65)⟩,⟨Z1758,(R (R Z5155 u20 20) u84 84),Z1758,Z1758⟩,⟨(R (R Z2663 u99 99) u116 116),Z5780,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3696,Z6755,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4010 u76 76),Z6953,(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),(R Z4866 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5325,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6052,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,(R (R Z4178 u20 20) u84 84),Z7131,Z292⟩,⟨Z1347,(R Z4976 u78 78),Z1347,Z1347⟩,⟨Z2215,(R Z5480 u127 127),Z2215,Z2215⟩,⟨Z3322,Z6364,Z3322,Z3322⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4524,Z7334,(R (R Z544 u76 76) u79 79)⟩,⟨(R u96 Z1584 96),(R (R Z5080 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u112 Z2429 112),Z5685,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3551,Z6616,Z3551,Z3551⟩⟩,⟨⟨Z909,(R (R (R Z4760 u20 20) u76 76) u84 84),(R (R Z7713 u99 99) u104 104),Z909⟩,⟨Z1821,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1821,Z1821⟩,⟨Z2735,(R Z5807 u117 117),Z2735,Z2735⟩,⟨Z3739,(R Z6822 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u78 78),(R Z6994 u99 99),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R (R Z4897 u76 76) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,Z5373,Z2053,Z2053⟩,⟨(R u57 Z3021 57),Z6116,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4246,(R (R Z7156 u99 99) u116 116),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1388,(R Z5012 u78 78),Z1388,Z1388⟩,⟨Z2257,Z5527,Z2257,Z2257⟩,⟨Z3380,Z6416,Z3380,Z3380⟩⟩,⟨⟨Z612,(R Z4608 u117 117),Z7527,Z612⟩,⟨(R u1 Z1672 1),(R (R Z5099 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z5707 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6672,Z3596,Z3596⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4783 u76 76) u127 127),Z7765,(R Z964 u84 84)⟩,⟨Z1838,Z5216,Z1838,Z1838⟩,⟨Z2827,(R (R Z5834 u117 117) u127 127),Z2827,Z2827⟩,⟨Z3789,(R Z6861 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4102 u78 78),(R Z7030 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4917 u20 20) u78 78) u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5407 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3089 64),Z6172,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4304,Z7227,(R u65 Z427 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5044 u78 78),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2295,(R Z5562 u117 117),Z2295,Z2295⟩,⟨Z3433,Z6480,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z716 7),(R Z4706 u127 127),Z7594,(R u7 Z716 7)⟩,⟨Z1738,(R (R Z5133 u20 20) u84 84),Z1738,Z1738⟩,⟨Z2611,(R Z5748 u117 117),Z2611,Z2611⟩,⟨Z3649,Z6723,Z3649,Z3649⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4807 u76 76),(R (R Z7821 u99 99) u116 116),(R Z1072 u117 117)⟩,⟨Z1895,(R Z5257 u127 127),Z1895,Z1895⟩,⟨(R (R Z2873 u117 117) u127 127),Z5866,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3839,Z6887,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3976 u76 76) u78 78),Z6911,(R u1 Z14 1)⟩,⟨Z1115,(R Z4853 u76 76),Z1115,Z1115⟩,⟨Z1959,(R Z5306 u127 127),Z1959,Z1959⟩,⟨(R u57 Z2941 57),(R Z6010 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4152 u20 20) u84 84),Z7091,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1316,(R (R Z4948 u78 78) u117 117),Z1316,Z1316⟩,⟨Z2186,Z5458,Z2186,Z2186⟩,⟨(R u64 Z3219 64),Z6264,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4408 u117 117),Z7279,(R (R Z492 u76 76) u78 78)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5065 u20 20) u84 84),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2401,(R Z5662 u127 127),Z2401,Z2401⟩,⟨Z3506,(R Z6562 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z864,(R (R (R Z4747 u76 76) u78 78) u117 117),Z7648,Z864⟩,⟨Z1762,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1762,Z1762⟩,⟨Z2668,(R (R Z5785 u117 117) u127 127),Z2668,Z2668⟩,⟨Z3712,Z6760,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4016 u76 76),Z6972,(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R (R Z4872 u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5339 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6068,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4184 u20 20) u84 84),(R Z7135 u116 116),(R (R Z297 u72 72) u78 78)⟩,⟨Z1364,(R Z4992 u78 78),Z1364,Z1364⟩,⟨Z2238,Z5497,Z2238,Z2238⟩,⟨Z3337,(R Z6382 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z554,Z4554,(R Z7386 u116 116),Z554⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z5085 u20 20) u84 84),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u112 (R u80 Z2484 80) 112),Z5695,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3568,(R (R Z6634 u99 99) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4765 u20 20) u76 76) u84 84),Z7740,(R Z913 u84 84)⟩,⟨Z1825,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5811 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3756,(R Z6841 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4064 u78 78),(R Z6999 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4901 u76 76),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2083,(R Z5378 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6130,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4256,(R Z7163 u104 104),(R u7 Z340 7)⟩,⟨Z1392,(R (R Z5017 u78 78) u117 117),Z1392,Z1392⟩,⟨(R Z2267 u48 48),(R Z5531 u127 127),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3386,(R Z6432 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4620 u127 127),(R (R Z7550 u99 99) u116 116),Z625⟩,⟨(R u65 Z1703 65),(R (R Z5105 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z5715,Z2576,Z2576⟩,⟨Z3610,(R (R Z6684 u104 104) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z969,(R Z4793 u76 76),(R (R Z7780 u99 99) u116 116),Z969⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5224,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2834,(R Z5853 u117 117),Z2834,Z2834⟩,⟨Z3803,(R (R Z6867 u99 99) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4114 u78 78),Z7041,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1265 121),(R Z4923 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R Z5412 u117 117),Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),Z6192,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4331,(R Z7250 u99 99),Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5048 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5575,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,Z6496,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R Z4716 u117 117),(R Z7603 u116 116),(R u7 Z723 7)⟩,⟨Z1743,(R (R Z5138 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2620,Z5753,Z2620,Z2620⟩,⟨Z3661,Z6728,Z3661,Z3661⟩⟩,⟨⟨Z1076,(R (R Z4812 u76 76) u127 127),(R (R (R Z7825 u99 99) u104 104) u116 116),Z1076⟩,⟨(R Z1918 u117 117),Z5263,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u64 Z2883 64),(R (R Z5870 u117 117) u127 127),(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨Z3858,Z6891,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3986 u76 76),Z6918,(R u1 Z18 1)⟩,⟨Z1123,(R Z4857 u76 76),Z1123,Z1123⟩,⟨(R Z1971 u104 104),(R Z5311 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6022 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4168 u20 20) u84 84),Z7103,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1331,(R Z4955 u78 78),Z1331,Z1331⟩,⟨Z2194,Z5464,Z2194,Z2194⟩,⟨(R Z3237 u61 61),Z6280,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z514,(R Z4418 u127 127),(R Z7292 u116 116),Z514⟩,⟨Z1568,(R (R Z5070 u20 20) u84 84),Z1568,Z1568⟩,⟨Z2417,Z5670,Z2417,Z2417⟩,⟨Z3527,Z6580,Z3527,Z3527⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z7665 u116 116),(R Z885 u20 20)⟩,⟨Z1779,(R (R Z5167 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2674,Z5790,Z2674,Z2674⟩,⟨Z3718,Z6795,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4038 u76 76),(R Z6980 u116 116),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R Z4880 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5361,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z6084 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4192,Z7146,(R u7 Z315 7)⟩,⟨Z1372,(R Z5000 u78 78),Z1372,Z1372⟩,⟨Z2242,(R Z5502 u127 127),Z2242,Z2242⟩,⟨Z3355,Z6390,Z3355,Z3355⟩⟩,⟨⟨Z561,Z4570,Z7508,Z561⟩,⟨(R u96 Z1643 96),(R (R Z5090 u20 20) u84 84),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2507,Z5699,Z2507,Z2507⟩,⟨Z3574,(R (R Z6646 u99 99) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z917,(R Z4774 u76 76),Z7747,Z917⟩,⟨Z1829,(R (R Z5190 u20 20) u84 84),Z1829,Z1829⟩,⟨(R u126 Z2812 126),(R Z5816 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3776,(R Z6846 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4080 u78 78),(R Z7011 u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z4905 u20 20) u78 78) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2112 121),Z5388,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R Z6144 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4274,Z7184,(R u1 Z389 1)⟩,⟨Z1398,(R Z5021 u78 78),Z1398,Z1398⟩,⟨(R u112 Z2273 112),Z5540,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3413,Z6448,Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4642,(R Z7576 u116 116),(R (R Z649 u78 78) u79 79)⟩,⟨Z1720,(R (R Z5112 u20 20) u84 84),Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5724 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,(R Z6704 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z1044,(R Z4797 u76 76),(R (R Z7801 u99 99) u116 116),Z1044⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5233,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2842,(R Z5858 u117 117),Z2842,Z2842⟩,⟨Z3809,(R Z6875 u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4124 u20 20) u84 84),Z7047,Z159⟩,⟨(R u121 Z1274 121),(R Z4932 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5416 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6212,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z456,(R Z4356 u117 117),(R Z7255 u116 116),Z456⟩,⟨Z1484,(R (R Z5052 u78 78) u117 117),Z1484,Z1484⟩,⟨Z2339,(R Z5580 u127 127),Z2339,Z2339⟩,⟨Z3454,(R Z6514 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R Z4726 u127 127),(R (R Z7613 u99 99) u104 104),(R u1 Z817 1)⟩,⟨Z1750,(R (R Z5146 u20 20) u84 84),Z1750,Z1750⟩,⟨Z2634,(R Z5760 u127 127),Z2634,Z2634⟩,⟨Z3671,Z6738,Z3671,Z3671⟩⟩,⟨⟨Z1088,(R Z4823 u76 76),(R Z7834 u104 104),Z1088⟩,⟨(R Z1922 u117 117),Z5271,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2888,Z5960,Z2888,Z2888⟩,⟨Z3862,Z6895,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u76 76),Z6922,(R u65 Z22 65)⟩,⟨Z1127,(R Z4862 u76 76),Z1127,Z1127⟩,⟨Z1975,Z5321,Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6032,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,(R (R (R Z4173 u20 20) u84 84) u117 117),Z7124,Z268⟩,⟨Z1339,(R (R Z4962 u78 78) u117 117),Z1339,Z1339⟩,⟨Z2207,(R Z5472 u127 127),Z2207,Z2207⟩,⟨Z3317,Z6352,Z3317,Z3317⟩⟩,⟨⟨Z535,Z4504,Z7322,Z535⟩,⟨(R Z1578 u32 32),(R (R Z5076 u20 20) u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2425 u48 48),Z5678,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3546,(R Z6596 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z897,(R (R (R Z4756 u20 20) u76 76) u84 84),Z7693,Z897⟩,⟨Z1791,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1791,Z1791⟩,⟨Z2683,(R Z5795 u127 127),Z2683,Z2683⟩,⟨Z3733,(R Z6811 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4046 u76 76) u127 127),Z6989,(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),(R Z4892 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5368,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6100,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4220,(R Z7150 u116 116),(R u71 Z326 71)⟩,⟨Z1381,(R Z5006 u78 78),Z1381,Z1381⟩,⟨Z2250,Z5506,Z2250,Z2250⟩,⟨Z3373,Z6404,Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4586 u127 127),(R Z7520 u116 116),Z599⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5094 u20 20) u84 84),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5703 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z6656 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z942 u20 20),(R Z4779 u76 76),(R Z7754 u104 104),(R Z942 u20 20)⟩,⟨Z1834,(R Z5204 u117 117),Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z5828 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3783,(R Z6856 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u78 78),Z7023,(R u65 Z70 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2121 121),Z5403,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z6158,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4280,Z7211,(R u65 Z418 65)⟩,⟨(R u96 Z1421 96),(R (R Z5032 u78 78) u117 117),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 Z2280 112),(R Z5550 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3425,Z6464,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4686,(R Z7590 u99 99),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R (R Z5128 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2605,Z5741,Z2605,Z2605⟩,⟨Z3642,Z6714,Z3642,Z3642⟩⟩,⟨⟨Z1051,(R Z4802 u76 76),(R Z7813 u116 116),Z1051⟩,⟨Z1885,Z5249,Z1885,Z1885⟩,⟨Z2850,(R Z5862 u127 127),Z2850,Z2850⟩,⟨Z3830,(R Z6881 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4132 u20 20) u84 84),Z7055,(R Z166 u20 20)⟩,⟨(R u121 Z1280 121),(R Z4937 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2169,Z5423,Z2169,Z2169⟩,⟨(R u126 Z3199 126),(R Z6228 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z464,Z4380,(R Z7265 u99 99),Z464⟩,⟨Z1496,(R (R Z5056 u78 78) u127 127),Z1496,Z1496⟩,⟨Z2346,(R Z5585 u127 127),Z2346,Z2346⟩,⟨Z3488,(R Z6526 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),(R Z7628 u116 116),(R u65 Z845 65)⟩,⟨Z1754,(R (R Z5151 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2657,(R Z5775 u117 117),Z2657,Z2657⟩,⟨Z3679,(R Z6743 u104 104),Z3679,Z3679⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z4841 u76 76),(R (R Z7848 u104 104) u116 116),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1928,Z5279,Z1928,Z1928⟩,⟨Z2908,Z5980,Z2908,Z2908⟩,⟨Z3868,(R Z6899 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,Z6906,(R u1 Z9 1)⟩,⟨Z1109,(R Z4849 u76 76),Z1109,Z1109⟩,⟨Z1955,Z5301,Z1955,Z1955⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6002 u99 99),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4146 u20 20) u84 84),Z7085,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1312 u58 58),(R Z4944 u78 78),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2180,Z5452,Z2180,Z2180⟩,⟨(R u126 Z3208 126),Z6252,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4392,(R Z7274 u99 99),(R (R Z489 u76 76) u78 78)⟩,⟨(R u126 Z1533 126),(R (R Z5062 u20 20) u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5658,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3501,(R Z6552 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4743 u76 76) u78 78),Z7644,(R u65 Z854 65)⟩,⟨Z1759,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1759,Z1759⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5782 u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3707,Z6756,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4011 u76 76),Z6955,(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),(R (R Z4867 u76 76) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5326 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6056,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4180 u20 20) u84 84),(R Z7132 u104 104),(R (R Z294 u72 72) u78 78)⟩,⟨Z1349,(R Z4977 u78 78),Z1349,Z1349⟩,⟨Z2222,(R Z5487 u127 127),Z2222,Z2222⟩,⟨Z3326,Z6368,Z3326,Z3326⟩⟩,⟨⟨Z548,Z4546,Z7340,Z548⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5082 u20 20) u84 84),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u112 Z2432 112),(R Z5686 u127 127),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3563,Z6620,Z3563,Z3563⟩⟩,⟨⟨Z910,(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R Z7716 u99 99) u116 116),Z910⟩,⟨Z1822,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1822,Z1822⟩,⟨Z2738,Z5808,Z2738,Z2738⟩,⟨Z3750,(R Z6827 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4059 u78 78),Z6995,(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),(R (R Z4898 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u48 48),Z5374,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3022 57),Z6120,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R Z7158 u104 104),(R u7 Z335 7)⟩,⟨Z1389,(R Z5013 u78 78),Z1389,Z1389⟩,⟨Z2258,(R Z5528 u117 117),Z2258,Z2258⟩,⟨Z3382,Z6420,Z3382,Z3382⟩⟩,⟨⟨Z615,Z4610,(R Z7529 u116 116),Z615⟩,⟨(R u65 Z1692 65),(R (R Z5100 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z5711,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,(R Z6676 u104 104),Z3606,Z3606⟩⟩,⟨⟨(R Z966 u84 84),(R Z4787 u76 76),(R Z7768 u116 116),(R Z966 u84 84)⟩,⟨Z1839,(R Z5218 u117 117),Z1839,Z1839⟩,⟨Z2828,Z5835,Z2828,Z2828⟩,⟨Z3799,(R (R Z6864 u99 99) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4108 u78 78) u117 117),(R Z7036 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z5409,Z2136,Z2136⟩,⟨(R u64 Z3090 64),Z6180,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4310 u127 127),Z7229,(R u65 Z428 65)⟩,⟨Z1447,(R Z5045 u78 78),Z1447,Z1447⟩,⟨Z2310,Z5563,Z2310,Z2310⟩,⟨Z3439,Z6484,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R Z4707 u127 127),(R Z7595 u116 116),(R u7 Z719 7)⟩,⟨Z1739,(R (R Z5135 u20 20) u84 84),Z1739,Z1739⟩,⟨(R Z2612 u116 116),(R (R Z5749 u117 117) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3651,(R Z6724 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R Z1073 u117 117),(R Z4808 u76 76),(R Z7822 u99 99),(R Z1073 u117 117)⟩,⟨Z1897,Z5258,Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5867 u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3840,Z6888,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6912 u104 104),(R u1 Z15 1)⟩,⟨Z1118,(R Z4854 u76 76),Z1118,Z1118⟩,⟨Z1960,(R Z5308 u117 117),Z1960,Z1960⟩,⟨(R u57 Z2945 57),(R Z6012 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4154 u20 20) u84 84),Z7092,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1317,(R Z4949 u78 78),Z1317,Z1317⟩,⟨Z2187,(R Z5460 u117 117),Z2187,Z2187⟩,⟨(R u64 Z3220 64),(R Z6268 u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z493,Z4412,(R (R Z7285 u104 104) u116 116),Z493⟩,⟨(R u126 Z1544 126),(R (R Z5067 u20 20) u84 84),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z5663,Z2412,Z2412⟩,⟨Z3519,Z6568,Z3519,Z3519⟩⟩,⟨⟨Z873,(R (R Z4748 u76 76) u78 78),(R Z7650 u116 116),Z873⟩,⟨Z1763,(R (R Z5162 u20 20) u84 84),Z1763,Z1763⟩,⟨Z2669,Z5786,Z2669,Z2669⟩,⟨Z3713,(R Z6762 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4020 u76 76),Z6973,(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z4873 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5352,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6076 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7141,(R u7 Z304 7)⟩,⟨Z1365,(R Z4993 u78 78),Z1365,Z1365⟩,⟨(R Z2239 u99 99),(R Z5498 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3351,(R Z6384 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z555,Z4556,Z7491,Z555⟩,⟨(R u96 Z1637 96),(R (R Z5086 u20 20) u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z5696,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3569,(R (R Z6636 u99 99) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z4766 u20 20) u76 76) u84 84),Z7742,(R Z914 u84 84)⟩,⟨Z1826,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1826,Z1826⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5813 u117 117) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3757,Z6842,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4068 u78 78),Z7001,(R u65 Z63 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4902 u76 76) u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u57 Z2086 57),Z5379,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6132,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4266,(R (R Z7165 u104 104) u116 116),(R u7 Z341 7)⟩,⟨Z1393,(R Z5018 u78 78),Z1393,Z1393⟩,⟨(R u112 Z2269 112),Z5534,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3388,Z6436,Z3388,Z3388⟩⟩,⟨⟨Z644,Z4630,(R (R Z7559 u104 104) u116 116),Z644⟩,⟨(R u65 Z1704 65),(R (R Z5107 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5716 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3611,(R Z6688 u104 104),Z3611,Z3611⟩⟩,⟨⟨Z1023,(R Z4794 u76 76),(R (R Z7798 u99 99) u104 104),Z1023⟩,⟨(R (R Z1866 u99 99) u104 104),Z5227,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2836,Z5854,Z2836,Z2836⟩,⟨Z3805,(R Z6869 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4116 u78 78),Z7043,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1268 121),(R Z4926 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5413 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6196,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4332,Z7251,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5049 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,(R Z5576 u127 127),Z2332,Z2332⟩,⟨Z3447,Z6500,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4720 u117 117) u127 127),Z7604,(R u7 Z725 7)⟩,⟨Z1744,(R (R Z5139 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2623,(R Z5757 u117 117),Z2623,Z2623⟩,⟨Z3663,(R Z6729 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z1077,(R Z4816 u76 76),(R (R Z7828 u99 99) u116 116),Z1077⟩,⟨Z1919,(R Z5264 u117 117),Z1919,Z1919⟩,⟨Z2884,(R (R Z5871 u117 117) u127 127),Z2884,Z2884⟩,⟨Z3859,Z6892,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u76 76),Z6919,(R u65 Z19 65)⟩,⟨Z1124,(R (R Z4858 u76 76) u127 127),Z1124,Z1124⟩,⟨(R Z1972 u104 104),(R Z5312 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6024 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4170 u20 20) u84 84),Z7107,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1336,(R Z4956 u78 78),Z1336,Z1336⟩,⟨Z2198,Z5467,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6284,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z515,(R Z4420 u127 127),Z7308,Z515⟩,⟨Z1569,(R (R Z5071 u20 20) u84 84),Z1569,Z1569⟩,⟨Z2420,(R Z5671 u127 127),Z2420,Z2420⟩,⟨Z3531,(R Z6584 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4752 u20 20) u76 76) u84 84),Z7677,(R Z887 u20 20)⟩,⟨Z1787,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1787,Z1787⟩,⟨Z2677,(R Z5792 u117 117),Z2677,Z2677⟩,⟨Z3719,Z6796,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R Z4040 u76 76),Z6982,Z35⟩,⟨(R u71 Z1158 71),(R Z4881 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5362 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6088,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4196,(R Z7147 u104 104),(R u7 Z316 7)⟩,⟨Z1373,(R (R Z5001 u78 78) u127 127),Z1373,Z1373⟩,⟨Z2244,(R Z5503 u117 117),Z2244,Z2244⟩,⟨Z3357,Z6392,Z3357,Z3357⟩⟩,⟨⟨Z562,(R Z4576 u117 117),(R Z7510 u116 116),Z562⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5091 u20 20) u84 84),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u57 Z2509 57),Z5700,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3581,(R (R Z6648 u99 99) u116 116),Z3581,Z3581⟩⟩,⟨⟨(R Z938 u20 20),(R Z4775 u76 76),(R (R Z7749 u99 99) u104 104),(R Z938 u20 20)⟩,⟨Z1830,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1830,Z1830⟩,⟨(R u126 Z2813 126),Z5825,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3778,Z6847,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4082 u78 78),Z7013,(R u65 Z67 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z4906 u20 20) u78 78) u84 84),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2115 121),Z5394,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6148,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4275,Z7185,(R u1 Z392 1)⟩,⟨Z1404,(R Z5026 u78 78),Z1404,Z1404⟩,⟨(R u112 Z2274 112),(R Z5541 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3415,Z6452,Z3415,Z3415⟩⟩,⟨⟨(R Z650 u78 78),Z4644,Z7578,(R Z650 u78 78)⟩,⟨Z1723,(R (R Z5113 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R Z2586 u54 54) u58 58),Z5730,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3633,Z6708,Z3633,Z3633⟩⟩,⟨⟨Z1046,(R (R Z4798 u76 76) u127 127),(R Z7808 u104 104),Z1046⟩,⟨Z1871,(R Z5234 u127 127),Z1871,Z1871⟩,⟨Z2843,(R (R Z5859 u117 117) u127 127),Z2843,Z2843⟩,⟨Z3823,(R (R Z6876 u104 104) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4126 u20 20) u84 84),(R Z7048 u104 104),(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),(R (R Z4933 u78 78) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,(R Z5417 u127 127),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6216 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z459,Z4364,Z7256,Z459⟩,⟨Z1485,(R (R (R Z5053 u78 78) u117 117) u127 127),Z1485,Z1485⟩,⟨Z2342,(R Z5581 u117 117),Z2342,Z2342⟩,⟨Z3455,(R Z6516 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z823 1),(R Z4728 u127 127),(R (R Z7616 u99 99) u116 116),(R u1 Z823 1)⟩,⟨Z1751,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1751,Z1751⟩,⟨Z2635,Z5765,Z2635,Z2635⟩,⟨Z3674,Z6739,Z3674,Z3674⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z4838 u76 76),(R Z7842 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1923 u117 117),(R Z5273 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u64 Z2895 64),Z5964,(R u64 Z2895 64),(R u64 Z2895 64)⟩,⟨Z3863,(R Z6896 u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4004 u76 76),Z6923,(R u65 Z23 65)⟩,⟨Z1128,(R Z4863 u76 76),Z1128,Z1128⟩,⟨(R Z1976 u104 104),Z5322,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2953 121),Z6036,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z269,(R (R (R Z4174 u20 20) u84 84) u117 117),Z7128,Z269⟩,⟨Z1340,(R Z4963 u78 78),Z1340,Z1340⟩,⟨Z2210,Z5473,Z2210,Z2210⟩,⟨Z3318,Z6356,Z3318,Z3318⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4506,Z7329,(R (R Z540 u76 76) u79 79)⟩,⟨Z1579,(R (R Z5077 u20 20) u84 84),Z1579,Z1579⟩,⟨(R Z2426 u48 48),(R Z5679 u127 127),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3547,Z6600,Z3547,Z3547⟩⟩,⟨⟨Z899,(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z7698 u99 99),Z899⟩,⟨Z1818,(R (R Z5178 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2689 u20 20),(R Z5803 u117 117),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3735,(R Z6813 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4048 u76 76) u127 127),(R Z6990 u116 116),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),(R (R Z4893 u76 76) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z5369 u117 117),Z2042,Z2042⟩,⟨Z3018,Z6104,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),Z4224,(R (R Z7153 u99 99) u104 104),(R u71 Z328 71)⟩,⟨Z1384,(R Z5009 u78 78),Z1384,Z1384⟩,⟨Z2251,(R Z5507 u127 127),Z2251,Z2251⟩,⟨Z3375,Z6408,Z3375,Z3375⟩⟩,⟨⟨Z602,(R Z4588 u127 127),Z7522,Z602⟩,⟨Z1659,(R (R Z5096 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z6664,Z3593,Z3593⟩⟩,⟨⟨Z943,(R (R Z4780 u76 76) u117 117),Z7755,Z943⟩,⟨Z1835,Z5206,Z1835,Z1835⟩,⟨(R Z2821 u117 117),Z5829,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3784,Z6857,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4087 u78 78),Z7026,(R u65 Z71 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R (R Z4912 u20 20) u78 78) u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u121 Z2123 121),(R Z5404 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),Z6160,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4284,Z7217,(R u65 Z421 65)⟩,⟨Z1424,(R Z5033 u78 78),Z1424,Z1424⟩,⟨Z2282,Z5551,Z2282,Z2282⟩,⟨Z3427,(R Z6468 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4690 u127 127),Z7591,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1732,(R (R Z5129 u20 20) u84 84),Z1732,Z1732⟩,⟨(R Z2607 u116 116),(R Z5742 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3644,Z6717,Z3644,Z3644⟩⟩,⟨⟨Z1054,(R Z4803 u76 76),(R Z7817 u116 116),Z1054⟩,⟨Z1888,Z5252,Z1888,Z1888⟩,⟨Z2857,(R Z5863 u117 117),Z2857,Z2857⟩,⟨Z3833,(R Z6883 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4133 u20 20) u84 84),Z7058,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1288,(R Z4940 u78 78),Z1288,Z1288⟩,⟨Z2171,Z5426,Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z6232,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z476,Z4382,Z7266,Z476⟩,⟨Z1497,(R (R Z5057 u20 20) u84 84),Z1497,Z1497⟩,⟨Z2347,(R Z5586 u127 127),Z2347,Z2347⟩,⟨Z3489,Z6532,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4739 u76 76) u78 78),Z7633,(R u65 Z847 65)⟩,⟨Z1755,(R (R Z5152 u20 20) u84 84),Z1755,Z1755⟩,⟨(R (R Z2660 u99 99) u116 116),Z5776,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3689,Z6744,Z3689,Z3689⟩⟩,⟨⟨Z1103,(R (R Z4845 u76 76) u117 117),(R Z7851 u116 116),Z1103⟩,⟨Z1931,Z5283,Z1931,Z1931⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z5984,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨Z3875,Z6900,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37894 ok37894)
