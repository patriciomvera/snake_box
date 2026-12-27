import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s36882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995090955) (lf 138000521216048) (lf 57349)) (node (lf 22542605918217) (lf 1117012562409111592) (lf 118754235842630) (lf 22542605918217)) (node (lf 14295916691) (lf 8265105215404137693238) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 8855464093750886432854) (lf 16577781975) (lf 16577781975))) (node (node (lf 112160656171140) (lf 864776894657495068) (lf 6125039683181291503624) (lf 112160656171140)) (node (lf 12886352044) (lf 8855301941074556616748) (lf 12886352044) (lf 12886352044)) (node (lf 14564384981) (lf 1026938369496236090) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 1130496974085505032) (lf 3227927) (lf 3227927))) (node (node (lf 14563860617) (lf 8412670146501176623132) (lf 828753600833699860) (lf 14563860617)) (node (lf 69823216705591) (lf 105557411708980) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 8855401031261475225664) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 134700107366420) (lf 3244363) (lf 3244363))) (node (node (lf 6375858207) (lf 864791188308672552) (lf 855785095410728998) (lf 6375858207)) (node (lf 56630687899719) (lf 1026940568519524404) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 1035937872572366920) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 134700912394272) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 139646432919563) (lf 16443179112) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 139646433312808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 1035927976967716918) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056429) (lf 1080983764853407834) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 7822239228152575868956) (lf 747672311913824264) (lf 1204243)) (node (lf 3557072917) (lf 8855355984270085161004) (lf 3557072917) (lf 3557072917)) (node (lf 9150593986187843240136) (lf 1080987063388209210) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3162407) (lf 134699302060040) (lf 3162407) (lf 3162407))) (node (node (lf 972878685320429704) (lf 9371927859933582409756) (lf 82470351978518) (lf 972878685320429704)) (node (lf 106115691389105) (lf 963875879145439284) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273482279) (lf 8486529200181396406336) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342681) (lf 138001058545686) (lf 3342681) (lf 3342681))) (node (node (lf 1335331) (lf 7114014760) (lf 972868785957175334) (lf 1335331)) (node (lf 57730333745161) (lf 1144039658134208564) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792662138928) (lf 8855419052257054507084) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3539327) (lf 1103486373316771876) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 819740897712603164) (lf 134703328510020) (lf 13221601413)) (node (lf 95119232770189) (lf 1080958476085526572) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834326425623) (lf 1080969471201902650) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 8855473108646722584676) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 1008892084880883740) (lf 855758702299824136) (lf 46732801187861)) (node (lf 135801968320663) (lf 9371927868729675431980) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 1144046255204073530) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 134702523580428) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 9150666010240467468316) (lf 747685506053357600) (lf 18143888236565)) (node (lf 46734143692867) (lf 109958276907060) (lf 46734143692867) (lf 46734143692867)) (node (lf 62129454243941) (lf 8265096218100487585864) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457381) (lf 1130493676758532122) (lf 3457381) (lf 3457381))) (node (node (lf 1351717) (lf 963880277192015912) (lf 104465953521726) (lf 1351717)) (node (lf 182524098199564) (lf 981884780365168694) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056439) (lf 8855401042256591503444) (lf 2056439) (lf 2056439)) (node (lf 112155286634507) (lf 138001058676774) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 13490004101) (lf 774704901707366428) (lf 16845176906) (lf 13490004101)) (node (lf 7449468971) (lf 918828887084318764) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 1008918473160097850) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 9372063014101892137072) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238822162438) (lf 8855301932278463594524) (lf 7969741114352389636108) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 9372026947921477763116) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 8412634137495366893632) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309887) (lf 1130488178797658132) (lf 3309887) (lf 3309887))) (node (node (lf 121506840682637) (lf 100059182432296) (lf 792723701350400036) (lf 121506840682637)) (node (lf 125907840311491) (lf 1008922871206674484) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 8412697192288196706376) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162479) (lf 134700510019610) (lf 3162479) (lf 3162479))) (node (node (lf 1026915284114751620) (lf 981901273039798312) (lf 882809987549134910) (lf 1026915284114751620)) (node (lf 15101173961) (lf 864791191127326774) (lf 15101173961) (lf 15101173961)) (node (lf 8121147495) (lf 1144030862041235540) (lf 8121147495) (lf 8121147495)) (node (lf 119852807651335) (lf 138000118366250) (lf 119852807651335) (lf 119852807651335))))) (node (node (node (node (lf 286727) (lf 119852807700487) (lf 134702926594110) (lf 286727)) (node (lf 57727112241161) (lf 1117015860944044072) (lf 7382827078) (lf 57727112241161)) (node (lf 14698569923) (lf 9371909859828724056118) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 9371981935014948159574) (lf 2039929) (lf 2039929))) (node (node (lf 139271) (lf 963856087936040988) (lf 720650714149552136) (lf 139271)) (node (lf 131954281685164) (lf 7822320301741961707564) (lf 131954281685164) (lf 131954281685164)) (node (lf 14564384969) (lf 1117010363385823290) (lf 14564384969) (lf 14564384969)) (node (lf 3195163) (lf 1103486371437723656) (lf 3195163) (lf 3195163))) (node (node (lf 14563942549) (lf 9150539909450900865052) (lf 855765297758978068) (lf 14563942549)) (node (lf 96114251527134608588390430) (lf 117653516009524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603338648727339044) (lf 8412697187890150195264) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457357) (lf 1103466581167652886) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293661) (lf 100062672109608) (lf 972878685722574886) (lf 53330676293661)) (node (lf 12027736550504451858438) (lf 1117012562409111604) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 69826572574827) (lf 1080973869248757832) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473785) (lf 1130522264463933472) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 918839882200645643) (lf 1130511271360757822) (lf 1409392645)) (node (lf 11544125602) (lf 819749693805723692) (lf 11544125602) (lf 11544125602)) (node (lf 121510330671253) (lf 1080963973644107830) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 1026943867457142880) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 8412535038512355262492) (lf 7010555456314998652936) (lf 10134659219)) (node (lf 34638307581975) (lf 8265096202707324796972) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 125351439925306) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 1103463281961631756) (lf 3326247) (lf 3326247))) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 828753601236353050) (lf 50031738724379)) (node (lf 106115624272048) (lf 1035933474257109044) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273252903) (lf 8855473088855513284672) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473755) (lf 1130511268676403222) (lf 3473755) (lf 3473755))) (node (node (lf 3422904355) (lf 900825483422728232) (lf 101166479114282) (lf 3422904355)) (node (lf 14564270277) (lf 1144040757645852724) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 9150611993433217990732) (lf 974947) (lf 974947)) (node (lf 85765396856839) (lf 137999715713060) (lf 85765396856839) (lf 85765396856839)))) (node (node (node (lf 7231862348606289805445) (lf 918820090991149084) (lf 138001863524420) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 7379517379178834346028) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511405016791359471638) (lf 954873077803057210) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 1117018059967381604) (lf 3285391) (lf 3285391))) (node (node (lf 10182981059645083369476) (lf 1080949679992553500) (lf 7969876220142187741192) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 9371954890327439704108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 7896107289032050409536) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 1103489670241091596) (lf 3391797) (lf 3391797))) (node (node (lf 1946378261) (lf 94561892663336) (lf 882793494874718240) (lf 1946378261)) (node (lf 55530505183301) (lf 954875276826345524) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 8855392028460266979400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408231) (lf 1130496975293464602) (lf 3408231) (lf 3408231))) (node (node (lf 55528357437477) (lf 1035937872303685672) (lf 107764488405060) (lf 55528357437477)) (node (lf 15906480325) (lf 100062672142390) (lf 15906480325) (lf 15906480325)) (node (lf 2056419) (lf 8855419056655101018196) (lf 2056419) (lf 2056419)) (node (lf 1026915279751708683) (lf 137999849963558) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 352267) (lf 7822194192156302082076) (lf 138003205701720) (lf 352267)) (node (lf 1450033) (lf 1026915279751823404) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 1117004865827602490) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 1130484879457419272) (lf 3293453) (lf 3293453))) (node (node (lf 14429642899) (lf 7896107269240841109532) (lf 101164465569804) (lf 14429642899)) (node (lf 483373) (lf 900819985864507444) (lf 483373) (lf 483373)) (node (lf 15101272225) (lf 9150503900445091135552) (lf 15101272225) (lf 15101272225)) (node (lf 3195205) (lf 1130493676355878932) (lf 3195205) (lf 3195205))) (node (node (lf 990879889489084556) (lf 112155286732840) (lf 882795693897973796) (lf 990879889489084556)) (node (lf 125908377215173) (lf 1080980466318344244) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 9371927884122838220872) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342703) (lf 1130493677161185312) (lf 3342703) (lf 3342703))) (node (node (lf 30239321546787) (lf 116555346772008) (lf 104460987187262) (lf 30239321546787)) (node (lf 131956429390024) (lf 8043681236124437119030) (lf 131956429390024) (lf 131956429390024)) (node (lf 8523800663) (lf 8486484176279750525014) (lf 8523800663) (lf 8523800663)) (node (lf 125351036878859) (lf 138000118562858) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036928011) (lf 16443179078) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1117018059967332392) (lf 7382827102) (lf 57727649128457)) (node (lf 48933972369477) (lf 8412724203990356328502) (lf 48933972369477) (lf 48933972369477)) (node (lf 206716307046488) (lf 8412724223781565628506) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 385055) (lf 1035913683047710748) (lf 7969732104954111623176) (lf 385055)) (node (lf 3691405347) (lf 8412616112101741101100) (lf 3691405347) (lf 3691405347)) (node (lf 15101272277) (lf 1035947767908483130) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 134699301781512) (lf 3178785) (lf 3178785))) (node (node (lf 12416458889) (lf 8412679153700431380508) (lf 828753600967917590) (lf 12416458889)) (node (lf 17047224511) (lf 126450682773556) (lf 17047224511) (lf 17047224511)) (node (lf 125909316706469) (lf 9150566950839874437184) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424597) (lf 1103472078725873686) (lf 3424597) (lf 3424597))) (node (node (lf 10625756967207516225564) (lf 109955995090984) (lf 855775193363628070) (lf 10625756967207516225564)) (node (lf 57729259987013) (lf 123152416636980) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 9372026963314640552008) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 137999447605280) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 963886874261880843) (lf 1130522266477199422) (lf 4630683653)) (node (lf 3288703019) (lf 918828887084269612) (lf 3288703019) (lf 3288703019)) (node (lf 9003002017000365523092) (lf 918839882200645690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640414) (lf 8855473106447699329120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 9150404801462079504412) (lf 882806691161735176) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8043744281021662281772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 137453719216338) (lf 126450951569466) (lf 137453719216338) (lf 137453719216338)) (node (lf 3162411) (lf 1130488178260787212) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 8855464061865049227292) (lf 7969849208440028119066) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1144019866924613684) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 1144019866924957760) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375457) (lf 1130522263792844822) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 1008911876090232872) (lf 972870984309342250) (lf 12013838499)) (node (lf 118760746287240) (lf 1117024657037197364) (lf 118760746287240) (lf 118760746287240)) (node (lf 811059) (lf 1144026463994724428) (lf 811059) (lf 811059)) (node (lf 864776894657298439) (lf 134701181026340) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 581639) (lf 1008892084880736284) (lf 16442523718) (lf 581639)) (node (lf 1062944631225090188) (lf 8412535047308448284716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118761685926038) (lf 1026930672914726970) (lf 118761685926038) (lf 118761685926038)) (node (lf 3547567) (lf 1080990361923174502) (lf 3547567) (lf 3547567))) (node (node (lf 10537312389) (lf 7527136358968959959068) (lf 74773770616840) (lf 10537312389)) (node (lf 136902151184567) (lf 1035922479409578028) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 8486403099391829803072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 1103500665357533196) (lf 3359031) (lf 3359031))) (node (node (lf 1946329101) (lf 963864884028997672) (lf 828753601907441700) (lf 1946329101)) (node (lf 55530505150469) (lf 1026932871938015284) (lf 55530505150469) (lf 55530505150469)) (node (lf 66527500754985) (lf 8265105225299742343240) (lf 66527500754985) (lf 66527500754985)) (node (lf 3228009) (lf 1103486372645683226) (lf 3228009) (lf 3228009))) (node (node (lf 55528894341157) (lf 1144024264971190312) (lf 12348932166) (lf 55528894341157)) (node (lf 130305886822541) (lf 7379562420672666271798) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 8855446078252865290324) (lf 1859763) (lf 1859763)) (node (lf 100059182432267) (lf 137999850209318) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 81000833945388945089052676) (lf 8412490002516081475612) (lf 16442572904) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 1116987273641410604) (lf 62126769446957) (lf 62126769446957)) (node (lf 103972048137830297584173128) (lf 1008922871206674490) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260687) (lf 1130488177992351752) (lf 3260687) (lf 3260687))) (node (node (lf 10805764245) (lf 8486403079600620503068) (lf 76972793839628) (lf 10805764245)) (node (lf 532509) (lf 981884780365135924) (lf 532509) (lf 532509)) (node (lf 7181475939) (lf 8412670166292385923136) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 134702523645972) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 123151745187880) (lf 90167336304676) (lf 2214846487)) (node (lf 125907840311429) (lf 1008923970718318644) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 8855446071655795523656) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457393) (lf 1130496975696117792) (lf 3457393) (lf 3457393))) (node (node (lf 88859811120685952419553286) (lf 1008923970718318632) (lf 104460584730686) (lf 88859811120685952419553286)) (node (lf 5704933443) (lf 9150485880549023481910) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 9371927891819419615318) (lf 7986667575) (lf 7986667575)) (node (lf 131948911951883) (lf 138000118693930) (lf 131948911951883) (lf 131948911951883))))) (node (node (node (node (lf 1335443) (lf 7114014731) (lf 134704671424600) (lf 1335443)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 1026920777712959542) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 9371972930014716657754) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 1144000075715215388) (lf 828753600028393480) (lf 3288473613)) (node (lf 100067571941522) (lf 9150485875051465343020) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930377) (lf 1144034160575987770) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293473) (lf 1103500665089097736) (lf 3293473) (lf 3293473))) (node (node (lf 828750302433935496) (lf 8265123215508996046876) (lf 7969849206241004863510) (lf 828750302433935496)) (node (lf 4362592305) (lf 139646432919604) (lf 4362592305) (lf 4362592305)) (node (lf 1099004218327990436) (lf 1008911876761583680) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408215) (lf 1103475377260806166) (lf 3408215) (lf 3408215))) (node (node (lf 15100813469) (lf 119852807700520) (lf 972868784883286054) (lf 15100813469)) (node (lf 57729259986953) (lf 1035953265466703924) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584177088541540398) (lf 9371900864724097204300) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3408255) (lf 1130496975964553252) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074084997) (lf 1144039658134208523) (lf 138001460871230) (lf 11074084997)) (node (lf 3020201997) (lf 1008900880973856812) (lf 3020201997) (lf 3020201997)) (node (lf 48934106587159) (lf 1008911876090232890) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204511772862) (lf 9150666047623862812768) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 7748434236364146507923) (lf 918820090991296540) (lf 101164197330952) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265123224305089069100) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 131948912394298) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 1130493675819008012) (lf 3309867) (lf 3309867))) (node (node (lf 14631010459) (lf 9371981903129110954012) (lf 6493992592248802672672) (lf 14631010459)) (node (lf 14161584323) (lf 981894675969933364) (lf 14161584323) (lf 14161584323)) (node (lf 15503999142) (lf 8043699260418551283784) (lf 15503999142) (lf 15503999142)) (node (lf 3514795) (lf 137998776516630) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 1116998268757737512) (lf 882802290967740464) (lf 15235080355)) (node (lf 12175328519691862294538) (lf 900819985864540214) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056437) (lf 8043744303011894837332) (lf 2056437) (lf 2056437)) (node (lf 3489988615) (lf 137999716040740) (lf 3489988615) (lf 3489988615)))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548240924) (lf 134704670638154) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 135254360342678) (lf 1117002666804314170) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227913) (lf 9372026979807314968678) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 8265006121918684200988) (lf 7969687071156861091852) (lf 954848892909928580)) (node (lf 4228341803) (lf 1080958476085968940) (lf 4228341803) (lf 4228341803)) (node (lf 69825364451359) (lf 9371846814931498893376) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522871) (lf 137998105427980) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 94565113888808) (lf 747687705076613156) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 1117004865827602484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 8855401035659521736776) (lf 62129454227497) (lf 62129454227497)) (node (lf 3441003) (lf 137999044657178) (lf 3441003) (lf 3441003))) (node (node (lf 125905692565667) (lf 112157300195368) (lf 118759604682840) (lf 125905692565667)) (node (lf 1974477) (lf 8043645207327418089526) (lf 1974477) (lf 1974477)) (node (lf 2007269) (lf 1035944469642133588) (lf 2007269) (lf 2007269)) (node (lf 109955995041803) (lf 134702523826218) (lf 109955995041803) (lf 109955995041803)))) (node (node (node (lf 112710479093893) (lf 9150359765465805717532) (lf 7010438362724686807048) (lf 112710479093893)) (node (lf 91882494582086001678942224) (lf 8265006130714777223212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900407449987498056) (lf 1117009263874179130) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227925) (lf 1130493675550572552) (lf 3227925) (lf 3227925))) (node (node (lf 10805764233) (lf 8412634117704157593628) (lf 6125012668180596998164) (lf 10805764233)) (node (lf 1564735) (lf 100062672109620) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 9371900858127027437632) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 134700107120660) (lf 3408201) (lf 3408201))) (node (node (lf 4228112411) (lf 131948911951912) (lf 7010555472807673069606) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 1080981565829988404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177957) (lf 1026930673317609544) (lf 16175177957) (lf 16175177957)) (node (lf 3391859) (lf 1103486373048336416) (lf 3391859) (lf 3391859))) (node (node (lf 15436406946) (lf 1080981565829988392) (lf 107759119450180) (lf 15436406946)) (node (lf 6107586579) (lf 8412670160794827784246) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 8855446079352376918102) (lf 16712130743) (lf 16712130743)) (node (lf 100059450884107) (lf 138000521019440) (lf 100059450884107) (lf 100059450884107)))))) (node (node (node (node (node (lf 155653) (lf 112155286781963) (lf 134701986414640) (lf 155653)) (node (lf 57727112241189) (lf 1144034160575987752) (lf 118754638495814) (lf 57727112241189)) (node (lf 14698602707) (lf 8486466144289054965814) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 9150611998930776129622) (lf 16577781943) (lf 16577781943))) (node (node (lf 112161729912964) (lf 900805692213329948) (lf 6493974564656153624584) (lf 112161729912964)) (node (lf 16107577516) (lf 9150449846254446313516) (lf 16107577516) (lf 16107577516)) (node (lf 136904298930391) (lf 1035945568885194810) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 1130500272620437512) (lf 3277079) (lf 3277079))) (node (node (lf 14564139159) (lf 8486457122796149047324) (lf 101165002440724) (lf 14564139159)) (node (lf 69823216672799) (lf 109955995090996) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 9150548936441364922432) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 137998642249748) (lf 3293515) (lf 3293515))) (node (node (lf 1318945) (lf 900819985864507432) (lf 882806693175001126) (lf 1318945)) (node (lf 12027664485213765386246) (lf 1035947767908483124) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906480301) (lf 8855473093253559795784) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 137999447277600) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 900825483422728199) (lf 16845832296) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1117024657037197352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117112149942421) (lf 8855473083357955145782) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 1144034160576118874) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 7896026204447548293148) (lf 747672312316477448) (lf 1543675923)) (node (lf 1387137825643986964) (lf 9150503889449974857772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1117015860944044090) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 137997836943368) (lf 3227943) (lf 3227943))) (node (node (lf 972878685320413320) (lf 8412724189696705167388) (lf 972859989193064470) (lf 972878685320413320)) (node (lf 106115691389089) (lf 981890277923356724) (lf 106115691389089) (lf 106115691389089)) (node (lf 65428391796839) (lf 1026926275271098432) (lf 65428391796839) (lf 65428391796839)) (node (lf 3359067) (lf 1103486372377247766) (lf 3359067) (lf 3359067))) (node (node (lf 2617548835) (lf 131948912001064) (lf 91266445197350) (lf 2617548835)) (node (lf 12101532535098123534404) (lf 126450951569460) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 202317723664432) (lf 8412724216084984234060) (lf 202317723664432) (lf 202317723664432)) (node (lf 85764591550475) (lf 1130507971080994852) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 11074183301) (lf 85765799608348) (lf 134703328591940) (lf 11074183301)) (node (lf 97318390243469) (lf 1116987273641361452) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1116998268757737530) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 9150621013826612281444) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 1026906483658801180) (lf 855758702970912776) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 8412724198492798189612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1144050653250650170) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 138001058463756) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 9372026939125384740892) (lf 101165808025632) (lf 18143888236557)) (node (lf 55530505150531) (lf 1080973869248479284) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 8412670170690432434248) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 1103473178505953306) (lf 3506533) (lf 3506533))) (node (node (lf 29139809902627) (lf 981894675969933352) (lf 104465953570878) (lf 29139809902627)) (node (lf 1495237412451287052) (lf 1008906378532044854) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 9150548947436481200212) (lf 2023651) (lf 2023651)) (node (lf 94561490010123) (lf 1130507971215212582) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 13422895236) (lf 7084324429206577840156) (lf 16845226058) (lf 13422895236)) (node (lf 4228243495) (lf 954857684640153644) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 1035940071326974010) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 1103458883646619656) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965446) (lf 9150449837458353291292) (lf 747674510937079820) (lf 10256777044239291965446)) (node (lf 11584834533905444192282) (lf 9372062976718496792620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457315872) (lf 8486421113790339317824) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3350935) (lf 1103469879568367636) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 3892740136) (lf 972878685588357156) (lf 121506572181645)) (node (lf 125908377182403) (lf 1026937269984591924) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642281) (lf 8486484168583169130568) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244399) (lf 137999044902938) (lf 3244399) (lf 3244399))) (node (node (lf 125355399856260) (lf 1008922871206674472) (lf 972881979022819390) (lf 125355399856260)) (node (lf 16174915785) (lf 8855301946572114755638) (lf 16174915785) (lf 16174915785)) (node (lf 8121147479) (lf 9372026969911710318676) (lf 8121147479) (lf 8121147479)) (node (lf 119852807651339) (lf 138000118399018) (lf 119852807651339) (lf 119852807651339))))) (node (node (node (node (lf 286739) (lf 119852807700491) (lf 138001461477438) (lf 286739)) (node (lf 26940786647049) (lf 1035953265466703912) (lf 7382745162) (lf 26940786647049)) (node (lf 14698569875) (lf 8486484158687564480566) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484952) (lf 9150666042126304673878) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 253969) (lf 981870486713958428) (lf 6125057697579801018376) (lf 253969)) (node (lf 1466419) (lf 7896107278036934131756) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1144031961552699450) (lf 16711885015) (lf 16711885015)) (node (lf 3244315) (lf 1130507969201946632) (lf 3244315) (lf 3244315))) (node (node (lf 12416360585) (lf 9371900838335818137628) (lf 882786897804951572) (lf 12416360585)) (node (lf 140200686117047) (lf 119852807700532) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134550210374361710628) (lf 8486484164185122619456) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490125) (lf 1130488178931875862) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293649) (lf 1116992771199516712) (lf 101166210596902) (lf 53330676293649)) (node (lf 12027736550504384708614) (lf 1144034160575987764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856929839) (lf 1117002666804592712) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506553) (lf 137999447474208) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 1026932871938015243) (lf 138001460543550) (lf 2483134469)) (node (lf 1400994) (lf 94561892728876) (lf 1400994) (lf 1400994)) (node (lf 9003002018649834406084) (lf 1144014369366818870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 8855464099248444571744) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10403094675) (lf 8486322014807327686684) (lf 7969786148149640167432) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 8486457131592242069548) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275482) (lf 1080989262411497530) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408169) (lf 1130484879725854732) (lf 3408169) (lf 3408169))) (node (node (lf 50031738740763) (lf 9371954881531346681884) (lf 882806692369694746) (lf 50031738740763)) (node (lf 106115624272032) (lf 105560230330420) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 9371981922920320254016) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 137998776188950) (lf 3490139) (lf 3490139))) (node (node (lf 87650737709102135901454371) (lf 918839882200645672) (lf 101166479163434) (lf 87650737709102135901454371)) (node (lf 13490495625) (lf 131948912394292) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 8855473095452583051340) (lf 974931) (lf 974931)) (node (lf 85765396856843) (lf 134701180862500) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 73735) (lf 954848888546983964) (lf 16844931142) (lf 73735)) (node (lf 792728653582860428) (lf 7527091331768779194412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748119) (lf 963880277192015930) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 1144039658134257764) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 1116978477548388380) (lf 882780300735184904) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 8486529189186280128556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265136760400524181660) (lf 8043681241621995257920) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473717) (lf 134699570216972) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 900814488306286632) (lf 87967910117408) (lf 18143888187405)) (node (lf 55531042054213) (lf 963882476215304244) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 9150539933640156676168) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424615) (lf 1130500273828397082) (lf 3424615) (lf 3424615))) (node (node (lf 29139809902597) (lf 109958276907048) (lf 12348637254) (lf 29139809902597)) (node (lf 13758931085) (lf 1080963973643714614) (lf 13758931085) (lf 13758931085)) (node (lf 2056403) (lf 9150566961834990714964) (lf 2056403) (lf 2056403)) (node (lf 94565113888779) (lf 1103500667102363686) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 614411) (lf 7895981168451274506268) (lf 16442523742) (lf 614411)) (node (lf 62125695688745) (lf 1035922479140782124) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769429) (lf 1144026463994478650) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 1103464381204840456) (lf 3162383) (lf 3162383))) (node (node (lf 14429905047) (lf 8043681221830785957916) (lf 972878683977744396) (lf 14429905047)) (node (lf 483357) (lf 918834384642424884) (lf 483357) (lf 483357)) (node (lf 123709823844512) (lf 9371864829330008408128) (lf 123709823844512) (lf 123709823844512)) (node (lf 3342661) (lf 1103473178103300116) (lf 3342661) (lf 3342661))) (node (node (lf 990878240020267148) (lf 116553870114856) (lf 90166933372964) (lf 990878240020267148)) (node (lf 117111478853765) (lf 1117009263874179124) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751456828358694338600) (lf 8412724213885960978504) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375473) (lf 1103473178908606496) (lf 3375473) (lf 3375473))) (node (node (lf 56628540153895) (lf 1080980466318344232) (lf 972881979022852158) (lf 56628540153895)) (node (lf 1728595) (lf 8265042165009354391606) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 981902373625217110) (lf 8523800631) (lf 8523800631)) (node (lf 126450682724363) (lf 134701583761450) (lf 126450682724363) (lf 126450682724363))))) (node (node (node (node (lf 1204357) (lf 126450682773511) (lf 16845832262) (lf 1204357)) (node (lf 10920940892388331929636) (lf 1144039658134208552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 46734814781461) (lf 9150593966940080570422) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437720) (lf 8486511200076538052698) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9961448981879765155846) (lf 85769020932124) (lf 738665112659066888) (lf 9961448981879765155846)) (node (lf 3691405331) (lf 8486403088396713525292) (lf 3691405331) (lf 3691405331)) (node (lf 136903762026697) (lf 119853881704506) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211553) (lf 137997836664840) (lf 3211553) (lf 3211553))) (node (node (lf 14563942537) (lf 8855401011470265925660) (lf 747680008495218710) (lf 14563942537)) (node (lf 139650863194294) (lf 7114014772) (lf 139650863194294) (lf 139650863194294)) (node (lf 130307497435301) (lf 9371927879724791709760) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 1130493676490096662) (lf 3473749) (lf 3473749))) (node (node (lf 10625756967207516225552) (lf 112155286781992) (lf 855775194974240806) (lf 10625756967207516225552)) (node (lf 40136939708425) (lf 1080987063388209204) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 9372062992111659581512) (lf 61030076833839) (lf 61030076833839)) (node (lf 3416479) (lf 1103473179177041956) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 1080980466318344203) (lf 138001460740158) (lf 4630814725)) (node (lf 26941055131661) (lf 954857684640104492) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 954868679756480570) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884563640382) (lf 9371981940512506298464) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 9371765730346996776988) (lf 101164197134344) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8265105209906579554348) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 137453719216282) (lf 1080990361923141690) (lf 137453719216282) (lf 137453719216282)) (node (lf 3195179) (lf 1103469879031496716) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 9150611967044938924060) (lf 882790196339834906) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 918844280247222324) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118569510) (lf 9150666030031676768320) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408225) (lf 137998776385558) (lf 3408225) (lf 3408225))) (node (node (lf 15235063971) (lf 1026926274868150312) (lf 855785096081817648) (lf 15235063971)) (node (lf 50032947060803) (lf 1144046255204073524) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 9150666036628746534988) (lf 679987) (lf 679987)) (node (lf 85769020735499) (lf 137999715909668) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1122313) (lf 1026906483658653724) (lf 16845176902) (lf 1122313)) (node (lf 1062946280693858444) (lf 8486322023603420708908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108004270019068054) (lf 1035937872303685690) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3383707) (lf 1117019159479009382) (lf 3383707) (lf 3383707))) (node (node (lf 14295474325) (lf 7822284264148849655836) (lf 972852293282758664) (lf 14295474325)) (node (lf 16711622839) (lf 8855473077860397006892) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001951) (lf 900825485704495168) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408183) (lf 137998105296908) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 1008900880973791272) (lf 747687702794911780) (lf 88521223397525)) (node (lf 55531042021381) (lf 1035940071326974004) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273269289) (lf 8412679177889687191624) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342697) (lf 1130507970409906202) (lf 3342697) (lf 3342697))) (node (node (lf 88253503491431971867082756) (lf 954875276826345512) (lf 118759604551754) (lf 88253503491431971867082756)) (node (lf 1062970472097415308) (lf 7527136373262611120182) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1728691) (lf 9150593983432754987092) (lf 1728691) (lf 1728691)) (node (lf 3892740107) (lf 134701315375142) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 81000834017446539126980612) (lf 8486276978811053899804) (lf 16845226088) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 1144008871808286764) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691792317210438565960) (lf 1035944469373550650) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293455) (lf 1103469878763061256) (lf 3293455) (lf 3293455))) (node (node (lf 10134659209) (lf 900805694495195164) (lf 972854492306014220) (lf 10134659209)) (node (lf 434221) (lf 1008906378532012084) (lf 434221) (lf 434221)) (node (lf 7181492323) (lf 954868681233039424) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 1103486372243030036) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 125351036878888) (lf 828755801064947750) (lf 4228128799)) (node (lf 125908377182341) (lf 1026938369496236084) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 9150593976835685220424) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 1130500274231050272) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 1026938369496236072) (lf 104460987465790) (lf 88859811120685952352403462)) (node (lf 5704933395) (lf 9371846809433940754486) (lf 5704933395) (lf 5704933395)) (node (lf 17114800375) (lf 8412724221582542372950) (lf 17114800375) (lf 17114800375)) (node (lf 136347495333899) (lf 134702523875376) (lf 136347495333899) (lf 136347495333899))))) (node (node (node (node (lf 1597587) (lf 131948912001031) (lf 138003206307928) (lf 1597587)) (node (lf 58827831877675) (lf 1144040757645852712) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544182333624451366932) (lf 8855464076158700388406) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905573990584) (lf 1035947768177016922) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214731785) (lf 819740897981153308) (lf 7010510420318724866056) (lf 2214731785)) (node (lf 3557187621) (lf 9371846803936382615596) (lf 3557187621) (lf 3557187621)) (node (lf 15101272265) (lf 1026943867054456890) (lf 15101272265) (lf 15101272265)) (node (lf 3359011) (lf 1130522262853320712) (lf 3359011) (lf 3359011))) (node (node (lf 972865490509791368) (lf 981870487788011548) (lf 855766398881218582) (lf 972865490509791368)) (node (lf 4362592289) (lf 900825483422728244) (lf 4362592289) (lf 4362592289)) (node (lf 9003074083391570215076) (lf 8855446067257749012544) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424599) (lf 1130496975025029142) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454621) (lf 123151745237032) (lf 91265773912102) (lf 123708011454621)) (node (lf 57730333745221) (lf 125351439925300) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 8412679180088710447180) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 1130500274499485732) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221568645) (lf 139646433312775) (lf 134703328313412) (lf 13221568645)) (node (lf 11068262641749675245580) (lf 1026915279751774252) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232775721031) (lf 1026926274868150330) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114808510) (lf 9372026976508780085344) (lf 17114808510) (lf 17114808510))) (node (node (lf 1220629) (lf 954848888547131420) (lf 101164197412872) (lf 1220629)) (node (lf 105015642841239) (lf 8486484153190006341676) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853197) (lf 136347495776314) (lf 14832853197) (lf 14832853197)) (node (lf 3326251) (lf 1130494775330652172) (lf 3326251) (lf 3326251))) (node (node (lf 119857237680274) (lf 1080949679992946716) (lf 738678306798600224) (lf 119857237680274)) (node (lf 15235326147) (lf 1008916274136809524) (lf 15235326147) (lf 15235326147)) (node (lf 135255434215590) (lf 9150503904843137646664) (lf 135255434215590) (lf 135255434215590)) (node (lf 3375461) (lf 1103469879971020826) (lf 3375461) (lf 3375461))) (node (node (lf 12013887651) (lf 1144019866924613672) (lf 972874283515314224) (lf 12013887651)) (node (lf 1679437) (lf 918834384642457654) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 8265105231896812109908) (lf 2007267) (lf 2007267)) (node (lf 3489988619) (lf 1130496976098770982) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 9740205138888510980100) (lf 1144000075715117084) (lf 138003205521482) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 9371765739143089799212) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1144024264971190330) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 9372063008604333998182) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 8412580074508629049372) (lf 720652910891106316) (lf 1237015)) (node (lf 4228341787) (lf 1116987273641803820) (lf 4228341787) (lf 4228341787)) (node (lf 12913288357932668993566) (lf 7822338327135587500096) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3391803) (lf 1103464382010146836) (lf 3391803) (lf 3391803))) (node (node (lf 121506572230805) (lf 1080958476085461032) (lf 747687705479266340) (lf 121506572230805)) (node (lf 112713432342723) (lf 1144026463994478644) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 9150548940839411433544) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 1103500666297057306) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565637) (lf 1080976068271767592) (lf 12348883038) (lf 125905692565637)) (node (lf 1843401) (lf 8265006136212335362102) (lf 1843401) (lf 1843401)) (node (lf 2007253) (lf 8855473099850629562452) (lf 2007253) (lf 2007253)) (node (lf 112155286732811) (lf 138001058709546) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 112711552835717) (lf 9371720694350722990108) (lf 675614715594063880) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 8412580083304722071596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709622509781) (lf 1144030862041055290) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277077) (lf 1103473177297993736) (lf 3277077) (lf 3277077))) (node (node (lf 12416458903) (lf 8486421093999130017820) (lf 6493947549655459119124) (lf 12416458903)) (node (lf 35738356244535) (lf 1080963973643681844) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 8043744292016778559552) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 137998642003988) (lf 3457353) (lf 3457353))) (node (node (lf 6375596059) (lf 136347495333928) (lf 792724798580326438) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 1117010363385823284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177933) (lf 8855464086054305038408) (lf 16175177933) (lf 16175177933)) (node (lf 3424627) (lf 1130507970812559392) (lf 3424627) (lf 3424627))) (node (node (lf 126456052375714) (lf 1117010363385823272) (lf 972885278631592004) (lf 126456052375714)) (node (lf 14430150867) (lf 9150539923744552026166) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 9150593984532266614870) (lf 17114783975) (lf 17114783975)) (node (lf 1026920777309929483) (lf 138000521052208) (lf 1026920777309929483) (lf 1026920777309929483)))))) (node (node (node (node (node (lf 286725) (lf 116553870163979) (lf 138000521297968) (lf 286725)) (node (lf 26940786663433) (lf 1026943867054456872) (lf 6980091974) (lf 26940786663433)) (node (lf 14430134467) (lf 8855401025763917086774) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 9371972927815693402198) (lf 16577650871) (lf 16577650871))) (node (node (lf 112161730035853) (lf 918820090991247388) (lf 7231844327605877866504) (lf 112161730035853)) (node (lf 131954281685164) (lf 9371810775139363586092) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101272279) (lf 117654858416186) (lf 15101272279) (lf 15101272279)) (node (lf 3293463) (lf 134702523547656) (lf 3293463) (lf 3293463))) (node (node (lf 10805747849) (lf 954848890023739420) (lf 101165002637332) (lf 10805747849)) (node (lf 96111964126363120197550110) (lf 112155286782004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 9371909865326282195008) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375437) (lf 134700107415572) (lf 3375437) (lf 3375437))) (node (node (lf 53328528793629) (lf 1026920777309929512) (lf 101166210400294) (lf 53328528793629)) (node (lf 12027736542807803314182) (lf 119853881704500) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080994217999302828) (lf 9150620998433449492552) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424633) (lf 137999447310368) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 900825483422728203) (lf 16443179118) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1144046255204073512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237829) (lf 9150620988537844842550) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 9372026973210245202010) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 8043600157037493141532) (lf 765686710423339016) (lf 1812111379)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 1144037459110920250) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 134699302109192) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 8486511165991677591580) (lf 972859989864153110) (lf 1269787)) (node (lf 106115691323553) (lf 1008911876090232884) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 8855464081656258527296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 1130507970141470742) (lf 3391835) (lf 3391835))) (node (node (lf 2885984291) (lf 136347495383080) (lf 91266847850534) (lf 2885984291)) (node (lf 12101532535098123534344) (lf 1080990361923141684) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175177905) (lf 8855446073854818779212) (lf 16175177905) (lf 16175177905)) (node (lf 774704900767711239) (lf 1103489671851704356) (lf 774704900767711239) (lf 774704900767711239)))) (node (node (node (lf 13221666949) (lf 864776894657396764) (lf 138001863475268) (lf 13221666949)) (node (lf 130304007577765) (lf 1144008871808237612) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 1144019866924613690) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 9371981942711529554020) (lf 3252619) (lf 3252619))) (node (node (lf 10182836931262867980292) (lf 1035913683047759900) (lf 855758703373565960) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 8486511174787770613804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 7527172407557188288576) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 1103486371706159116) (lf 3309873) (lf 3309873))) (node (node (lf 2214830107) (lf 94561490010152) (lf 855771897110446112) (lf 2214830107)) (node (lf 55531042021443) (lf 1117002666804314164) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498697) (lf 8486457146985404858440) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 1130494776270176282) (lf 3539301) (lf 3539301))) (node (node (lf 55528088969251) (lf 1008916274136809512) (lf 107764488159300) (lf 55528088969251)) (node (lf 182524098150412) (lf 1026920777309962294) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023635) (lf 9371909876321398472788) (lf 2023635) (lf 2023635)) (node (lf 94561892663307) (lf 134701315047462) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 106507) (lf 7379472334386467536924) (lf 134704670769240) (lf 106507)) (node (lf 7449468967) (lf 981879282807029804) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 112157300195386) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 1130480481410842632) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 9371810766343270563868) (lf 855785093665898508) (lf 84023517546408279781031942)) (node (lf 532539) (lf 100059450884148) (lf 532539) (lf 532539)) (node (lf 193520556769312) (lf 918839884214009920) (lf 193520556769312) (lf 193520556769312)) (node (lf 3547567) (lf 1130491477332590612) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 105557411659816) (lf 101166076461092) (lf 720662262378037388)) (node (lf 117111747322053) (lf 1035944469373550644) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 981894677043822664) (lf 62129453998121) (lf 62129453998121)) (node (lf 3285391) (lf 137999044952090) (lf 3285391) (lf 3285391))) (node (node (lf 125355869642884) (lf 1026937269984591912) (lf 104459913445438) (lf 125355869642884)) (node (lf 16175079629) (lf 7527172402059630149686) (lf 16175079629) (lf 16175079629)) (node (lf 8121147447) (lf 9372062998708729348180) (lf 8121147447) (lf 8121147447)) (node (lf 123151745187851) (lf 1103500667370799146) (lf 123151745187851) (lf 123151745187851))))) (node (node (node (node (lf 548883) (lf 123151745236999) (lf 134703329247300) (lf 548883)) (node (lf 57727649128485) (lf 125351439925288) (lf 118754235891800) (lf 57727649128485)) (node (lf 8043744303020015894674) (lf 9150566945342316298294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161192) (lf 9372026971011221946454) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 385041) (lf 1008892084880834588) (lf 6493992579054663139336) (lf 385041)) (node (lf 3691421747) (lf 8043681230626878980140) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493385) (lf 1008926169741606970) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277083) (lf 1103489669972656136) (lf 3277083) (lf 3277083))) (node (node (lf 14563844233) (lf 8043744272225569259548) (lf 81371243282452) (lf 14563844233)) (node (lf 12886466742) (lf 123151745237044) (lf 12886466742) (lf 12886466742)) (node (lf 1603336999258325028) (lf 981890278997311552) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375445) (lf 1103469879702585366) (lf 3375445) (lf 3375445))) (node (node (lf 10625612834976808796176) (lf 1144014369366392872) (lf 101166210678822) (lf 10625612834976808796176)) (node (lf 1646665) (lf 1026943867054456884) (lf 1646665) (lf 1646665)) (node (lf 69826572574823) (lf 1144024264971468872) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539321) (lf 134700912672800) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 112157300195339) (lf 138001460576318) (lf 4630618117)) (node (lf 1417261) (lf 864785690750517292) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 9372062982216054931510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 9150612004428334268512) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 819740901202378780) (lf 792708308187611144) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 9150539918246993887276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 1117018059967332410) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457321) (lf 1103464381473275916) (lf 3457321) (lf 3457321))) (node (node (lf 85231410240267290920763402) (lf 8486529180390187106332) (lf 101165405093914) (lf 85231410240267290920763402)) (node (lf 106115624206496) (lf 1080969471201902644) (lf 106115624206496) (lf 106115624206496)) (node (lf 108203214782563847118798918) (lf 1080969471202246720) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 137998776221718) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 954868679756480552) (lf 882798992432857130) (lf 11208532131)) (node (lf 119310502109321) (lf 136347495776308) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 9371981929517390020684) (lf 974899) (lf 974899)) (node (lf 85765799510023) (lf 137999715745828) (lf 85765799510023) (lf 85765799510023)))) (node (node (node (lf 188423) (lf 963856087935942684) (lf 134704670638150) (lf 188423)) (node (lf 1062946280693907620) (lf 7896026213243641315372) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804250415255) (lf 981894675969933370) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 9150666049822886068324) (lf 3482023) (lf 3482023))) (node (node (lf 14295408787) (lf 1144000075715264540) (lf 972852292208869384) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 8265042170506912530496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 134699570249740) (lf 3506485) (lf 3506485))) (node (node (lf 2214830101) (lf 918828887084204072) (lf 972865487422292000) (lf 2214830101)) (node (lf 46734143692805) (lf 981896874993221684) (lf 46734143692805) (lf 46734143692805)) (node (lf 62129454243881) (lf 9371900862525073948744) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457383) (lf 134702523695130) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 1080973869248479272) (lf 12348801094) (lf 55528894308389)) (node (lf 15906480269) (lf 1116992771199549494) (lf 15906480269) (lf 15906480269)) (node (lf 2056371) (lf 8412724220483030745172) (lf 2056371) (lf 2056371)) (node (lf 1080958476085461003) (lf 137999850127398) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1155085) (lf 8043555121041219354652) (lf 16845176926) (lf 1155085)) (node (lf 35737416605737) (lf 94565114003500) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 963886874261880890) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 1130485978969063432) (lf 3211535) (lf 3211535))) (node (node (lf 118209782145171) (lf 8265042150715703230492) (lf 101164465848332) (lf 118209782145171)) (node (lf 532533) (lf 954863182198259764) (lf 532533) (lf 532533)) (node (lf 1859683) (lf 7896161332227578953792) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1130494775867523092) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489035404) (lf 117653515960360) (lf 90166933405732) (lf 990879889489035404)) (node (lf 125907571875973) (lf 1144030862041055284) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076801099) (lf 8486511190180933402696) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408241) (lf 1130494776672829472) (lf 3408241) (lf 3408241))) (node (node (lf 88858040197222780681601030) (lf 1117009263874179112) (lf 972881979425620030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 8486403093894271664182) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 8855419057754612645974) (lf 7986798679) (lf 7986798679)) (node (lf 7113965575) (lf 138000118644778) (lf 7113965575) (lf 7113965575))))) (node (node (node (node (lf 1335429) (lf 126450682773515) (lf 16443179082) (lf 1335429)) (node (lf 10920940888539839889416) (lf 126450951569448) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 48933972254741) (lf 9371954895824997842998) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 1008926170412744794) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140957193) (lf 1080949679992504348) (lf 738665113061720072) (lf 1140957193)) (node (lf 12282388643) (lf 900814490588217388) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 1080983764853276730) (lf 14564368585) (lf 14564368585)) (node (lf 3244321) (lf 134699301814280) (lf 3244321) (lf 3244321))) (node (node (lf 14564139169) (lf 9150548916650155622428) (lf 101165136936982) (lf 14564139169)) (node (lf 17047216310) (lf 131948912001076) (lf 17047216310) (lf 17047216310)) (node (lf 1099008066820260036) (lf 8412724209487914467392) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490133) (lf 1103473178237517846) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207516209168) (lf 116553870164008) (lf 855775195645329446) (lf 10625756967207516209168)) (node (lf 57730333745223) (lf 1117015860944044084) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324271) (lf 8855392030659290234956) (lf 69826438324271) (lf 69826438324271)) (node (lf 3359103) (lf 1130494776941264932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9463472261) (lf 119853881704455) (lf 134702925938750) (lf 9463472261)) (node (lf 24741897609229) (lf 963864884029063212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 963875879145439290) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 1080987063388291168) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161207443) (lf 864776894657544220) (lf 101164197167112) (lf 14161207443)) (node (lf 105015777091751) (lf 8486466138791496826924) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020867820241050) (lf 1117019159478976570) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244331) (lf 1130491476795719692) (lf 3244331) (lf 3244331))) (node (node (lf 10470252690) (lf 9371972895929856196636) (lf 972862188216320026) (lf 10470252690)) (node (lf 5033730115) (lf 954873077803057204) (lf 5033730115) (lf 5033730115)) (node (lf 16510673122) (lf 9372026958916594040896) (lf 16510673122) (lf 16510673122)) (node (lf 3440993) (lf 134700241584150) (lf 3440993) (lf 3440993))) (node (node (lf 11476983971) (lf 1035933474257109032) (lf 972878686393663536) (lf 11476983971)) (node (lf 58829979623499) (lf 1144050653250650164) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 9372026965513663807564) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94560953106439) (lf 134701181108260) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 40134925950981) (lf 1035913683047612444) (lf 16442572870) (lf 40134925950981)) (node (lf 3288719403) (lf 819749697295401004) (lf 3288719403) (lf 3288719403)) (node (lf 1108004270019068054) (lf 109958276907066) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 1144040757645885542) (lf 3178761) (lf 3178761))) (node (node (lf 14295408773) (lf 7896071240443822080028) (lf 74774173515784) (lf 14295408773)) (node (lf 16711688377) (lf 9150620983040286703660) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 8855337980866691924032) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424567) (lf 134699570495500) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397517) (lf 1026915279751708712) (lf 747687703063347236) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 112157300195380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 8486466154184659615816) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 1103489671180615706) (lf 3359083) (lf 3359083))) (node (node (lf 88255274378863047984037892) (lf 1026932871938015272) (lf 12348801098) (lf 88255274378863047984037892)) (node (lf 1679561) (lf 7822284278442500816950) (lf 1679561) (lf 1679561)) (node (lf 9224480056518695862450) (lf 9371954912317672259668) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 105557411659783) (lf 137999850258470) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 81000834017453136398098442) (lf 774704904928591900) (lf 828743704423596040) (lf 81000834017453136398098442)) (node (lf 62125695639569) (lf 7822284272944942678060) (lf 62125695639569) (lf 62125695639569)) (node (lf 12691900407449987498068) (lf 116555346772026) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3326223) (lf 1130491476527284232) (lf 3326223) (lf 3326223))) (node (node (lf 12416376981) (lf 9150485866255372320796) (lf 76973196771340) (lf 12416376981)) (node (lf 434205) (lf 1026920777309929524) (lf 434205) (lf 434205)) (node (lf 6913024067) (lf 8855392024062220468288) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 1130507970007253012) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 126450682724392) (lf 765703203097755686) (lf 6375612447)) (node (lf 8412670172896167502018) (lf 1035945568885194804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545428901930) (lf 9371954905720602493000) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506545) (lf 134702523744288) (lf 3506545) (lf 3506545))) (node (node (lf 127005875298467) (lf 1035945568885194792) (lf 972885277557702724) (lf 127005875298467)) (node (lf 6107619411) (lf 9150503894947532996662) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 8486511197877514797142) (lf 16712130791) (lf 16712130791)) (node (lf 139646432870407) (lf 138001058758704) (lf 139646432870407) (lf 139646432870407))))) (node (node (node (node (lf 1597603) (lf 131948912001035) (lf 16443179102) (lf 1597603)) (node (lf 58827831894059) (lf 131948912394280) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531270608053633044) (lf 9150611981338590085174) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089211) (lf 8855473103149164445786) (lf 2089211) (lf 2089211))) (node (node (lf 3288473609) (lf 7379517370382741323804) (lf 747672309632122888) (lf 3288473609)) (node (lf 3557187605) (lf 7822338316140471222316) (lf 3557187605) (lf 3557187605)) (node (lf 16711950553) (lf 1035951066443415610) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 134699301978120) (lf 3195173) (lf 3195173))) (node (node (lf 972878685320429716) (lf 8855419025868775440412) (lf 855766399552307222) (lf 972878685320429716)) (node (lf 35738356162593) (lf 918839882200645684) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820014244) (lf 9150593972437638709312) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178841) (lf 1130500273559961622) (lf 3178841) (lf 3178841))) (node (node (lf 15101075617) (lf 125351036928040) (lf 91266445000742) (lf 15101075617)) (node (lf 48933166948361) (lf 1080989262411497524) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 9150548943038434689100) (lf 62129856913457) (lf 62129856913457)) (node (lf 3473791) (lf 134702523777060) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10000375941) (lf 774704900767809564) (lf 138001863229508) (lf 10000375941)) (node (lf 97318390292645) (lf 1035922479140732972) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 1035933474257109050) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 9372063005305799114848) (lf 3187075) (lf 3187075))) (node (node (lf 46731190509587) (lf 963856087936090140) (lf 7231979435594699227144) (lf 46731190509587)) (node (lf 105015642742935) (lf 8855419034664868462636) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 139646433312826) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 1130496974353940492) (lf 3391789) (lf 3391789))) (node (node (lf 14631002258) (lf 1116978477548781596) (lf 6494001599448057430048) (lf 14631002258)) (node (lf 124258908405955) (lf 1026930672914726964) (lf 124258908405955) (lf 124258908405955)) (node (lf 16510673062) (lf 7896161336625625464904) (lf 16510673062) (lf 16510673062)) (node (lf 3391845) (lf 1130491477735243802) (lf 3391845) (lf 3391845))) (node (node (lf 15235113123) (lf 918844280247222312) (lf 882809992917844030) (lf 15235113123)) (node (lf 42336231399437) (lf 954863182198292534) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 8412679184486756958292) (lf 2007251) (lf 2007251)) (node (lf 3892641799) (lf 1130500274633703462) (lf 3892641799) (lf 3892641799)))) (node (node (node (lf 79791760605864921497911300) (lf 774704901304713244) (lf 16845094986) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 864785690750566444) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 954875276826345530) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 1117024657037197418) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856606773254) (lf 8486367050803601473564) (lf 7969714092754625363980) (lf 10256632915856606773254)) (node (lf 3959840795) (lf 1144008871808679980) (lf 3959840795) (lf 3959840795)) (node (lf 1843297) (lf 7896125303430559924288) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 1130485979774369812) (lf 3244351) (lf 3244351))) (node (node (lf 121506572230797) (lf 1116987273641295912) (lf 828759099465662500) (lf 121506572230797)) (node (lf 117111478853827) (lf 963886874261880884) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738601) (lf 9371909869724328706120) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506539) (lf 1130522264061280282) (lf 3506539) (lf 3506539))) (node (node (lf 94569074278532) (lf 1117004865827602472) (lf 12348932200) (lf 94569074278532)) (node (lf 1974473) (lf 8412580088802280210486) (lf 1974473) (lf 1974473)) (node (lf 2023543) (lf 9371981933915436531796) (lf 2023543) (lf 2023543)) (node (lf 116553870114827) (lf 1130507971483648042) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 112711552966797) (lf 819740897712701468) (lf 828747002958528520) (lf 112711552966797)) (node (lf 91882494649641645491159056) (lf 8486367059599694495788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441764553) (lf 981902372551442490) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162391) (lf 1130494775062216712) (lf 3162391) (lf 3162391))) (node (node (lf 14563942551) (lf 7896161312436369653788) (lf 7969687075554907602964) (lf 14563942551)) (node (lf 69823350956091) (lf 1116992771199516724) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 8265105220901695832128) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 1103500665894404116) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 139646432870440) (lf 7969786164642314584102) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1144031961552699444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177901) (lf 9150611991234194735176) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 1103489671583268896) (lf 3506547) (lf 3506547))) (node (node (lf 15436529831) (lf 1035947767908483112) (lf 107759522349124) (lf 15436529831)) (node (lf 14698586323) (lf 9371900852629469298742) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 8486529212276024311894) (lf 17114783959) (lf 17114783959)) (node (lf 1144014369366392839) (lf 1103500667773452336) (lf 1144014369366392839) (lf 1144014369366392839)))))) (node (node (node (node (node (lf 548869) (lf 117653516009483) (lf 138000521347120) (lf 548869)) (node (lf 57727649128487) (lf 1035951066443415592) (lf 7382745158) (lf 57727649128487)) (node (lf 14430134419) (lf 9150548930943806783542) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957162926262) (lf 9150621006130030886998) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 918828892453707908) (lf 954848888547082268) (lf 720650711867850760) (lf 918828892453707908)) (node (lf 16107700401) (lf 7527172396562072010796) (lf 16107700401) (lf 16107700401)) (node (lf 136903762043081) (lf 1080981565829988410) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326231) (lf 138001058430984) (lf 3326231) (lf 3326231))) (node (node (lf 12416458901) (lf 8855392004271011168284) (lf 101165002719252) (lf 12416458901)) (node (lf 96114251527134608856825886) (lf 116553870164020) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603338648727339076) (lf 8265123235300205346880) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391821) (lf 137998642298900) (lf 3391821) (lf 3391821))) (node (node (lf 53328528777233) (lf 1035927976698888232) (lf 101166210433062) (lf 53328528777233)) (node (lf 98531217821732469624815622) (lf 1080983764853276724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929895) (lf 9371981927318366765128) (lf 62129856929895) (lf 62129856929895)) (node (lf 3449251) (lf 1103500666699710496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 918839882200645639) (lf 16845832302) (lf 4630585349)) (node (lf 1409195) (lf 1144050653250650152) (lf 1409195) (lf 1409195)) (node (lf 119311307415701) (lf 9371981917422762115126) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 9372063002007264231514) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 8264961085922410414108) (lf 828759097586614280) (lf 1812127763)) (node (lf 30239992635415) (lf 7896161321232462676012) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1035953265466703930) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 137997836992520) (lf 3309863) (lf 3309863))) (node (node (lf 50029725442067) (lf 1008892085552283676) (lf 7969714100451206758426) (lf 50029725442067)) (node (lf 106115288670369) (lf 1026926274868150324) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 9371972915721065496640) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 1103489670912180246) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 139646432919592) (lf 91266847932454) (lf 2886000675)) (node (lf 12101532535098123517960) (lf 1117019159478976564) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175169712) (lf 9150593979034708475980) (lf 16175169712) (lf 16175169712)) (node (lf 774704900767711243) (lf 134701180829732) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 13221798021) (lf 900805692213231644) (lf 134703328641092) (lf 13221798021)) (node (lf 130304007577741) (lf 819749694074175532) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 918844280247222330) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 1080989262411546724) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046450943836164) (lf 85769020981276) (lf 882780298453483528) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 7822320312737077985344) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 1130507969470382092) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 819749693805658152) (lf 882793492593016864) (lf 15944730714125)) (node (lf 46734412161093) (lf 1144024264971190324) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498665) (lf 954873079279550536) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359079) (lf 1103475377529241626) (lf 3359079) (lf 3359079))) (node (node (lf 29140078370853) (lf 1026930672914726952) (lf 107764488323140) (lf 29140078370853)) (node (lf 14832738501) (lf 1035927976698921014) (lf 14832738501) (lf 14832738501)) (node (lf 2023603) (lf 8265123246295321624660) (lf 2023603) (lf 2023603)) (node (lf 918828887084204043) (lf 137999849930790) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 221195) (lf 7527046286976412385308) (lf 134704670818392) (lf 221195)) (node (lf 7449600047) (lf 1008900880973905964) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 1080976068271767610) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 1103463281693196296) (lf 3260685) (lf 3260685))) (node (node (lf 12282159251) (lf 7822320292945868685340) (lf 882806691430170636) (lf 12282159251)) (node (lf 483381) (lf 864791188308672564) (lf 483381) (lf 483381)) (node (lf 15101305049) (lf 8855355995265201438784) (lf 15101305049) (lf 15101305049)) (node (lf 3178821) (lf 1103472078591655956) (lf 3178821) (lf 3178821))) (node (node (lf 990879889489084564) (lf 109955995041832) (lf 855774096133701668) (lf 990879889489084564)) (node (lf 125907840344261) (lf 116555346772020) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500509225) (lf 9150566955237920948296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309935) (lf 1103472079396962336) (lf 3309935) (lf 3309935))) (node (node (lf 1368103) (lf 1035944469373550632) (lf 104460584534078) (lf 1368103)) (node (lf 16175079625) (lf 7896107283534492270646) (lf 16175079625) (lf 16175079625)) (node (lf 8523800679) (lf 8412697199984778100822) (lf 8523800679) (lf 8523800679)) (node (lf 125351036878855) (lf 1130522265135022122) (lf 125351036878855) (lf 125351036878855))))) (node (node (node (node (lf 548899) (lf 123151745237003) (lf 138001864130628) (lf 548899)) (node (lf 57727112224777) (lf 1080989262411497512) (lf 118754638626904) (lf 57727112224777)) (node (lf 1744981) (lf 9371927874227233570870) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 9372062999808240975958) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 253963) (lf 1026906483658752028) (lf 828752500516749320) (lf 253963)) (node (lf 3959873587) (lf 8265042159511796252716) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 1026940568519524410) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293467) (lf 1130511267736879112) (lf 3293467) (lf 3293467))) (node (node (lf 14564139157) (lf 8265105201110486532124) (lf 720658410730946582) (lf 14564139157)) (node (lf 139650863194294) (lf 125351036928052) (lf 139650863194294) (lf 139650863194294)) (node (lf 1603338648727093284) (lf 8855419045659984740416) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391829) (lf 1130491477466808342) (lf 3391829) (lf 3391829))) (node (node (lf 10625756950164884652048) (lf 105557411708968) (lf 101166210727974) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 1035951066443415604) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574767) (lf 9150666034429723279432) (lf 69826572574767) (lf 69826572574767)) (node (lf 3187075) (lf 137999447556128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 1080976068271767563) (lf 1103500668712976446) (lf 2483200005)) (node (lf 26941055131685) (lf 900814488306352172) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 900825483422728250) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438225983) (lf 9371972933313251541088) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 8855256896282189807644) (lf 855785093397463048) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 9371900847131911159852) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 1144039658134208570) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522857) (lf 1130485979237498892) (lf 3522857) (lf 3522857))) (node (node (lf 85232590831888008332066826) (lf 1026906484061798428) (lf 972878684917268506) (lf 85232590831888008332066826)) (node (lf 106115221553312) (lf 1116998268757737524) (lf 106115221553312) (lf 106115221553312)) (node (lf 108203214782563847118798886) (lf 1116998268758081600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342687) (lf 1103500666028621846) (lf 3342687) (lf 3342687))) (node (node (lf 11476967587) (lf 963875879145439272) (lf 93465468256298) (lf 11476967587)) (node (lf 14564270217) (lf 139646433312820) (lf 14564270217) (lf 14564270217)) (node (lf 811091) (lf 1080976068272013388) (lf 811091) (lf 811091)) (node (lf 85765799510027) (lf 1103500666968145956) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 319495) (lf 981870486713860124) (lf 16845094982) (lf 319495)) (node (lf 1062946280693907596) (lf 8264961094718503436332) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135254427492562) (lf 1008916274136809530) (lf 135254427492562) (lf 135254427492562)) (node (lf 3514795) (lf 9372026978707803340900) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 7379562406379015110684) (lf 74773770584072) (lf 117108525670547)) (node (lf 12953526455) (lf 9371972904725949218860) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 8412616123096857378880) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 137998105133068) (lf 3522869) (lf 3522869))) (node (node (lf 2214830093) (lf 954857684640038952) (lf 6494001601647080685604) (lf 2214830093)) (node (lf 55531042086981) (lf 1008918473160097844) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 8043744296414825070664) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539303) (lf 138001058578458) (lf 3539303) (lf 3539303))) (node (node (lf 55528088969221) (lf 1117002666804314152) (lf 12348883014) (lf 55528088969221)) (node (lf 121509793800333) (lf 1144014369366425654) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1008922871877861460) (lf 1859795) (lf 1859795)) (node (lf 1144008871808172043) (lf 134701315325990) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 80999653353768227677749252) (lf 8264916049926136627228) (lf 16845226078) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 1080958476085575724) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769417) (lf 981901273039798330) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 1103466580228128776) (lf 3244303) (lf 3244303))) (node (node (lf 117659959222418) (lf 8412616103305648078876) (lf 882782499758440460) (lf 117659959222418)) (node (lf 532525) (lf 963870381587218484) (lf 532525) (lf 532525)) (node (lf 6913040483) (lf 8265096213702441074752) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 1103475377126588436) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 119852807651368) (lf 972867686445547556) (lf 2214846491)) (node (lf 125908377247941) (lf 981902372551442484) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 1008916274808094792) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 1103475377931894816) (lf 3441009) (lf 3441009))) (node (node (lf 88859811084653856798556166) (lf 981902372551442472) (lf 972881980096708670) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 900819988146356278) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 9150566962934502342742) (lf 7986798647) (lf 7986798647)) (node (lf 7113965579) (lf 134701583810602) (lf 7113965579) (lf 7113965579))))) (node (node (node (node (lf 1597573) (lf 7114014727) (lf 16845832266) (lf 1597573)) (node (lf 10920940892388331913224) (lf 1080990361923141672) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1531272257522516036) (lf 8486529194683838267446) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 8855446081551400173658) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731789) (lf 1116978477548339228) (lf 6494001586253917896712) (lf 2214731789)) (node (lf 12282388627) (lf 8855337969871575646252) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1117012562409111610) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 137997836697608) (lf 3277089) (lf 3277089))) (node (node (lf 14564139145) (lf 9371909845535072895004) (lf 855766397270605846) (lf 14564139145)) (node (lf 1581121) (lf 136347495383092) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 8486511185782886891584) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359063) (lf 1130494776001740822) (lf 3359063) (lf 3359063))) (node (node (lf 12953329821) (lf 117653516009512) (lf 855775196047982630) (lf 12953329821)) (node (lf 48933166964745) (lf 1144037459110920244) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584177088541573166) (lf 9150539935839179931724) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3383707) (lf 1103475378200330276) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 125351439925259) (lf 138001460822078) (lf 10000343173)) (node (lf 26941055082509) (lf 981879282806980652) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587207) (lf 981890277923356730) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114808566) (lf 1144037459111002208) (lf 17114808566) (lf 17114808566))) (node (node (lf 14161240211) (lf 900805692213379100) (lf 972878683709308936) (lf 14161240211)) (node (lf 105015777091735) (lf 9371909854331165917228) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 1144040757645852730) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 1103472078054785036) (lf 3260715) (lf 3260715))) (node (node (lf 119857237680274) (lf 8855473069064303984668) (lf 6125057710773940551712) (lf 119857237680274)) (node (lf 5033746499) (lf 963880277192015924) (lf 5033746499) (lf 5033746499)) (node (lf 135255434215590) (lf 9372062987713613070400) (lf 135255434215590) (lf 135255434215590)) (node (lf 3490145) (lf 137998776467478) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 105560230330408) (lf 101166881767472) (lf 12013854883)) (node (lf 12175256454401242972170) (lf 864791188308705334) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2023669) (lf 9372062994310682837068) (lf 2023669) (lf 2023669)) (node (lf 94560953106443) (lf 134701181157412) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 40134926016521) (lf 85769020833820) (lf 16845226054) (lf 40134926016521)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 3288719399) (lf 3288719399)) (node (lf 135254427492502) (lf 1080973869248479290) (lf 135254427492502) (lf 135254427492502)) (node (lf 3211529) (lf 9150666050922397696102) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 8043645193033766928412) (lf 7969660049559096819724) (lf 117108525670533)) (node (lf 136352328261814) (lf 9371981911925203976236) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 9150485886046581620800) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473719) (lf 134699570544652) (lf 3473719) (lf 3473719))) (node (node (lf 121506840682651) (lf 1035922479140667432) (lf 7969741127546529169444) (lf 121506840682651)) (node (lf 97926681079912863791333380) (lf 1080976068271767604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 963880278534307912) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391851) (lf 137999044624410) (lf 3391851) (lf 3391851))) (node (node (lf 88255274414894044026257412) (lf 1035940071326973992) (lf 12348883018) (lf 88255274414894044026257412)) (node (lf 1843405) (lf 7896071254737473241142) (lf 1843405) (lf 1843405)) (node (lf 2040053) (lf 9150611997831264501844) (lf 2040053) (lf 2040053)) (node (lf 105557411659787) (lf 1130500274902138922) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 95118293049477) (lf 8855211860285916020764) (lf 7010429355525432049672) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 7896071249239915102252) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900403601495457864) (lf 1080980466318344250) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195157) (lf 1103472077786349576) (lf 3195157) (lf 3195157))) (node (node (lf 14563860629) (lf 9371846795140289593372) (lf 6051225691885624573972) (lf 14563860629)) (node (lf 368669) (lf 1035927976698888244) (lf 368669) (lf 368669)) (node (lf 6913024035) (lf 9150539929242110165056) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 1103489670777962516) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 7113965608) (lf 828759099599880230) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 117654858416180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630361895557480490) (lf 8486529204579442917448) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 138001058627616) (lf 3359091) (lf 3359091))) (node (node (lf 12215181474) (lf 117654858416168) (lf 107759119417412) (lf 12215181474)) (node (lf 6107586627) (lf 9371864823832450269238) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 1008923971389489238) (lf 16712130775) (lf 16712130775)) (node (lf 139646432870411) (lf 1130507971886301232) (lf 139646432870411) (lf 139646432870411))))) (node (node (node (node (lf 106663500726404) (lf 136347495383051) (lf 16845832286) (lf 106663500726404)) (node (lf 90067113590792198824411146) (lf 136347495776296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522401300) (lf 9371972910223507357750) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056411) (lf 9371981937213971415130) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 7527091322972686172188) (lf 7969741112153366380552) (lf 3288604689)) (node (lf 29140480991253) (lf 8486421102795223040044) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885001) (lf 123152416636986) (lf 16711885001) (lf 16711885001)) (node (lf 3227941) (lf 137997836861448) (lf 3227941) (lf 3227941))) (node (node (lf 972878684649324680) (lf 9150566931048665137180) (lf 882787997316579350) (lf 972878684649324680)) (node (lf 4362477601) (lf 954868679756480564) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 9371954901322555981888) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 134702523662358) (lf 3277145) (lf 3277145))) (node (node (lf 123158188531868) (lf 126450682773544) (lf 972868785286086694) (lf 123158188531868)) (node (lf 57729259970569) (lf 1117018059967332404) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317723713640) (lf 9371909871923351961676) (lf 202317723713640) (lf 202317723713640)) (node (lf 3506559) (lf 138001058660388) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074117765) (lf 85765396955164) (lf 1103500669115629636) (lf 11074117765)) (node (lf 97318390292621) (lf 94565113954348) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 105560230330426) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1035953265735155812) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 981870486714007580) (lf 855758700689211400) (lf 46732801122323)) (node (lf 135802505322647) (lf 9150566939844758159404) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 1117024657037197370) (lf 15101305045) (lf 15101305045)) (node (lf 3522861) (lf 1130500272888872972) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 1144000075715657756) (lf 828753601639006240) (lf 1286173)) (node (lf 1613893) (lf 1035937872303685684) (lf 1613893) (lf 1613893)) (node (lf 135255434215590) (lf 8043735289215570313288) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424613) (lf 1103472078994309146) (lf 3424613) (lf 3424613))) (node (node (lf 8338730055520019054755) (lf 954873077803057192) (lf 104465953243198) (lf 8338730055520019054755)) (node (lf 182524098199620) (lf 963870381587251254) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007219) (lf 8486466160781729382484) (lf 2007219) (lf 2007219)) (node (lf 3892641803) (lf 134702523793446) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 9740205152082650513412) (lf 6715389547731715719196) (lf 16442523722) (lf 9740205152082650513412)) (node (lf 4228243499) (lf 900814488306401324) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 981896874993221690) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 1144050653250650218) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 864776897476165660) (lf 828753600296828940) (lf 10256777031044682629126)) (node (lf 34638576115755) (lf 9150666019036560490540) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690018337) (lf 8265060184905422045248) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 1103466581033435156) (lf 3277119) (lf 3277119))) (node (node (lf 88521223348365) (lf 1144008871808172072) (lf 7969786163542802956324) (lf 88521223348365)) (node (lf 125907571876035) (lf 981901273039798324) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139051561) (lf 8265123239698251857992) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539307) (lf 137999044821018) (lf 3539307) (lf 3539307))) (node (node (lf 125355869642914) (lf 963886874261880872) (lf 882809985267433534) (lf 125355869642914)) (node (lf 1974497) (lf 8486367065097252634678) (lf 1974497) (lf 1974497)) (node (lf 8523817079) (lf 1080980466318524500) (lf 8523817079) (lf 8523817079)) (node (lf 117653515960331) (lf 1103489672254357546) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 94568470126724) (lf 85765799706652) (lf 6051252706886319079432) (lf 94568470126724)) (node (lf 132504104607917) (lf 864785693569187884) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762043093) (lf 1008923970718318650) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 1103475376321282056) (lf 3211543) (lf 3211543))) (node (node (lf 12416376969) (lf 8265096193911231774748) (lf 7969714097152671875092) (lf 12416376969)) (node (lf 69823350956087) (lf 1144014369366392884) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 8412679173491640680512) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 134700107284500) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 100059450884136) (lf 792724800862027814) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 1008926169741606964) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676941) (lf 9371972920119112007752) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 1130511269347491872) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663461) (lf 119853881704488) (lf 6979928134) (lf 26940786663461)) (node (lf 14295916739) (lf 8043744286519220420662) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 1026938369899003990) (lf 17114783927) (lf 17114783927)) (node (lf 105557411708939) (lf 1130522265537675312) (lf 105557411708939) (lf 105557411708939)))))))
set_option maxRecDepth 524288 in
private def p36882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd497052e988860392973c2b503ed4b9600a92e38c424b74126861d06220c5415a832f032e01fa970cf9f1fea082c743529d8c3a086c4d38591133d4a6630e895912be16444ab408f8c42023c94c8ad5253a093496ec1b504554b463768690a54b187419082b5061d2b5694c8fb91faa2b54101907295ab4a647dc8fd50346013c047822d0c3a4a94045809115aa3e449609007062a0c44966c2a5062e492a952d2991f723f540d1804f259a023c30e92a5200e08fc7f8806904ba4b4418a82a520d207b296cc66f01254b4604792cd254a401c11f92990b9217340df92c11f22026c753803525a11926324868301b94b4630e85cd0b9617242e0831506220c8491c82c9067a039c00f52a5a5323ee47ea81a3011e08b43108269049a08ac00c8ab51eca019c94d809f1f224acc813529b84ae013c30e8093157619bc18b8645061e1a8c15281ec8cef19dc3505299a59a023c121900725b23a9c9529299040a4a6c7ea5299a59a4b447c892db1eca4a9415292d91d4e012c0478243200e09047f8825525ba18f433e86a1157e3f5415e8f3925324b7e0bb80dca5bb4b340478243200e4b64753809d04823fc412a822d0c3a1b0413b831706214b6e0aa92baa54b4b447c8861d254a0c3a96cd2d11f22044481352d78b9217040d692d58a6a07e2925c277249607b2969c78f0d414b460c192cd011e090c30e831506220b3c197529d8c3a4a7418852cf8f221a22966c61d0622023c94e92cb8c424b2612792c784a64b160d7822a8ddb1e3c37652c38f2219b2960c61d257f0c94188408f811e409a95ec09f25614aee30f8138811f1874959808f200e4ae61908310a56f18f432a8058a56718741918310811f089c7f8808f045e3ee41198ed9007e3e44959813f00fd4ace12a80690c3a0c5418882b5062e4acc7ea52b5807e188c0ee807f0032042c55a8166a567027c56a804f2563063434892af8c7a19ac04952ad81ba0164955c67d0cef1e3c32a46538f2219da047d2a7204e0c84803808f0ca618740ef8fb903fe3f54954c2b506294a9e30e8310a54b0c8c81352a38f2e1dda94ec321204d4a6605080a725391ed632586a6811f187404783108eaf1e6410ec7930ead023e813831712b225241138ff1043a1ed43db808f06460c847c89007013e2aea834c6a70126192c33946c38c3e2af2047cad51f22023c7b281771e72078481341df83be00540f241e18c3a0adc191830e811f2b547c8808f0116194c941861f027204f40a9813f02aa004c00c80a11e0e3b64014806f0cc6199432086450d8619e483481e11f720734062506995aa3e44048808b0c3a0c4418b832504ee401a56ac61f02de05c47b28abd1e712afe0d381ec957b02c409e4abb84ee2a8e04986c10f1e19aa54bc03d00fd194e3298a938c3a0c524a8c1ad03ed194e32985c10b720b4c30a47718f3a1684326c64d0ee11cc62ef86332452182a329c95108b6188430f861d0b9216e417c85170a2a2a8c55f8a93152e0ea45468a9b152a418c2ef83b50c662a1c3ca83e50ca62a3c3988aa1899e1382549d0730b7218842e485150b82152429a8a92952f187c54b8ad9157a0d9c94c8aa09527187c5498ad115760d9c94c8a9e957f011c95190730732415a551c5c90b72188428a90730b822a8c54c895d0aa62b5494d85369547187c55149518c4217242e085b920d2254455f85170a2a184c839804715320e84951d2391d4d4a8600b801d03b94a7e01d9238a53b2ad47b24abf8c42187c2e485c10b7214543098aa386ce2b6c55f8aa325330ed48314951a532254255ac61f0279254694d90690b9617242e08f3920e614dc22a8951087a41ba4a8cab50aa22542915c5df24554a6e15a9026a5330adc81352978c0a0b3c0758295058d4a56237856124b94a4e2ed8365098a10aa328c6510db106de0db81b90ba94a462eb84930c254a3e38a860f0c9f193c3c5528d81d60b22945c5e10a9e182a944c5df0c694a1e3c186c98f261b22942c5ed07021112941ca6905ce28ea940c5df0c1d49fe0d9801ea4fb138c1f687350e22106293dc5eb0c6949e63cb86d0a4ef138438787930e6549d60698166a4e7176c1fd8481098e034c216527185da28ea937c3ef083149b625d862aa407118c1c09202a4d721c417a8a3aa4d317dc2459264a4cf0a340f582ac8ef71dec2da47118f0e1c42391c7970e4549962eb8612a4c7111438687178f2e1c5a930c5c90b7648d292fc6310b3e1e543cb876aa4bb182c92dc4e124b31e143c38734a4af176428a86290855495622f925387da105a928c01300360dda927ccb30aa2268a926c27924971a843c786c0a493187431552478de649163b28682836706c40d985d4a487170c2e784528c3317d430c52418b0618aa30dc5d70c3548fe2eb85f30c2d48f630e8cbc88af17042298c8488a3115c2e28450a4773a5c2538e9ea4730eac03152378b9616f491ac4c90c5548ce306850924631e0c39ec7930e7948be260862aa45b0ed4257522b8c1a18cc914c781244f1e5c3ca5225a44a37442308df8a44b11942358dc0a447159c2378610a4431794307521f91c20b9417888c891c323841758c40a43b0ffc200801ea437133490cc3f50951485e90b846508ce333290bccc908de33f2600d21717ce11bc600521788ca119c5f5521583d6084a909c3810745) (ReplayFast.packedGroup 6 0x187c649923d0b960b543ca8cbaa6e311ac63a52898c3a0c841874795a6d21e043cb879525124dbe26b84cf190a115c2428c9e8db31b649b6c2e715f14da62ef860c8db30b949b386d91526402a36cc61d062a1b647a9936d1fee0c9c30f813d0272188c00c801301564da40ee536d8c3e09a4196936b832e04e26fbc4df087a114c2758df6a6d3090c0b641e183c23ef236cc2e50db24d9e1738b2a9ed31e4c39246d985ce4d9c9b48bad0bd60a3c9aa86d9055a3da410382031f3e3e8c1908f9a9ed34d9c9b48bad0b72170481b8f690c291b6630f8b850bd6188c36c86e50f4218d417584d7099e224c5bb8b910336120c27553698bd60a3c9aa85c90b820b9c9b4860d0f021e5c36882ad03ce07ac29b8ba2a6d316e42e486210aba145c5cd53678c3a4d961738baea6c7138c92c860e8f0b1e1c3c253619ea61b0c792535fa5824b2a9aecf2126b71b0c7a753598f261c3a9abc48509d54d564d082e712ed4d2e30f923d192632ec64f8ca91962133c2a1906ca6930c5c9a5934924794d4e30e8a6d15ba0bf453f5351a69630fa9a7cf451ea617342e08f0b059a0aa49a58bc8a69b0c847a7534b8c3a4d2c17d83011a614d2e30e8c2b05fa2f829a4c2ff17914d1e0cd832ca68b17a42688634a68702ac09e53418a8648ca99fc61f0156056409d529b8f2e1e5494441e983d24a6a99ecf490ade3d620f4c269152e07a47e0820720454cee91d8e70825704ac26c8f5ea673110c0539328a5ef095412b8fbaa5d301347f48fe125ee05fc974531d89ae3cca95ac20b1f294ace0558ab4a5372524173894483d309a40f481e09dcb0b9c4304eb584223d8a755ceb51dca3aac0a08eb09dcb052c0a18ee09d6b3b9479e81471d6939e630e8e789fdb0bac5394f698c3a0b54169830e9cf30c54167831083d339e408881e91cf23da43618ee9011e089c320c6410ade3e3e7c281711e593da608880ff0c913ba653682e7147d39e60f4808f03ce17242e092b32646192455a80190026077473c8f688c933ae4785816f1e1d19067b8816f02e23d243618f1a83d3023c12b804f044e4c8c0f48fed040a190408881071cda3a047348069034e028c06e86830eca1adc94d931d044119067f68207040a089c7c786490c823a02324cfed03fe081c7c781e92646095c027822702164ad47cc8f131dd201a4051864925354ad6113933900d2019495a8ebca67300e4311810b1fda081c7c781e92646095c027861f256a07740b6801902764a6c3b286831e6e4bae06e80a701463b8294dc04f253319c40494f8f813e3e3a7f6c08f03ce17242e08f6883d34a6c04781e70b9217040f48f698a7e4a620f4c61d054a0c3c1918317044e07fc10381e91ed23fb412b804f00d24bac2c4932d84424c9e04992c30d654bae0348257009e4baa94ec78f0d613da604c931f013e3ad495a8f68a53718745398c2985ce2912322d32718523af2320c04f011e096c03480930cda190435981a7265a088231ec04f04b6024c33786450d4619ac31e86c10c3a069c97e8abf2536147c152929d061e288418b858d04f94cde113822b045a068494d5335834e14ac0f953338efe1a8a998c0dd1e354cbe04e80991cc94c7604e931d265b15bc74b4e7983fe081473c5327846e08cc7cc53238c3a0adc18a531b8d2a19663bf86589edb013c102931a83c3023c12d8a970c3a4c9c99693230d860adc0f08f45061e3db418b816f01fe03d473e8eed009605049585323952e4cb49938f17264605fc7e6532d80ce01a47a292a91f754c9e04f93271ed94c8e54b8f17009a023c12d80930cde19143409323009a037c7e684431f8d4cae09f818ca653013404992f301c94c9e04e81111cf94c8e05080a726454c96293852b20a54c8e55a8f44a6431494728531f813e027473a531d844e027c04e8f7102223a0275cc17102ee3cf2614c22f1d71308630e8c2b18521634610531b8046016298cc61d0b9a170495982c906294c5e7e4852b2095198e3c8866295472a8c13c52a38b6a4a8c39d5315807e01fa989c7910d654bc697886a2a623066c197524d9f923a5c97e809d24994c3e335878f0cc14c3601a807ea617162449c53098c3a32dc2c48cb0a60f03cc0b353058c4600d401b816a8c972b5c2c48ad2800f1a84353863d0c96195437a800700b94c0e3bf86f0a6031a9c39686f4a5ff068411552fd834e07ba97dc33708860e2a954cab51feb00641154f73a5b63dca54bca972596089c9548ff51fb54bde05080a7156a3d227fad2a90c3a3fd419783109feb3fd40478a97255218741888315054a0af497b8ec2a5f3016400180dca5d74bac04952f79e424bdc0bb80a7009a02641308069012619bc322868101ca407c2219012a5ef3d3c0cb92ba9feb3fd4954c61d25514b5e96b8092a5eb1dfc3404d2d8c3a34d469685911a514bce34092f18efe19ba96bc6490ce12a5e96b8a96a5db17242e08534a5d719cc13d86c58c961b12003c00707094b562e485c125a94b960288f2aa5c3019c0348f48952f4b7404786210c3a17342e5824d25ca0c4418a8317056a0af419792db25c22a5c05c92eb1fb63c847fa8f4f04c205dc97652ef8b2228f2976c0670b9617240268abb013a3a1c01a8083003e0f2c19e52eb9fea4bac7cf4a9782be2a5a975c22f1fb54b8e3c7867ca5c3187418a82b525c6)) (q (ReplayFast.packedGroup 6 0x97c9d052a5a54a407a9dbc025041601629dad3a704b23f7295bd2b70cd54ece9d9826504ce3f0a9d9cfd504c640e29d8c2db19314ebe30f861d1fba3f8c31784a71c3d41a683481ee8ef31e4c3bc85b492ff0bf44bf53ad8efe1a049bf4c0f8c3e187460782fb05fe32625ecc61f0c3a2f646898301186d40161049004a757012c100802500b14ea67f893891f714e9e12f82551fed4e962b7905c9ddb00840118ebb267e3bb29d1c04b004e0e7c02d53a184ce3fc297cc31d04f94ab602592f90e5a1a9c0f6800b000a4ab297cc04b0cba1a1497c52f1a5e207c2607c61f0c3a303c17e8bc0a73f1d9436f539d814e05dc03482e1055204b49bf939ba5ea1a2a9ccd349187d4b0e0088093258618fa7cdcf9b258a3f5a9c4c1af27114e4e0bc806727254e5e0d7824e8def1b8c37b5395847e089a9c9c305025a1b84396868ea7230b9c45b530fa61e024a9c7c03f048206bc0ee538d8cda024a9c5c13f028648f47615389847a08a29c3d31b03194b9e0d692e6a70b0b9c655538380960254037805b27031964332537f814e03729bec2e1043d4dee5a382e718b54de61fa84cd09554ace2668e2e956b2ad400c86c30b9a170496092b2a6ef0fbc20b537580d2087a9a9c2ed16053e6622b827b1f324db49a980531d720b3c9b3d36726e70bb41728b12a6df4da410986ad0f114dae5d582e719714d9e9b38c3ea6a71b0c2e685c125b64d7c959d2d505993e66959827b08ae014c9b5936f1d720b3c73c82271f323e8c9a9828104623e6a9b8cab5015605b29b7c27b25664dac113935508ae187c09c92db1f3e065c9b78fa326a619141408f9aa6df4b0415a8f9b040a3e529b5c27b26d607749b6c01915694dae30f801302794d761738cbca56709ec22b805326ba4acc75c82cf25d74bac589535da6aa4d740e3936585d22c4a9aec27b03824b6c55a8019263a3ba29a7c2e714d94c76310931584560942975c2e516554ace22b827b00a63ae41678f5d85ce0bb461f4ee185ca34c275cc6c32566046236dc7930db53ad6025809b02e2063406e92f50d2919f63b286b684f709ec770867d1d7239c233ed3550cfa3ad47a54eb982163d3a33ec27b1dc219f4086810501e63d7479e8f0b1ebe37de31185c10b9637da33ece710cfa09ec770810f1e9d19f67ae93150cfa3d8a334c6b90e5a19a2358c243050119f6025827b1dc2115c1529355041e08247a78f411e8a010c0d682b9056a07747858f53020e08b4121823d1d723cf47588f4925c2026c010825f00b619543c7867d0d623b7606e800b044109ee22b82a526aa02ec7a782cf04f603ec08881151e1639c47ae804d00463b747a9817d25d619f43c786551d6a3d2c140931500b6025475882431e82083c7b1531587423d8a76ec2b525823b7213dcf4f08ae3cf413d81730c920adc7a9427b84f63d2c31180bb02ce3d3c22b82cf262a3aac91e8f41054a4d747a9934f05723c2c96e8281009a4bac7a492e1045a1a0c12f81a50eca4c729a7c4571e9e0b3c9aa8f45269e080407f8e70a6bb09ec7a586230176059c7a78457059e4c54755923d1e820a9415a82b71e8a3c2c140804f03464bac116823f0d063d24970876504ba4c7635b8220a62b237c17288c684f7188c05d816704f634be4498cf385ce231a13dcf3d0c4602ec22b8f4f059e4d542dc85cb04f610b4679831d1ea60ad47a28d0d840e3d8a679ccf3165509ee05d8eab1e7a027c22b8f4f05a60b3c15293550c3e187408181171e161924738804d25d6008c10582050cfa3d047a2878f007e0ad40d686550d221b047a981dd00b6096418e822d04f634346988d2f0326177c267929499e70304679523d84864c52794d2c11e953b767a282051e951ab63b986ac8e4b17042e5845901fa113a387c013006a1b660b6813a88af115c9b684570db2187418093648da30414085832a88af115c7af8457247a1b643178f6488af187c09c92b30e1e1b0c5e4923d0bd6188c2dc85cb08ae10b4368937319751b4630f8c93247a11fc98e8c8488af1b0c3878edd0db24d249a882f926aa188c63a845726ba2c4c0cb82d5065a05b465d86d108b611b420a811b18aa0eac79446d19e62045c73682011e26090c1798a6c88af31d43618b130e1e2f2491e85eb0db24d249a8828d05624d7436882d50f2e32ec3c084570c1d1c3e5e4923d0bd6187c64986d926924d4417c85cb01b61c3c9b582d519764dc495d937318ea0fbc22b860f0f061e4c392936f09554dce91e861f1926188c2dc85cb085a49cc22d8c850c1e0fd426b87831ed212aa9b8c6d926924d4417c870f17924dac9b88b1305524d5431185b90b963d14770816712a2231c0fb8f411d56030400a81cd18ea32a4040836f08614dc616a8cbb0c4616e430f85cb032e067408a8139193e10b49b88f5ca6d7187c7a7936b06551c3e36c934926a2187c3878cbb05aa4d0c7a7470f9792036c91e85eb0e1e115c9b98c7488af116c2e5846108ad1c3e05d861f1926183c3c187930e1e4dcc9378c74a6e7034c58982f5118d193e32787148f2b496427146d9a6aa1b6454993611ea6187c06d92b31dea04f400981390c4616e42e58795206210b463a841520524dcc64f81992472046a9b9c5b90b8211ac3098cba8f2b187c80580db192648f43ca8c9f099e40ca3cac49d09360b5c65d8c550ace) (q (ReplayFast.packedGroup 6 0x387c0d08589045208b455153d9a5e2019c02593b301263fe49ec86df1f754f662e085c90a7e4bc4033804b2766024c33687910dfe3fe49ec90138456404c11353d99fe24dfc29593aea027068411693d89ff30c6409590131f373fe454b8fbd200e187c2e485c10a5614fc70d89fd04023e6c2b78ffaa0270c648098ff8a76f18bc2d3861f0c3a388c2e485c11c4a161c29b8e1ea0270c647fb817900ce012c8038267012619b43c886ff02564edc96e8fd720264dfa0f0c20503c14f66033804b012619bc3bf86a30256081455d81ed054a303a9dbc5c10b9214fc30f861d1fee3ef48039001265318bc2958e1ea5ef1bdc1c1524b8c3e18747128e210b223872809cff70b2a401a7d9d3b31f662b52795c22b044e0684116924a8c934bdc12e8fbc8633404c18c81790c924b049784319a0264b7430e831926520c5415282bd00ce012c7f0905704c2024c337877f0d023caa994c31920264b74095904f9fc21a8682b902b209e165630f861d05c218bc64c43198d42404c30e8315057a0a9496e812b011e4ca418c85c10b9611642ca53298d42404c30e8315057a4b74095806700963c6c1308f2d01264f5c9db866c8b2b019c30f861d014e110c6f58df10b2a4ca2350d01325ba019c02586a12786024c33687910dfe404c96e937e8d43404c96e812b00ce012c9e180930cda1e4437f86a11fba3b4e81c93d720591a86033804b012619b43c886b30d1204ac35082e11da51a86095861f0c3a4ec4350537f8256019c8378fe927ae4172795d37f1e554f5e19b93b886330c647f452ff8c3e187497f53d58c3e187464c8c8d09a231f29c5c44301bd4bfe6f583890b2237c2769c1310266002c76952f182f205ec8195013a5fe4b049ea92ff0c3a0c4419092f1202509f613e8fe89eef1874188832125823dda978d2ff011e187418883211f82187497f8315054a0c4419083172582019c02582650a56024c978866b04021e3c7bb8f9f0d224e2c0c652f1a5e2024a9eac17b02de3e2a991c25d157d4bfe97f903302f64bfc7e18067009640b481593b320720cdc29580930cde1dfc3788385073240da97fd3b31f5204ac30f85c90b82187429f92ff1f9a3f5431793231c3d4bfe0bc80670096024c337877f0d4604ac30f861d27aa14ac6488e1f05c20c043178fe925fe07ca9eac17900ce012c049866d0f221acc344812b0d420b840d38ed302614f2637793b78f221bfa9d8c62f27613ea6095861f0c3a413c7e390570c5e32641708fe127123ea41008a02a7533eec9ca8ebaa6133f542949072a55b3b1c9ca8fdc9e6f3cdc2948fcd08863c5a79bd06d08863cda512c09325e6037a324c1250c3a05bc3248f7b057a0c5250eca17143a164451252a5a61232ca7d9c25b04ca3ef27cacff1272a3b62769c2f7043d1b7e335878f0caa012c11581af276e3e52353c04b0a56080483446a18cd61e3c32a8ff125ba3f549d593a88c7b081415492ac876709641318fbc863341bc1d9826100ce012c0d383190a5618f483446738b2232e231ec205200104ae36f906f0b92170482e812b0136027404a8f8b20023b4c9609033272a3fa42b782e1209e14d48368525196108967e6906f0b921704827853f0a5632c2095c6df20de4174112903304fa3fa42b7812b07673f349528a9682571b7c837827d1fd2019c092861d063240041028a210c7a04ac4d043198c3a4f5c188427d80ce012c30e92dd044e3f341158315062208b413281a1035e0a9418b8fb3040207b435386a10e5a1e3c33986c1012609dc0b7900125823e2a112c6df20de019c025817904ce024c33687910d121acc13e92dd1fd215bc17093c9044a002c096427d8dbe41bc03381790096099c049866d0f221acc7e6827d1fd215bc17081a7044909f636f8fcd20de019c0bc804b04ce024c1d99001040a09f42ce906c84fb099c049866b0f1e1b0418c827c876719b43c8863f0cd61e3c33086df00ce012c9ca822704563b4c11681a100424adc03783b3024e0042991c5251fa107860f08fc0a073023c81c52e98d02187418a82a525d23c6c9918fdaa093012c7ea9057200e412410280270726017295bc02100e51b7e2539063256e3f8c130817b00ce012c36f8093013602747c28ffb258240b417093c18c5e412c30e92ed20c2149465b46df894e418c95b8fe304c205ec025861d0cde1dfc34086a30dbe40b418a8311054a4f6c9ea8fc88dbf19cc39687670ce21d9436f904b20c609840bd82e10c5e0c1c9e0831727be3fec18e93d91f094f7e8259063050e166c2cc852520c14f7683185c90b8218749ee52b7894e4adc04e80951ff64e5476753dd8a7e4c5c65b53db80962afc102901706423fea9ecc0fb202d4ade253906302f6019c02592dd04563f240d782651f5a024c1008025256d4f5e190901ea7ab0af49bf93c69d7f027404a8ebea7a74f4c049530fa61e01ba9e9c66f0cb201729e8d06f08863ce29e7c5cb0b82116430f90331e4a40e422193c51bd54f362e585c108b2187c30e8fdd1e363fa47f884430c5e37c29e0d06320ba18bc9e053cb9e563f8481580a705c204ca9e4c2e10ade0bdc11153c79e66129c79653c3a7424f0a9e2c56f20594f0e7ee826120714f062e585c108b2187c30e8c991916129c2218f2ca77f3e649ded33d1ec94eee7678ed9094e4ee62b783b8a743) (ReplayFast.packedGroup 6 0x4f400980190d860784039800b1f32023c75f825725b64b2c0f481dd0c8919063b2867a84af095c00586411f3109e60f0825701160244039800b009618747a28f4b040a1b7c113822b045a0c4418a81a12599095e03982570c3a0c5415a831125ba1b7c95d82790c7b065c19742798dbe01cc02992c11d71095e03985cd0b82095c13c86c31d7a09f69538a9306420b2213cc09d013601cc0058f291e79095e039861f0b9a170430e827906220c5418b82a504ae1b0c95d813d26320b2409f801901420c84115864917b1095e039861d0622002c7a28257269a3d2a13cc2790c3e04f40508019257604fc3618073009618741888315263208ac18b82a517b201a4049866b0cde1e3c3bf86910d02063406e8f0e84f307840058f4b1e8a08140058f5900d601cc99b86de83c301cc00585cd0b821874188831506424d6c164407380e640b400580731f3207847e192dd043f3f740f8c56f20710786005807326c207840bf903283c307840398ff700163d4c30f813d01563bd475e8f6d0caa1e3c335825700d6012c049407380163e6403992dd0dbe1b0c54b827d209601cc96e86df0c3e04f405581e11d7a002c7cc8ebf274209f4025806b0126002c7cc92dd03e215bc7f041f18cd61e3c32a804b1e0e008c02c821120e501ce005812b03c209f49d98a251d7a1b0c039863d1ff501ce9d981e104fa289436185cd0b820b3410f8227045a01ac30f813d01424aec09f8ebd0d86012c049866b0cde1e3c3bf86610caa1a04551872500e63bb40378ebb00b2090495a407380d6012c049866f0efe1a8c335878f0d821984116800b1f32081413c8abb0b0e303c83481f1076a00140d182a900e63c4c1208eae8e4b012c78e87251f79087e30f813d01421b0c75a821e944b002c7ab427d83c2002c7cc827d25ba1b7c3618ebd152e4e8436f861f027a0284361800b1f32012c512806b012619bc3bf868113fe3b4c2b793d101bd3b4e025938b1fd127fe4ff8f38944b012c7f18f2d20ba01a42218a249d7f3fec7eb856f200d09f6005812b03c24ecc75f861f027a028400c86c31d7a08ac13e4ebf8b82172429f800b1eca3d14295800b1e96081430e8f5f0c5e286a31ecfc90c7a3cb275ec09b013a3dcc75f46a7a74e4ed47eb41e180163e643539039278a1a9c0f0421f80963ce47f88fd502fa0aa455186830eca1a9410f8abe9d6b187c09e80a10d86002c7cc804b00d615bc7dd8f1b0552037434187650ce2024c04d80951ee24b6c75e46a78d4e3ac696e86df0c3e04f400c92d497b33c6c75a8f708dbf002c9df46a780163e6430f86a720ae3d5c09e801904563f842b7904a8d4f002c09593b31f32187c2e685c10d4e1b0c09e82cd00320284115827d0136025435086df0ade3e1496d8ece8d4317042e4853f1fd21acc35046a780163e647b28f451eb24cf40359389272a08ac7a08eb103420254353427d80163e64025827d00d2024c337877f0d022a8c2b78fc90e4a3cb2551c04b1e721c947ea427d809609f47dd8f1b00d60aa404992f326612a5e0be8f391e5a27fe2b78f1a8e4b0aa406e46df9f224b6c76c46b39fe214ac7dd46a18c3a3fc47dd8f1b0d1318bc1548c2686331bb432a41e18016187c7a981e11fb909f6005861f1eb23f8c0f0cff5027904ae0be81811e661b0c7af400b8256002c04e81e11f360784005809b1eed07860f0812b0c3e09f481c902d0ade27fc033812b0016078413e9039205640b49eb87010efe1bc404d93cf066e40cc7bd804b00ae0e0c07e843b206109f609581e10c3e0b84649827d0b2a4e9213ec12b0016187c04d8f9120de2664005812b0c3e015c626872507b64f52117cfc32072187c2e485c10a7e40ac2958e1a843f082483941e18256002c04e861f0c3a087c7fb90071fae400496e862f1f7a0784501421f8256002c04a809b1f2a4ab410f92dd1ee23fa4317904f279a3fa430f861d0e4a03f46f8843b1fcd087e005809527523e54095861f0b92170430e853f1f5214ac70f821f0c5e0e64836421f8c3e187470d8e1f1ac616241ee924a83c3002c04e900482670c7461b4131981e2f62005c31902563fe4005808f152e3ecc09881e10096014c30f861d1332280c4ff8591043615bc2c4924c8263002c18c8a971f66023c033804b0262024c0bd827c826318740058315054a0c4418b8ff906322a5c7d9866f0efe4ba436f804b040a3caa005c12b0d424b748278aa325e2019c0258ff906321a8496e93b5012619b43c886ff02563b4c55192f100ce012c7fc83190d424b749da80930cda1e4437f86b30d1204ac17081330262003400580a5027e087c1168233045e187c09582e10c3a3264033937f277618bc03f8f0700863ee2551c6a125ba04ac82786a125ba3f747f892f100ce012c7fc8319276a024c33687910dfe04ac30f861d27624dfa350caa3202604ac3505013954640ac18c812b0c42404c7ea93b71f99404e97893b320262a8c7f05013a0263fe2551d2f100ce012c9d980930cde1dfc351866d0f221acc344866b0f1e19547fc8aa320920b847e19039040a14ac97e50498b82172429f83190256019c30f861d1926326409981311922002c052813f0b22087c7839049045a08cc022807f1db12a8e2e085c90a7e4ecc9788ff90256019c025861f0c3a4f647e18fdd207208142958e1b20d2)))) (q (q (ReplayFast.packedGroup 6 0x87c11281970b2a48e428a83d30a6e19cc0f18279263a3eb48318ecf262e08d452941318c8a04c22cac5951e4108960058e86843f04440f2c00b1d2e3a042b78ea682670224099902d00163a2c311861f03ca4e541158019027605b4085900a83cb049436185cd0b820b3410f84568267022436185cd0b820b340998309024a115c311861f00c607949ca822b003204ec0b686d1021604c414383e30d11079604486c30b9a170416693b303ca0cac099830900c6049422b86c3050e0f8c1124309806e1922112c279202d079609985b90b9a17242e086210216045c0f281bf0c9248e428a861305ae0c5c184827f04491926311861f0e1d089609284570d8617242e59239067a007c09580a10ce619247e48f2d05520892324c67313fe15bc32482248ce71a847f0430982660c5c2e485cd03ca06fc36181e1024a115c2e586a3006a48e419e801f014219cc7e48f2d05520c22339c1e113fe1a3c184c17d0b92170429b80dd0d061a043b2877f0d4a1b7418486731faa3fc47dc907304062afa339c5890ce51a8e310825105050796099810b0b7217243108039247214540f24279826227fc1da868f04f10796311861f03c6079400c82430db11a3e1548fbb0ade3f52344d017076a3c842ca82788c8b0ed413c459585523f0213cc27917a508be30982d6844b17242e0853b0b9611640f080dd0d021dfc36e83050436294c526894714a23cdc2a3905283e3073491941e1809a013c78b4133824a115c0058e971d4e15bc9548e80811307c496e822f0266402c0998bd9011104ce04482250266044407c85cd0b820b1c0f081308267022411281330d45089634781f0826702240f885cd0b8204cc34780f902220b1c81382250c8a405a112c1f101121a3c088901703e2022496e81330d1e17342e082250c421a24128803501f2044416381f70342065c04083bb0b291a2634482808d1f4b740058a931d4d089608882248d130c9c2e685c101f20b1c97681fc8b2b0224088825f02f207c496e92e1032e4c34116937d0d721cb4347870300e64f2c19b83b684af00741be42258b9a17044a880f9058d04ce0f8808900164b7474081111fb502260f892dd011204cc8168fdd207215bc81c8ff70b92170431085a7206e14d4815859d264104ce044832d03e24b740998ffb1f0a3f8c18e86b2826707c4044832d04ae04cc170822525ba16e42e485c10c4248e403183af0a6a14542ca466d835a078a2cac5c10b72184c1708623144a13ac9a58ebf0ade0c747c84257865a4b747f892dd1fae3dc418e8fe90c3e18742538724844b188c30f8621006e00d4982803b1d560f4c45f88c7076a22e2099d2dd0265088e22a8525087e27d46fe855d1c0d02260f892dd25c2002c30f85c10b964bc40448e8b205a3f747bd9033094e40e49e1856f106a40ac9eb87010dfe1dfc3c886f10cda024c04b8ec7279e00d40318101071a40c4227843b25fd02260f892dd011241747f182e12782418a044d2f103e24b7497093a104ae0a04143822d0b2a0894044868920de3fa42b782e10c8a088c15282b90d6a4eb47994689a5ba16542e085cb094e04c415c868905c20f7c22c93d48b2b407c2538fdb0b2a409a112d2dd27424bc4970822520de3fa42b782e1102e4c9c1114225a5ba4e8497892e1094e04c415282b90d12165479c933904491a2696e93cd209d095e2e485c106560b3c29a81fc83e307c412b8f4f0016044473841f183e2095c7a98f4507663d2c79e809f1eb201ac0b9804f012619ac3c786c11a1a4be47b2859d1ec5095e12b868915452f6600581111d152a8e12b81f1065a3dec81c8ff70b92170431085a70a6e40dc2ce831f1a592a5e01c806284f3187413c82fd17ed191617086448ce72a5c180867325492a5e611859118412a4e0058e812676165474f4a258c3e30dc61f84a70ade41ba359c2e10d651c963178d128dbf188496382268d67187c61b861d188a188c82e84d7099e30d49ab8c388d47044419441338016187c7408e831cea4cec17081328d13002c33dce8b0222402a322c56f273109ee027939c84f3187c5e48bc1076a2eea0f8c1f11eca3d147a985cd0b92170430e853f1eae14ac13c82cd1e160aa4613862f1ebd09e60f8800b1ce203fc7a741f183e2086412b92ad27123e8c0158fc3009e40e481680670456068481583370a5609e479280a7002218fc3c886ef25f640ca13cc00b1d1607c413c822a84af17342e086a3059a172429f861d04ae3f247969063262e1a2482e425783e208ac33d85c10b961a8c22c85cd059a005413d864500c60f6c16d825684f717042e4853f0c3e09ec7ea8fc71f9a3f442538525181509ee2e585c108b2187c13d8c0b17fe4c949e8905684f7129c837932504f51a8e0f8822b04f219ee2e085c90a7e002c30f861d1cfa3a9c749933b26523a7a13cc0190b9a17042e580ff058a09e4077464985523f52322c4a7278e0aa47e6427b85b62f1a12bc61f17824f547e682a91e6507c60f8822fa77a09ea0f8c1f104ad0896253904e83e307c4816905d20c60b8431793dc83e307c4819906f05c215bc11241f18b82172429f84a7209e19140f8822e8c8b187c17085952612324213cc101089d095e7a48ff10b9217047f086b31fd214fc9d741e1a02e01ce253901e80173ac430f8279027a0064115861f04f2) (ReplayFast.packedGroup 6 0x19aa38dc5fd0c6d1c5632c80588e1f1aec27042cb87de0d1c20b42c38586171c165470ba6020e1235bc6b7273e0c12384c04f20d1001e02880068e0f01a49be470380d64ee2380c05126691bfe032938283cb05c40f246fd80ca4ada005c00b26751bee02181dc8de3002c91d405d8096017202cc04b00b1017e025805e80b7012c02d412d80ce04b20f6c04f03d908860348220825f019c097438780a20e1a1c2c051070901be032806e870701441c1438b80a20e2a1c4c051071107ce02781f283df013c0f740e5809a039206fc04d01bd038602680e081c7013407140dd809a03721dbc06b076d01c6032807080eb019403a43b980d60ee2098c5d702611bae3c3877a8dd31e1c3a546e58f0e1c6a36ac7870da91b8e3c3873e8dc31e4c38346bd8f261af2321c77f0c851b663bf87508d3f1dfc34f46798efe19e2368c78f0ec11b3e3c786fc8d831b9436746bf8dca1afa357c6e50d5d1aee39c87368d731ce439546b38e721c52353c7390e151a963b9875a8d471dcc3a646a18ee61c2234ec7730df51a6e3b987408c8f1e5c32341ab8f2e06aa34bc7970ea91a3e3cb87468d1b1b8c3a946898dc61cba341c6e30e411a0637186ea8cfb1cb43b3467b8eca1c7a33ac7650d2d18fe3c8863e8ce71e4437446718f221a722dac77d0b69191e3bb85b483571a6c0d540118c8e0042321c643002118fe31f80108327026c02581928cdf013c991466b814e013496f4649a6924d42322c5f5252118662eb86188a2f176428b463b8c3a18ea31bc61d0c6d18e630e8638885b176c21644b38c3e12ca25ac61f096912c630f84b08a2b176428a451d8bb2147228cc5d90a31146e2ec851a8867176c219442f8bb610ba215c5db085510c62ed84308c2b175c30a46178bae185a309c5f524c916e60058ea68b2b002c74d445780163a5a1d9c00b1d1d0d6e0058e82863b002c7404309801639f2154c00b1ce909f60058e6884f3002c732422f801639c210fc00b1d1507860058ea283274e1c02c41338b060932098c4870bee184a095c67d0d19026639686e080e702242e685c100e61b0c13e407381121874039831481271344558407381124b0417c86230b7217342e0861d01260b24188812b01324e54113816904fe03cc75581010c2e34bc09880731e9d04c630f861d12422474427891f0b12158c9154099825602242e085cd01260b2496081310132188c0b480f31d5634ba098c0890b82173416492c10c4604c4983930c8263022401a92c10c4617342e485cb048603cc03181bf02ce039c00f808106b60cf204cc089012602647ed412b8126089204cc56f15a9024e044861d257102260c990170112064c805408981121b0c0c985cd0b820b1c13c8089024a17342e086c303260b1c22b8133065208bc10f861f027a028495d92db00d6188c2dc86210b9607842ca83b302620f4c08983ab0256185c22981991e42037434187650ce2024c15480991d850aa68008fff087a3004603422f832608bc1124259803207da117c0890612064c361861f027a02ac322419382660224005819302223a5c745821f80d64aec0a9813f25b61b0c0058e831cda4cbc7328e6904b201340be8029261e002c1168233044e3a020c9c00b043e064c74581172062022409293611ef604cc7fb809f205a01ac0058e8b061205c402692dd0d4e018c91c838d205240ac0498335087e4bdc33a41938266022400581931d2e3fec7c2810b013e0c7408b905b0d863cb477d80a3009a3e147c792bb027e063434a877f0d02037c21e905c832704cc10f92dd0d4e02241178117011204cc96e86a7045e064c0be804d0612187c09e80a100c60e34154864901be1a0c3b286f324723dfc7c18335070519267c4843d1f150aa604492bb027e04cc96e86a7032605f4026806b0552027c18e92b08553022409992dd0d863ffc75f8df72001064e035813325ba1a9c04486c325ca064a117c6c300163a0c98f8e6d1cea05f418e800b0d8639b4026806b257604fc958421f81121b0c092800b043e4d8474583090216045c2dc86230b9610b48188ef51f86002c74585c90b8248e48149037205614ec22a84150a5210fc6df421f81121b0c2e685c1059a04cc196800b0c4616e42e5821f1d2e3f247fd8f851e5a0c2408582a9063a3bec08b842d20b62f5420a92392079087e04481330d8617342e082cd065a087c08b85b9045d064e3618f0f1e3a05cc04f831d012619ac3c7869103263cc426f8f32843f01ac1d986c303c2002c30f8e7d1d064c7c7368e75055205f418e80930cd619bc3c7877f0d221a040f28e6901564cac09d41e581460372099c1330112187c0f2813d00322ad40fb41e5826602240f2902d2016002c74592dd1fba3dec09293610d86045c8189039206615bc6fb41e582664b7404486c3024a17342e08621043e0cac163828108ae25440fb825103ca005499f864580c60ebc08e421f8266022410f8279a6da07da0f2c13325ba079210fc089043e0c2403182cf07ba0a1a11ac01b06f9087e152813325ba0224361800b1d2e39d47368e8100d605cc026825f1d4e15bc74f862f059e0a04143822d0b36165c3b187690efe1b8c34086bb1db904ce044861f027a0064115808902661b0c2e685c1059a002c33d861f027a004c00c92bb25b6049422b86c30c4616e42e485c10c42)) (q (ReplayFast.packedGroup 6 0x415e246842aa0a718a4127504f897e11ec75f504b860248aa824c1c9207b13c428450398ac6183281bc5590a1140ce1da84a8a06311fc2fb9264a05b13c410d902b876a15da814c62902d1407e06d82aea02f300412850138f1a1832803c5e5200d402e0ce84eaa00f0abc307878d8ca21e32802c4cf09554006010805b27021bf27ffc19706553fee2fb86169ff317dc24586169fef051c86e4ff5836a07e27f8c39f041e14144e34fe9a7464aac06e4fe793ca274c1a489be9fc706ec0de85d49fc306b40fc438b866e0e2c9e483b89fbb0c9c14043898a560e227edc06b255d3f5e11f80829fab179c3194fd1864a0c327e6c55b0aaa360a7e4c5490a9e150c6bd4fc7a5361e027dec4f124653eee2aa850f1f7348c43064fad89e214327d4ce710ae53e8e2d086838c9a1e22159c6830cbd0aae15585ad05651cfe018873e8b2f15bc2cb412d82ee04b49cd80de9f3714941c24f8983f200540314f7b816203ba7bbc6b90f3e1ca435285890ae216a43184f59899201f40b64f4b9e963d644bd8559173d3d662b1855512e53d2e5d889790aba2e727a2c5f30bf23d2c17582e71eb23ddc7a28f4911193dde17382eb05ca3e244404f598be617e47a582e505d60b9c1748f770bee17d42ee85b70b823d645948b2111022b9c51684d106024d143cf86bb1f3618ac2be85811ef53e6e2638fad163d3d6617482e705d60b547cd8f5910b93e6e16a82e505d60b9c7bb8f491122222443e8301268a1e743268f9b062a0ca27cdc26904fe22547dc883e9eef2cc47a488989e9717e42f98f9b1f460bd47bb8f4b1e9223327d1c5f30bf23e6c7a28b191e962c327a2c2d5033a3d127bbcf9b0bf217cc17a8f491f2223027a7c19d1e9d3d2e7bb82f51f360b542fa8f4b0bf217dc2f98f49117a134444d884303fa07ac8c54f779f360b542fa8f4b0bf217dc2f985dd161213447bb8fa310fe0bdc5158315065209fc7dd8b150ed616347d44fbb84d209fc58a89631f7316347d9c54d0b413e8e268819706560be49a2879f0d763ee27bbc5f7161213447cd82d50bea3d2c2fc85f30bba16dc2e0862b1eee28ac17b8f5910fd3e6e2fa8f4b0bf217dc2f985dd0b6e17047cd8fa305de0bc41768a2b10fe2c2457282ff1f662c3426893450f3e1aec7bb862b1f73131c7d68b069f673e8c17682f11f0a21fa7bbc57d0b022c547bb8b0e9f4717cc7cd8b011f663e8c61c4fb385e6297417a88b50bee30d42fa8f4b0bba16dc2e084d11f7218c43cf86bb1f6618ac2be858118823ddc61d4fb98b2230fa7d9c4c718663eb622e84e09f473e8c5804fa9a44e18c27d1c2f51f0a22d27cdcc4505da2c627cccb1905e629ca7cac2f314cd3e4616a8f8a9f1f0b5424b861a9f17127430d4f89964a3e1624e8f8389863dfe0cc84ea9ef72cb45938f778b1a150492f4f7391760bc46194f718306138a7b6c4ef0a113d961f6845d08313d8e297868f0e753d5e1f68f569ebf1aec3cf4f59832e3d127abc45d268a1064388c7110f353d3e24e8f4e9ea7065c7a7c4c309d53d2e2fc85f316220bd417688c5187a3d260cb82d51e8b0c541954f41897e10aa79ec5f90c293ce620184b49e6f02ac09a4f338b1218ca798c5c10c553cb62e785149e570ff49494f2987fa10aa792c2d50c2d3c862e292649e3b141c37187589e37187c315437f9d620f0a1bac375002e0dfa78bc64d0b453c4e26784e29e1f12e41fe842c9e174d6439e85070b5e105a783c3ed26b2105a77dc5d90c553bd61fe84309ddb1b843994edd81d6181422c4ed98c0a0b1a769c3691d9f0fec2174ec786d210ca761c5cf0a2e1454023833906ed3afe1fd842c9d7b0dbc28d4ebb8c0a03ac1634eb98b1215d275ac4fb0a293ac634b87049d5f4d64755c4d11d4f1ccc2704ea38c0a03ac24084529d3f0da492b4e9b89fa007a256c4cf09593a5e3c1860e9d2713f427d801e9d1f11ac20c80bb02da060c2724e8b87fa12c2743c0d308593a0e13f832c902b043c0b347eb8fd60b9c40a4e818d421ca273ec06b00ca0f0273ac06b00d237f2738c7850eb139b69bc8e698e4e39963c2860e9bfb13c42bb4df7851e0c041714dbf87de12ba697c01303b90afe0c682bf00dd34b602080809a1b010c0f14c21870a0c6402e40e5809a110c97d924701c9303e014804d012e302c0f292e30cc1302e0a5806e980317640f14bd9898605b256ac02707260e1418c805a957f00d40404ab5880612c2558c0b102692a8e2c183d295271da41414a25896e12c24ffc0ab02a604d2334c25d034e19a2273c4e70c55247e010814300e1247626288358bb618aa3cbc2010cdd1e4e263862a8f2317fc31b478f848e1cb23c3c325050119de1f784a883db068c9d5867703d91dfe2fe86388efb016c3bdd38100e11dde33a818c8b4b1694315477384c24b623b4c57b0c5505e6170817902591d9e23e83fb25251d9619983828ec702a40774761808e0dda3adc18f00e20afe331869285770afc15d85d48eab01bc3a9c0c50cf219923a8d31b031d1d3601080588e9700740f147478366078a008d24500211d062eb862a8e7f105406346418c82004239cc2490c551cde262862a8e5f19dc337472d879a020a395c3670afe498428a471580de1c5433247258796020a334c06f0cd208820b0c1610c550cee19d83390ba91c8602c871fa556) (q (ReplayFast.packedGroup 6 0x20ac2c182f30f9112be25785750d7215ec17987cc8d7315d434bc2f30f8d15d62be8583105d12be17984af0b0620b473a84f10eb21b8c1e187c0895f1f2c73a84f10eb21b8c3db83c3839a40da171c3c30fe20b8c2ba87db0b0612ba2bac5750fd201ac03283c10e0a1a5c73a87ee895f1f0c13787ba878718a4033806b00ca15ec2bc87ef0fb61fa473a875d0d4e1ae41e1833f06920d3c3ec87dd1f661f9435f87e3095e486c1f587df0ebf11f421546bf8c521fbc2bc87e91cea1d74353806b00ca15ec3ed83c306921f641a787dd067e1d643c283fd0856116c249847d0fe64e6c3ef42e380ca01a417187f10afa15e43e187ef0fd239d43af86bf047607243dd47758d4e1dd27d9c06700d60cfc1a787dd091a501c21542e38fde3ecc17187ea9f67501410e876d0f76161c7d9540787d60ff425787e285c750143ac86e305c61fcc3dd94070f8616042c187e90fb613c42ac850706920d3c3ec86450fb9501673a87e90aeb1604a0387c285c71eec033806b00d25024a02857528161f442f290390f061b6c3f785890b0e15dc3fb87eb0b6217ec31c82f905c61f4a2bac06b00d215d43f7540ba80a01ac03492f70fee3ae43f754058eb21e142b19405207217943e854098f76158c3eb87ef28121d643c2903926d2177431b87f6a81339d43f4858105de1f0aa03c2e90fa550163ac878526d24bdc3fb540389121142a00c54703923db29ffc73d0d55032620a80c8a7fb006400981e2a7f70c9c0cf53f9835a07ea9fbce710c1d4fd62d186830c21001e955805a800b001400341f3834e07ca7b9c04301b1234e7b982e505d6234a224c46107da112286cc2f505ee290a7fbd0d91fee449a9f9c4bf08594fc62f685e30bd2396a9f1c55727c54fbe2ab854b0ac2390a9f6d3eb1b0e161c6c653eb8b1a16246c053e98c064f9e27c85349a87350c2a485631391350e4e7854d1b0923be59e8d43018223ba9f2d3e31afa158c4e353e38aca158450853e1869e0d2c4de53df8a82155c2aa8d849f9335f47e48d768e2b008438a53dd90ce21c41a78868a7b70ff425a53d98a02007a9ebcb9f27ab0b9c6564715812a1c529e8c3110f220c329e7d3cf27a221740e68870a7a3071c0e4888ea79f20f442981d1107d4f3626190cc858314e429a82c10c0203ba9e5c58d0c661e6c36a86e9055a16c42974f6389de3db42c68f62a78f019c053817725854c5e2f084ef262e18329e2d3610c194f0e264816ca763052c9d853c1898a10c29dfc5bd0b6e11629dec15501014eee2bf85d9098249223adc0290eb54ee601493b782960afe04b82bea7330fbc9cc50d98296050486c53b582fe110c06f53b3884a18aa9d8c23700dd47d61a5845f23e94ebe1cf903aa75b0bb40c640718296025c03841478c0a0b32063c029028e031a33cc6790d151d6e0a5875aa7570ef403853a98b9e10c2796c4c506de3cb421853a78d06167a3a8c75100b14e963c486108c9f193c30853a1844a18aa1e3c3c706ed4e762e985c708b14e6e2f1860ea733193c20b53958b2a18aa863c3950736431a9bfc68326d147de9bf91f5074247da9bfc39d26fd47ee1c98399072e47ea0f6c20103d94e2e7e39368a70f433c1c790caa19b15f431550c9a19243329c1c07308ad4326864839121a54dfe1cf9200a6734ce43c144838bee120c932537d8c164d863238780a6b71b2c3568214a15b13e428b453da15a428229cc53d0b8614e29a8c4c51d7d4d362ef8630a6971e5430843b7866e0eda610c4b90c550016007800518414d262f98614a50b15e428a435786ae19cc32b521189de141a903c3ed2509481613f832ea34b1604924517b8bf20b4430a5153851a469256ac33315a9427684e9153041645ea855c1ff040242aa8d2c4ef1eda17bc95151a38be649928cdd2052346466c29291a4a40b48449028527240d4846294852b24214cf631a933b8e1e1e7a856c1ff21594ce69ac841ea66f12f43155335840a08048ae53318b021472936c4f90a751cde2bd873683df160c9364007800e07ba997c4bd02d94cae199838f07054ca60d1826503dd4c9e263842aa64b02940a3812ea64706dc0fb41f384ba07ca55ac4bb15694c861768b14a63f0bb457d53198e364c6298ec16926862f6291dc47b209e13ac078923aa633178c2f293191a020b9464347298d4a1ca298cd2f718094c5e3c1873d0a0d4c3e2fd8636a613178430553078c0a1752980c3ff06f14bfe2fc9264a527124c94952fd8b620a8a97dc34b25f313c428352f78bfe0c2c31c52f38692156c28352878aaa4bcc34d85090b5216c4306928705454bce3658789054616b430652f187fa13a425a89ff1e1d3dde2678f770b5e16ac3abc5710eae18c27bbc4cf1eee4b32974c5df0c154b961a58f0aa5c318a40b48167007a020a96fc4f90a294b5635387429e3b13c478e8570a59b133c25452c78b0e13cc2b852c18b0601f412752b986be0db400f4235802608d295bc4911e1d021e0208086a56b09a42d052b1a132460c956c39323094aa6371876ea54f07ac8c652a581760a8a94dc4970c2d49860ce832aa4af0724287524d8bea1852925c2990ba948ee1fd92398bfa114a87dc5cf0a2d43de0ce832ea0e7489c319506f8b6a41b63598416a0d315e43155063876a486a82ec48908a5416e87d81ff21ed3c5e81c8f170f11) (ReplayFast.packedGroup 6 0x14faaaec55b1351556e1798a7c8a7f07d429f555989ae37ca86cd0d9112d21e617a8878aaaf07244be5555a462182aaa9c57925bd55462ef85e11b59553e30085d4aa9b071c502554b892a10b2aa4c4b907fa551e0238043086155161798aacaa87496c9744fb99f724be2aa0d06d25f14bee1a592fb20db41b43a1551187de540e1f68dee90c7218ca81951090c70bb417a886290e30bd443854d9a9b2182aa9fc2f305ea21d2a9ec19702d954ee023837aaa6354c459255398b22179c3184e97851a1de474b5537869e3c2aa9ac1c9246554ce1778a42aa630bbc51c4a85aa620bb41798a84aa6329141778b30aa5f16dc2dd8534aa5b28cc17b8886a9f353e43a1552b839a257aa94c01503ed549e17b887caa4b0bbc58e547f8bea51faa91c4d10c61548617b888eaa3f1a3c3c0534189de17849a0551d851a17bc323551b88d62e3a74dc51d0a2e0dc474d551989a21382a8bcadb05e62eb2a8ac2ed111d29ee1798a7aa9ff53fc59855138ab64bea977d2ef1489218e1798862aa2321741778880aa1f1264932550daa0e221a43cc2f310f1542e230846b1be5542627985910ae1540e1789502aa0f0bcc4344a7585da0bcc53a487185e621c2a82c2f7147d540e17b8a2caa0300fc04054ff8b222ca2a7ec2ed111953ee17a8b24a9f31acc20f54339e1650ca484cb6b05ea2422a7bc2ed11b953d644282f1163953ce0e68f6ca9e30b3c19454ef85ea2402a76c1cd108949f6268927ca9d70d3c92954e98c0214d2a73c461121d53961f793c4a9c7537ca70c2f505ce1ebaa6fc7ab05d61f4aa6ec0f108a1536e30e85fd0ba953663c18f692435535e17388caa9ab159c2a78a0aa9a7180429f51fba3f60bd49c854d185d6220aa67c4d7095153362aa855b1685522e471948aa997133494a4de789a2379a953d4cb254d39962ef8e6493ff27fc27554cb85da0b9c61754c985ce3102a63c19b23ed3a9e7b48ea6a98b0fbc03e94c388d63a3c30854c185ca2c42a5fcb0d05ca2c92a5ec2e718f152ee1738c3898870b9c6214c4585ce3112a5cc2ed296f0b9c61b54b585ce3262a59cb0b05ca2c8aa58c2e7192552be0cb832ca95b1d643c29038a95715942cf54a9851a0a8aa53c2ed19e1500e0759402a94b13243a054a38bd60bfc3194e8f89921e0c3c593590d763a3aa50c2eb1115527e300844ea78b13cc2f093c4a8f71acc3a141bd837a06bc28b53f796be51ec5b352cd8bc24fdc9634e698bbe11ac73492cca93b22441788b28a87750ec3cd549b88d611b46b753098a924c226b8c46b08da35c2a4cc5610c15525e1b392dea92b0cfc28a5493816204daa48c33f25bd523e2d98418a91b0cfc28d48e385ea0bb4471548b912e0bc4597548985ea250249ec2f51279521e3c1860ca8f751ec5b654738f061842a20d4732881509e27c9426a90b0bd449c5483843a52063b6859ea8ff0b5430a547d8bce1634318547b96d2302c5b0547985ea24d2a3bc4f1078551d63e385a103fe14ba024c061009137666ec8dde890f17dc243844ea84f17d429a540fa81e509a6ecc58d1bb151ce17a82ed11c951c62c485911b0551be2c485911bb536e626784d11b7151b62c48591174934f6232846f1a794b361f792cca8d7101c2ea54698be618daa33c0e908b137d626b8df4a8cb3c2c3c1538b899e4e2aa31c04703c5518617a88daa8bf127c932545d89e207c62ae81f0a8b70b5c08c5459802e078aa2bd28f083d5156235841ea8a707349435451a8a20b9c1768c32a8a32c1c1728b1ea89f139492c8610a89b0b9458c4ddd8b0e3772a25cfc70c1d14b61c0852c8aef1bac3ac8576a89313442715447869649529f5d413262d3c6e25d8f1a9b134fac6c454458d66178c3c5860a8e6316243985443912a0bc4596544191320bc4598543f86e250f60ed851aa8771e149b454398dd61d627eac58d1fa950de17a82ed11b150d617a88c0a8671e0c97454318bbe48caa17c7830c155026a089408a85b0bac440542b823a0eb408c4e719ce23ae2a14cb2705e2223aa13c89305e22caaa12c2e71911508e58a82eb1129508605580d89ab711a4235845d1ab55076a0e941f85ea0b9c460541d961a0bac446541ba82e506617382f51175505e44382eb160d50565d285911765504e17a8cf2a8230bb417a82e71169503e17682f511bd50362ef85e515fd502e58782eb111d5026a0292f0a80f11ac22e8b7aa80b0bc4172887ea7630b5c80c531d88d211ac5a2531796260bac44952f191020bac58052a796360b9458151fb91060bac581475181361d428fbc4c32639032601880c89ec715047b150578a864c5a81bc09f27611d6e04b875aa02f189480b4fcd8aa24a9a7d9c09b031d03960bf80e48893178c22440c7814a031a7bbd1fb23ed302e2c48f76906f12fc978482f8a863f32416c485201504b6053812c905700a4605470784be1c1a380c2610e011bfe01086fe8fcb12fc82b4071805201c23e6c2d525351f1e2a08f6c8f830bfc93d41e5809a079237ec0950df91ede01a80628ebb0b547fc46e389e615da002c52b00091afe1fe86b981a610c2353c2ed05ce1ffa257c2e3095e0b9c40c469784d20cb22bac7cb0b0220da257c2e705e612bc2c087c4895f0b9c257806b00ca01a42ba85770eba1a9c1e0457589e22042257c4af0b0215fc34b44af895e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce46b94ce99a6e33a46a6569199ee0bb46ad568fa97a2daab46ccd919d60d1c67c528d8c0a4a32b45c0eb05855a2685b871521d54e6676e84a0a5170bf417f8bbe9a8311ac5de4cf79a82335c67b84691a3935066a0846d08d6333269bcd931bca11a471e4ce988da11ac6ba4c45988a33a2689cd371a56336467c8d1327324a2a6e3cb8909ae2dea688cdbb09ae371a621d177266a429a19dc29906752cbe59782ed05ca2c5a597cc43165d2f56619830117a9311668884cf1a3930366228b3097eb30345fa8bfb17e25784609568789861d02b42c0ad015e1752b23c5df2c8d5a0e263842d2d0304540b65669acd245dc10490a6acff1324551567d827a0592b0cc5f92c3159ee25e84b099d333a46888cf72bc2335ab3cc2e7194559de1738c66aceb2c9458d8b23163a2c7c26795e0ace70bf44b156718bc238226e9c60d26d2374ab37c2e7197d59b617389a4acd70b9c4c75669840e084484c566795ce0c04580543ba8764d32b32c2ed19d9598e261862aacc32de42338b42acbf49cc5be565d998e119c676565b96364bce27892f2acb3177c2f18e0cacaf2ec42ab8b44acab13c42b856538a8a395ab28c55b0aba15544e64ded87de0fb46f649ef87da27baacec5e51f712a06ace8a80ac9f16247d192e89a770d3c69d563d817658f2b26c49d0c25592e3cd94a28a5b161c29654818e7a52027d6cfad26ed59261798b5aac8f17a42f58c06aa1f17d4a8747c7a5461f1a69dc34b1a7559161a4855f24ad34e61a7834b1a71590e1f783f51b855906263842cac7f11946de563d80da05b29c9c267014a4e4ab1dc6010baa4f6627f93d8ac73135c559558f8aaa50ecac7553589e254d2a25c5df28954e969d285089ccb4d14732879a954f11942358aa69cdb11947365637867e560a4afc97d05e6257aa9ac55d2a6958d61798b6cac670a342f586eaaa9f101427f954eac630fbc74b53a58d364e92918d2310c2158be2a1855d140d29361798a4c9d2f179474b562d8c1648c6918903c8b6b17c414685b4a0e71d1435792149f5b51ec7d6476ba0e61daab15c2f3172d533e1da94ceaa63124c59d407980f24f0a53cca792a61555e2639556ac530a342f886eaac4f04940b3562587f20a4c3bc5623959e0bcc5d055578f9a1714b08552baa560bccaab552baa562912b10c45d29d555c62649570ac3f0b547ff561d89de1de2b0dc2f315a558661698614ab3b0bb4ace4a8195022cb2b0bc4cf09a237b2b0acd272c270bb45d04093899e024ab08c0d3092e10b22b9c4f10ae5583ea36960d8b0e2ea2b05c2ed1a492a061798a80ac134ffc10b560789e617bc2c3960583d614bab01c0f501f6059ab00c3652b051ca63948570abff007420655fd883a51ec97c55fb967a0bb4667447f88fe468a938c3b5077d29ee9388a7b164d578e17695e2abf30d2c599527185de49c2afbd47b0a1d57d61a79540abe7145402381dcabe3127c8d14e6d8bc639b2a56c5e1295a4b1aaf7c40529b557b62a4858d279557ae13785a0abd31624abe55e78ca61bba9fbcb4916be2d9c1da93f6abcb11a47579254abc70bbc51755e1868e11a4aefd27726ed577616a9348abb7127cac555d989a251f2aebc04102d5575695c8514aba71624a5155d186da146240ac1151029573e1a39254ab9b55ec3419308aaeb13e4a744641824a55d2148c293052219040624643834a190c35a9374ab970afc1e255c989f21462157c28d055d571e2bc90acab8b15e428e55bf87de0ed423483472b7d570e01495c182ea0afaadfc417077e56f63508712ab77496c3074e819d020efaadcc08302d5051e0758146ab6f0fbc91655b58b12167aad9c015003a0ddaad8c3471b0d39a61da8e68a00b0fbc8024d739ae6153c2a889be9f533ea43064d739a8a159c4f34a7594ea35ca9b0c5e109e64d8498455af8bd618caaa2d54516d535366ea846f1a994f2e137957ca63b17ac9e5464f8b1248aa20dc64f083537ee14685e5055935066a08cee9ba717845d44d7394660bbc58f4d5b9ab62d145ca846916d5356e6ad931d08de2cd26adcb3b08da2d826a0c46f198d34f66a08d5b1a7a56ba6a0cd411bf635ca6a0cdbb1ba6119c6a04dfb88c211b46a84d739ae6117c6fd55af9b86118c6a555ad8bbe17942f08c26ab57125c8d155a988ca2cda753d379099a3a9aa92d5251461569e27985870ae556962f285e315dd568e51a82ef16415686ad08b8b099a2df2ad0c4d1099e2dbaacfc96505de2512aceca4105de2cb2acdd59b0ac2158c4b3559b92f2159c5a155998ac615445d25597975615845a0559587f6536aac9c3b52b1141a62ec9068ab2315fc28a558f8b124d32ac6c2f315bd302e1da8c0aab170b5430d553f898e54faac4c4cd1d4e486aac3d3a725d15616268846526764d32ac1c4c701a61254219558181a654f2abfc5c508424992abecfa326d155ee2c685490b3d525e2bf9496aaf315fc1b78514aaef06cc0ee4a7985e60bb453c54cf87ea533aa9fc4972a7d55d60c181668c33127c30c527d88ba49f2ab9c57f246930ae2ef85e5185554fe0698432aa0b54fca8255718af61d02a82d5051125379e2678de6aadf0bfc9a2556d83a207344a9556b981a344417f8e26aad3180c28085d4aacf07440e6895caacb135c2678dfaaac70bdc44c5561898e1ae2aafc5cf0b8a) (ReplayFast.packedGroup 6 0x3ddc8644d1181da0b22622c0e705912fd627d83630a291ae6b52851c8b4b0bf45814595a59e195a119c19b17b102c605896bf2245051e1fe8401027902c68919643016234440ec814703b6131c35c40b18b2a08cc89181470af2590c263836306e20dcc90e801f019e05ac0589683062207e416145958466051c16b96b7044a131c834437189fa076428b41bd837a08aa19cd35f0111051e0a38579215a14e40ddd3e912a1051e0dd83e52c86448c0dd837103b215e4a3981bb0992590c119912306e23f8454b85d9028e128469e85950b49051e2648147044a16920ddd6430af2448c0dd92c884f755946dc956a837717648c08a971fc24e0c2d281bb224615e42ec91811fc22a5c9c1966304663b0c1169643027e12f46c98c4504f65abc68e427b85ae0c3c5fa83388377448cb21827b06e206ec26485790bb237bc54b84c9094234f49ca4eb5989a280e1738b3886e313242bc85d91a220dc40319315003218ac30f9371044a041cb4941bbac8608cc13d81bb0bb215e47f08a9709924e840a3c1470ba6280a0ddc4c9224608ccb2185790bb209446888ff506e2018c98a81bb028e4e826f7c1992269051e0a382d684f7590c891827b0af243940ec85d90456093c54b8fe11bdd280e16b860501d61154087968084f7448c1169643027e130c13d8a03094234f487590e5152e42dcb4486ff0ace4762501c27b0466130c25e9123045a590c09f9181140659d454b8fe10af23b0cb57830f1d6a0ce619c91c0a303448cb2190e58af24c54857c4fd06393ad61768d1385ca0bfc5724339a1ca460485782090e2909ee11984bd09860ce450185791d6a09ea501cce9266a1e0c30786112aa2178450195b11ae509ee8919643067234440ec81db0466130c25e85792cea344c2508d3d28e608f454b8fe104f65ac400f54738456093a689c2332c86448c19c8d1105ae344c9424d37adc6356a689c5d11fc2051e18881469a2315e4128851b09fa08aa19cc233098612f419f833919d24cd450194728673344c19f823305ae130c25e91232c8615e42ef9671003a0ce498a85a7047a2a5c7f096af094234f4940878326b209ecb4d80bb1a6e107c688427b898612f409f815701f60b94176831104f656845865671a246590cb7253f1a7e259c2b73d16f21a608048d04d138466130c25e8cf72cea344ab72c57906ee00540ed93149a23344490656e385ce5acab70c2e514555976b2e846108da3322b6fc96708de25c21adc063023507a61ad81e904f15b761738c6aa8d71804a3556db85ce30d2b6cc2fb15fd5b5e16b84a123b15b562b3854f14354c1e2019306a247448cb6556b78076018a8d8c2f9245527166b9846b08da35b42a889c4a24708cc140431d8af2145a119d643224615e42638197236107a611381e904660c728d8c5d9226b4dc43155123ac8615e42ec96b7224618ac89a827f259544d60cb9134845306bc114513582d205b49b686faa247065cb6a427ba3da448c8cf913504f646c2af9c5d1036257cab6ad6d504fe0cb490282cf06295b5626496b70af25b5406881dd003a13f41bb8514adab12f4b5b964302ca04f4697c0191a5d5b4e0238514ad6f590c2bc85d92d6e18ac0cb9371a6e205a2b5bc1972da55aceb598c4f08da31c2b59c46b2d6d379617996b298530ba46144d939bca364c71e56d3ac86132425e85790a2e147427d925106ee0114b3e56d197120b9c64b56cf8146037ab66c27f04a5364e72f8d931b6e56fc71356cb8af2169ab64c0412d495b1e13f822b04995b162298d3cacf309fc2d35335a6b259e4173933516da2d1c1a38b5aacf331ec64c8c5b059631aaab5d6791729303660682ed28991ae690e86b89827172c31546bf898e1afa5facc452ad60bfc60984cf17e95b0e1a383c4ad63032cb5856a983f24a32b50c5d9266d5a361768b0cac87590c01f96a92d4215e40ee84fd0a29344eb468d12ad5315e4b549643ad42571299bc61f266d540e205967a9b97590ca818dca9a3b0bb468e5675acea0b9c6198c2f187230dc61f95bf18615afe2bc90ad03b25afab60c603155a1752b5fc53927d207dab5ec2fd17715aee65184d119115aae011805a93a3361c2a889d093770ba44d2498d931a269c17d89baa66b2db49bb8b8a92ff5aac4bf89809887310c847933522a15ae658f82e718655ade2378c48ad5b2d841738c70ad435a843924ac7951e11ac5444aad852a5ab2392c0410e49113654c8ac708d22ab2225c44d08961752b5aca6305ce28cab59c2e714cd5ac616b96a381ce046a560c4032cf52ade5648ac1099a2ada621d6a318855abe3029399089d5ab614b801ead570bfc180898ead4315e4b5096a98486169ab53c5ab082d52eea5d8b249bdf4e0c3154db989a237ba688cdb91a215a961bb84fb0a2d5a86020807d2d412f865f0859117bd53fea7f8b2aad47082c0ff9098ad4315e42ec85170b9213ec3c98376ad3f0b5c8ec569da17646dc102918cad37059408d80e7027959ae263921d003e033c2164dc79b8e0b941768962abc30b9c4d34dc7acd6259268ecb59172a2dac5c48b451b8e5782622cc451a395a6662c969785ce2d12b4ac54f12cd280e5018a271b26154c72d4a039a2635ccb4a93771406154470f56958d661e2c1768b97168e488c4be5693827a05aa99cc97b1a9b0bb44dc4d378c1e)) (q (ReplayFast.packedGroup 6 0x48c08d80eb059e1dd417688d48eeb02ec22d80c902460b3c08d80eb1b7a175c3ba8d0388d60bb468147758176116c0648123059e046c0758dbd082a27e4150862702da01b4ba087750796410a3bac5d90bae5d5c4f98e031b3633fc2368d5307ce380413985a30eea0f12babd2d505da337296ac3c525aa143abaacdbd0182116c05d80c90236048c313973b1ef6580c45157538c4e13aaba8c24303bd36f622d80bb0192046c09197512ea636f42ed82e7177936f62ed80eb1b795d4e2ed8b5d01d62bb2ba8c45b0b6e176c2de9751089e2d72ba8c45b0176032415281230236189c2db85db0b7a0bd42278f7b2c0623f26dec2cf2cc90e1e04d805a819327e40648415253e410a064c0c913f20e1c07f9020870f0e1c22d85b70b7a11521c3c5d90bb6277c6de81cd16b903264fc8f8d1f6a27e422d85b70b7a2a5c1c6902101fe3cd405192c90cfe1a1c33986530dee4a7c821905108aa0ccc0648386ae9f1bb438e574d839228caba5c5d90bb637344f181cd16c10c6618c96eaa5474a8c28340718cc601c23adc1750eb55d2618c805eae7f0f2c69649338bb2175cb9f8932ae8f13bca8e574582fa5b3aba1cb712e830bb467e49158bae2452b9ec5d92e7a2dca6e1c5d70bb6352c5a280c111e924565bd85d70bb6370c060891498233044717573f8bb2176c480846b12455cf6060891093f317642eb973b06b25cf44fd89f308da11ac2aa89c113e20f9c4fc573dae7a175ca128b7aae7b1764236846b0ac615746f98d5307ce38021acc5d70bb60d646e14cb592ce03044234ba7974e0b9c65a573b88b65ce62db85bd089d0d662ec85db1b7a15744ef40c98bae176c20a803106660d640648dc313be13bc2f081f0adc700c4b714dbb8bb6243c5b880c11b7523562ed8ced1642030446a56058bde58127d4c4f30b0e15247d457378b0e167a352c2690d491e4e2ed8792ae6b3c2ca1757338b02145ab4dc4c506de10aa3c6c3010bca15448b0878d26d150ce1a3855b286545fe25d84b0a2c307acb4d452d8a9614b229ed1610a7a424a8b0d17f040a08048b0517fa2b2082c8bf507b809641eab98ca3d1622086c5d1507b809a014483d572f8096027412a9298ae5b06b46864c218bb6187c610534d899e4d3292ec5e3099a4972b95c49108651e76263879cae5300d4041572794d228ac0e689489d470fec7515725aa2611b4aaa5723808a10aa931d25307da498a819c3f520655c862f29038ae3f15fc28e571d898e10c23afc3fb0ebd5c5e313816697bf34ac61e830117bd0d5e0138335077a0d5c02ec09500b945768ae9165236e07fc8c6515da2ba08341019176a2bb45741039150a1ff131421950fd8692141a86bd0d721fa050c87f5713ae2e5c4c5088a230a822862b8dca1112f607444ae5719838e07245cf46838d06168ab8bd7172e32283c2a48a0a94a35c6c57a81c714a15c6e0e681c914515c662a18555142d5c5e2a8855d0ac63902b8ac0392aed5c4eb898e4d0a9a390ab89c5470ab2395ab88c55f1c995c2e012970aae1f009402d40df814e037a9c8d391110520d625f8834ae1b05c4b40570b84160162131c263255d5c2621f8472870b0cdc1c257078042016ab82c4bf092213aa05ac0b501dd4ca60099328ae070b9c537532980360de219dc01d00360cea7eac03903c60774354c5810a291a36453885103d624920dac1b503ed15a629393290d521a342b447718b1a3f542a682730ee15c06026804f05615bfe2be824c80230ac4b7b804d00215bf613485a2adf703ac09056f9899a138a732c4651cc918c62f085910c615bde15682b102fa037ab7ac61f097a1d02b79c5d30b8e114a825c58d0a92412aad8c589290240f2abec3492553167c95485069823326c1808c108f3b487421546b78d461e7216fd3690f121934abd41a985be06a435b93748d4b13c434d86a52b6214228d8c58923620cb4134957ca907520c2b855bd88ba0efcade9252aaa31184aa856f18a56149c8e756ef8e7a4d6428782a108394f4e02593d28b2b06dc0fd412f804602940a0809b025e165402d56ed82fe10f4b6756eb866e0e0ab74c0a502de04ba3bec39d077a1df2b72c4df02ea3ecab71c333071e10541aa53db89724f6a299c1eb0a651be69ac86f8ad7f027402e56b189a2496ab57c3690b024b7a003c09b03ca008c00351c3a38614ac8df4e87898e3a1ab52c4c701a6552ab4dc28f05595a261f68444ad03026c0c6931b00b559fe1b49284a6c711ac9b140038006037a95ac64d25691a0e341860caceb4614b38c4432315526e24a949aac8717442e182c8ac231cf410e8f6d2b6315cc0e08219049955ae2be9678aaa34a047838782a8eb13bc3cc879b0f3a1cf4374864d28e94f2e2b193caa9370da479454738af250fe1b492de9fc73f8c1154f638bce3d8a81bc029206d501603e967ea743131cb0853958c3a41a29afc583287d3af62bf8ebca66b0bb4a02482b812e20aa96bc4b71e710dc62c083709e5312e4794523b897e48ea30bc5f905a6185a967c04d25ad4b260b896cea30300e493f51238e7a143a875c48d09d53c5e2b182731e2d43961fa81290955432626193ea9f8f3f1c57c46978d2e168a30bc49d0c2d42de24893f2a01712448054fc785ce2f226f7c18909c5373ea4d8d4708de373a6dccfc725d1364e267927a9a3b) (q (ReplayFast.packedGroup 6 0x384050827f045a166c38583bd1fbe411c2b7826100420194025805b0caa4a7436786d1255e08842cb9041001e1364381470b8bb6417c37f813f1ee63be40cf83e70cf900162cc822d1d6e025481d9001000a3e941de8faa8deb00f406c467d8bb2176c6e188ef0aba26fa2ccc67d048608fc7cb80e1000a40ec7db82610b3119f612180e1011a40ec38585999f4a3edc7da85b70b363e9c1998f9b0a4a1bd433e85990c6e3ec431792bf1f411c2e2ec85db07960f741ba40e184fe038404d80951ece1ac47594701808a0362070c5bb0b6e14d481d85d90bae03847f08fb51f6e0f747d385250e3d0386002903b04fe038411e83dd1e22410c6dd90711f9e3fac82882a506661c04295870a9e2317642eb8fd30e3f36144e4855d1aed095e4ba823585ce267a070c5d90bb63ed47db8f931f4a149c1048a0b1392279c1f1834f13ad001681d85d90b7616dc0708535046a07e4a318fb51f6e3e9c7c982650412001211ac5d90bb6005412b40e1a07615f411683bb07c60f2cbaf823d20023ada050c5d90bae09fc00980a127fa4154bab80a90156519c16b810701960a940708f111e7e3d9c0bb866b0136491432d903b1f6a5c1c7f48eb71f4a0f2c04040e18036004c2ec85db046a4154012827f0bae519c16b82a52eae032c08380ab015217649fe80130e3e0384793820f20851c7e04d80951d6602041f1976a81c309fc2eb946705ae0a94bab80ab0152415405085d90bb61c7c1ce970f0caa4b8c7f883e71c5a038479a820f0a0a2794508846b14093fc62ec8ff12edd1c7e13f85d728ce0b5c1529757021e02ac05490551eb640ec797871f2e1d5dbe1ce970f0caa4b8cbb6cf350cd63d82793cf550e423c9abb5c5d91ece3e347f88f7ca8cf5d5c054905504fe5dac029946702415dae065976987be067a11ac23507c60deabb3c09b2ecb491432d9763a076016ababd75728cf16dc2eb85db0b7a0f741ef946709415d5ebab905500a617649fe80a104fe3ebc01293b1054a039c08f8f2f01220374922865b2076017c107906481230a94048808b02fa07b481782b51f954ec62eb93b0aeaf16dc2de845b2e9603a4229574b8bae176c1ee83df1a7957ee71680c8a0273c4421f8fa69c5b175c2ed8e2d202611742328b6aa02738b42eb97572e9538b62ec85d720265d2c2308e2d039a2822809c5d90bae176c22e846520254156afd801307ba018a7e9cfd30a4e14a482a4fd39fa614947e255fb84fe40ec75085d927fa39dc009801b0bb60f741bd8e8d0a0a57eabb0c2ed16795d662eb82d71d095d5e2308b94996b0f9c0cf49bf996a26fa81dc27f2eae5d641c685bb0b6e16fc2be85352ec2410c81d8395073240fc74681170f6e0404bae82c8aec30e342ec85db07b20dd2bafc5d90bb6094480b953aaebb3fd47f08250aeb7175c2ed85bd27315d662eb82d71b7640448068399253e3a12babd75707260e7c8285757871a16ec2db85bf04fe15f4bab8ea11b762a5c3db853504a241447fa838f20ca045c08082c8aeaf175c13f83912eae0b5c808575787360e441c685bb0b6e16fc2be8e91209a045c54b87b7020214d41648ff504a136ee2eb8dbaa02f007400b9016aeab045c810459784c2165a006c00d0705423e8479165231a080485d508faeaa0824101908eaeab45441079098ad3b12749324d459a8a23c40608b3eacd359a4b4e514f822e14f284ac2030412425284bd097226e082483f5097841e080c840508d85fa0bfc5e1508b86024cf229ec53d212e453c845853d212e453c84656bd85fe5af2ba2cbfd18f60bec67c4d059916302417d8d04a12f14f4106820f0406425a845c20721155d0e17882e5116d5d0666882ed167d1c463889376ae7b0be46fd50d787da118420c4ff79fee435ab9dc4c324911ca61b4875e89530ed439484a8ae2f17d4a2f56c58b0648d28a7c2090422083c8a756658286063a74dc57f1d354d6e9ad82a2a79716249e556298afa1d02abec3f5076a58a43ac8570aadb131c9ca53a9898a0dbc9d48ebcaaab555497c554d8ab65c92a6bc19701a63d62a69c5811df550f62c0837328794e060408250a61b13f40ec8ebc9b37155cabe4d038bb25d424fcc34f25f124a611f930c8dfb4e0437e477596d60d3c5ac40c993f24084494845b0b6e16f422a80c929a60c9c6cd85db0eea59946cd87750192534c19385d71a06366c06494d3064e5d0a3bac5d70bb61dd45ae54d381920444a69892913f2175c7508f352006008c051809d00b61954971974501c240d4152832305ad534e4948d9b08b616dc2eb85db0b7a0e34b6250139bae07344f64d9b9b3603240cc819d282136f649a81cd10b536ee16b90209b3724a422d85b70b7a114c0648199033a2c8417888889253032407d89f92041032622d862709d603223bad40716e103266de80c90bae116c2db85bd0eea16dc2de844f16e123564b88b8d039228e23a5c0470e960dea3bac44f280d032622d80bb0192046c3ba88d52e2e5cec7bd4915aada553456148d58eea5d540648dbd13f223542eb80c1122a11aca6b49158182116c49489152ea62142494c5d70c4e13ac494491588b602ec08d828d0182036c2dd85e520260ac40f381eb2ea6534c49248d58eea5d546de80c1082a213448a973d08da11ac2f281cd11d236ec1f38fbb12251dd605d845b0192) (ReplayFast.packedGroup 6 0x39dc73f8e67005e01a405181e50cfe18fc19b8e9481430ad4bad83af1d09024602c8183014216ec2db85db0afa024406e80e1023a00dc06c85352eba056478f8f4d204a404480a901d014e0394292902081c302842dd83dd05823e2206ec18301c20482048c0590306001405085d90bae09fc16b82b9056a0244735811b1d125cb473b80dd0bb608b411f86f51cfe05640d2812b1cdd03762be92dd04a1024602c85bb0b6e15f404880dd0a6a5d7206ec10b253e3bdc7808efd04fe175c16b82b90bb216dc2de82430f6e3b9c1f38e2d0a0a11541ac950b1c05024608585d704fe016416b82b5057208b406e8f2f012240bc0f2823f048619fc7f28faf2626069412f822120ce15bc82c40dd84fe175c16b82b90b7616dc2be80c90a6a3f84bae87b707ce57ec8094059800a016473d80dd1f963efc08580ff1dd63c54064843f1f89037608b8fbe80b3001402c80dd01c2040c74240e184fe0014bac80eb2e963a6206ec05901e603fc778818300b209fc07981012ea603fc00290190306189c134822d2bf63e74358823d02da3b047ec8097029620ac014866912661994999866f03e6151cb04903c80b308b402c80dd01c2038c08b8f1f181e043408b8ef081c7045c76040e181ba016413f822d01c216dc2df93b10122042c16440e18b6e16f422a974a81bb016400285b70b7e09fc11697591cd63a4473182c902e2303c733810f1d3210fc07186870dee40ec1c48ea481233b447978c0f1df9016681d8243047e001413f809100b216dc2dd853b0bae166c73b8e6b1cfe3a947488ea10346080c0b880690a563c442b489b514321c241f3818b2c5d02461ee87b680b309741328fee800b024404d805904fe175c16b80dd056e0ad415280e1047e0014050903b2e1e195497192d3025a07b413282010cde3fba096c5db1e2a07943358eeb1e86056437a409180b209fc2eb82d701ba0ad404882a501c208fc00280251ede3dac100866f25a619542cb40dd812209fc2eb805905ae0a940028025025a040c08781791ef23b8c786817d01460374922865b20763e34107805e82f305e402c812d020605ec791825f02e6026c0028069004a40ec79a820f27a505ee04d800502f2069402c812d021e0094116817b1de6097c81d8f012e1e083c32a8657253a19c49ba82e703a505ee04d800504fe175c02c82d7054a0094bb281e482f309fc2eb805905ae04b4081810f01220a94070823f000a009478c8eef1ede5d9c0f2412d812209fc2eb805905ae0a94070823f000a009402980a10bb604b40bc811b0dea05640ea817b041e3faa0eac0e100a6175c13f80590122001411f82d7025a05e408d85db01421bd40ac82a5045a0694170809b03a90b867bc8f0d02563cea0eac0e100a6175c13f80590122001411f82d7025a05e408d85db01421bd40ac82a5004a07547918f510e42083c81a41d5800a069407080530bae09fc02c80910236176c05086f502b20b5c152822d03aa3cbc7ad812b825619aa0eac005034a038402980910236176c05086f502b2009411681d51e121c1c35a86592ec507560b980e100a6175c13f80590122046c2ed80a10dea056409f82d7054a001401281d51f661d4434a820f25ea5db20eac173000a09fc2eb805905ae0a9401284dd1c5a5d940714179854a03d415c8ee31dde3bcc775809b04be07b2096c09104fe175c02c82d7054a038411f800500a602ec08d82b901d65d2c7c38fe51f96026c12e81ec81230f7c02c85d704fe03ec08a810705ae0a94070823f000a024477e8eef1db638b49fd813f02aa3b7c335812d0d0a0b843da8ef3056a1e5c775412b8cfe4c4c383409180b2175c13f80fb022a0b5c15280e1047e0014012804b2bf63f947978069034a028c04880dd0cfe18fc9fd83310bb2176c03b807d06fa40fc199904c80b3176c05080e100b2075411f800504fe08b47ec81a51de2166409f81551e9a029438190090e0e04ac0bc47038b6e18dc188459980b209fcbb441d582be1bd202cc00500b2083c81040599eea026c00280e1047e3f640d28025045a016432b867103aa074c2cc8703027e1c2c0ac8f4d02de0bb40c9470b85423bc22ccc59907964032381cd2d201a166628290208b2f40ec02f417b9e8e3c647b7809b0e41038681d80050142176c13f822d01c205ec2cb80d9008a166437f81350e16050c7c687031ef91c2e7aa8f610e07176410785050da326cc33ec2ed12e516662ec8ec91daa083c28289b305e2214a2cbc0250bae04fc37f8eb30136016c32a865b25c619d49e88ec502e6063c76084dd05ae043c07a82a51da23ab471680e282f70424bb4813f0dfe3b44b9c974a81c340ec02580a10b6e08b40708ea900ca025437f97071e0a04fc32a85971dc618dc77f81351dbe05ec9578267257e3bca2cbc13f028604d476f40e1a076189c13f822d01c2165c0b6903b0afa16ec2db85352eba0f742dd85b70a6a176c7888d4520e241442958fce8b2f16ec2db857d022a03ec29a975d07ba3c4479a906520a2136621f80c881c33b0481086ff027e052c33e8cb51ee9003e023837c800b1664002823d202e17642ed857d001e5d7c02383e306f9003e81d8599000a003c2dd8ed50b6e14d47f083dd1e21003e1168095200216640078ec9004e3b5476b8ecd066a016c32a86ed1f363b2a007c005047a)))) (q (q (ReplayFast.packedGroup 6 0x27c957869116260bac0c64b859db62e142cb8b9108d63bba773c5ef22c12e16777859717223b9c4498ef30f161aec270871b175e133c5608b849de728fc77986108f2b1e549cd4f118c3a1e4a784c4cf26793a562be827f1d2a5b3277bc4c70ebd28feab58a3e9de30c2c1944eef8eba2eb2773c13f27d53b8e9208a3e9daf3b9c9294ebda6f20514b7c4e618b2e2e445d78ef32a852e8e2328463175a1e7eaed8b408e1f165c5c882d50e1e1e7caec924d17451c3e2cb8b9108c61c3a5ebc3fd2d492d9e22e925b27352d5606a836b085d06fe0fa81be8a6717c41c085328ec71634a3a947c816b02d43b1842c965712447434af99f4618324bbc0bb2c4d1a5e27c8ebc8c2f18041fd844e8b2f3c242cb8b77090a3b5c27545978b2e185c7778bac8c2f0f7c5d585971656185c77b87890c9a3b8c2d1461796ce2d541ef8bab07c23bc45a045978c2e2be42cb8baf0bd22d9c5aa8f0907be2eac0ce84eb07c2116c24e8b41175a1584a4c87890c9a25dc34b85e907be2eaca4c878124f2489c3c4864d0d3a158417c863516260a3c80382ad08862f5c1d2461796ce2d541ef8bab0c2e2eb477b87890c9a3984595819d059e0f84acb8f0dadfa0cba730c617175a165c5d785e907be39844bb4ef78b2e2ebc2f48b6716aa0f7c5d583e11682119ca4c4e619e2e2eaa5b3cf091e1a3bdc5b384911cc13bde7868f091dee398673084ea9e1b3c240ce8edf09d63bdc5b34f0989864c5a782c2eb16253bfe23682ca9dfb17d47924ef989de581277bc45b07be2eac24d849d090a2d045d68b770ac25114ae74ef18aca25da2cbcef10b2e12745d64ef397562e6e2b189768b2f0f7c5d58ef108b618dc38d930f0b862ddc5d1859726121e0c3c493590d3a126c2488b4116ce484cae7833f06962d54ac88b9a9de343242758ef1033a2caa778d0c909d60c5c7304eef9f0a503a775c34f29d63b9ea3d85069dc709cc4bb4edf897e402a76dcb6724e64faa76bc19d1cc30664a074e5d867e554a72bc46d286528fe9b28a3e9ca7394c72b85911cb9394e2c4858d1ca5397e72d8e610b0e397a297c4f30b2214ba6dcc17502e636e2059c0b305313b462c4948125f11dae3b5859e8cd316343344ecd898a10aa764c06926593b166978f729d831534b034ebf85aa45920dbc1b705913ade27787b48f9b17cc3e64a7185ce29c2759c28f0ef13ab63b78ea98dd25812752c4652c593a76263816c9d2b077c0f1857d272d3a2693482d69d030eb41ba4e7f85ce268a73dc2e7133939ceb378bb09cdf315c735c2e71685399e0b8818e9c9b05c40c94ced8ba20a5c14a92b9250932d61b3971e93ab32d467689d48ea305c43a84e0d80320074ad98e9b06f5370e59e8d45966633ee1a78b3499db3f9c65a8347138d32d69f08fe68ae716242b94c27859e3ffa60fc4df08760e0cba78472981f0c3431c4bff8dde0e0a5efc2fb060233625ebc2050b452b8e2be8c20826f02ac09b4a5d807a02024dfd28b17ad24d613d8e3c8e071c0c66548ef91de15042a589c691df27242ab8a0a8407080c9f788ef0ab6153c72048efa7de23bc72649338b6e170492048ef8a064fbcb29482f905e23bc8418201227923be10581ff210120be89c907f040a44da284c73d0d924bf4284420f841e469c8b8820121a9083e84a90a3041e456a3dac34f0a0d1e5e27c95d08e131c242f185e50bba1c6c31c8bff061631f41728cfa8e4352d45c5471fa7fe40f2385c0430072047a384c5df1716177ca5a47078b06094a381c2e518991ad6185877e8d0b133470646719bd21344709466f9c2e585c71242c78b8a174c163466b84fe0ca2334c54109de4aa22ccc3b51d0240ca2cbcba30a922eaa2b4c3fd0bbe3c3c218845b067e5552254c3fb2d350e262408ebe86b30d9487f433186d210bc2e7928485c3160428d42c198fe0b9c5b842b9867e501215bc46129d50ad62db8f3084cb032c7ac423d85d22c32111c5d10b860b12110c03f010648d491e42039f9220bc9ef8d8e83e711942358cec836f06dc0fc41ed82ea3f6a0f2c6030a7d075614a955f2ad1074e04e970a837354a403141a384861c920d0c42d1d0e3cda0bdc93505d632ba0bccd1508d633c2096c09105d20bbc580412b97be32dc17d8c2681f7307c69382fb195d03960728bdd060230ea072c2ff05fa2f12071cbdf05fe0bf45e340e197b60c0461c40dd95c62b242358aae81930b9c53040a187ea12a2048c2ed05e60b9c52e4059803a06e418e837c800b001402c80911ce60284083811501f6399c74c8e6b019210fc74840a1800a3a14048c09100b20284088811701fe3b8c7c38f0d019210fc7c040a180b23dd40508113203102860488ef100b23dd406480f91e3e10fc808409180b2042c0828f7480b3001413f8059054a5d6404880f3021a4ec42eb82d71e3e17642dd85b70b7a36ec81290110a6a088a048c27f000a016415297590bae0b5c1168ef101223b04415866526064a7c81d8dbb204a403480883331f35024613f85d700b20a9416b8ef1000a5d6412187b71f3a0f9cafd83af276101660488059000a16ec2db80a10a6a07f408082b91d09028681d809100b200142dd85b70b7e16f429a8fe11fea07e40fe80150342037416380a108b20f9c0318ea11d4a39ac7488e9d0a4a110c6aa40dd822e043c7358e9120f6) (q (ReplayFast.packedGroup 6 0x80c92d8d61069e136c6c78d8317361c6c6ac44db869e136c6b390571ac5136e1a78d7907de136c6c08d852bea11ac22d82eb1ada3d4c47844db87de0d3c3169083242244cc26d8abd223d35e691482e519960b9466983b5248135861018d611af235ec6bb925d876a161c2799482a4b731546288c4d18ae314c1da834f2483161c78e4689abba4a9a26dc7430d661cec39183ef26ee12ac20e843d02fe5bb4343868909b613741f45235803257fa909c71b18954846277921124261cea914c2e519a1484e16e82db0c8e47842f085ef06162fc28fecc5118b22ee462785e5172147e662491e385ce2cd2546cc4d05d22a3283fd07f18a146ee1728cc6a35b0b946675197988e0b9c599516398a235f61738b3c9a97129c6a74d3b9a9634ec6be516189023c3a8adc1f113213ffe1858ffe906f12dc22d84eb194e20dc625846118914506a4c8561274d14b6279852c9c9b0094726513d86660d5289cc4cd16cd44de232925ca237061c967419583d6153498e419184de1a0a045c1950116064277ac4b91de9425e84b913b211208048a0510f8a92443a88cc5810f25444e8f991970a5247a2887c5e10b0e2be280ad015223543fe03e8706a1fb45f410491baa1b7022c02d50c9a556037a851c3ed26f9427e105909ea12b405488c508389de15042835081808a575a438c8712a4228ea721c3490789286650c90811c86157c6c250818aa6151c6be4a19939e28442a28a18a0ff0ba4548505f948e0bdc44d4f2d8afe3cb205bc0b72b71416626384329d3f170c2e284931d3d4156351960486631254198504d8bb65a142118baa956707ac6fd4a4f95921e345274aa789fa06b428b492b954e2acc2308aa8923311ac519424ba5ba092a48ac03700c5235648a88d4921f246448784d71255411e6e18b63068e2d427f8d5a11fe22dfa820d0ed0296450a81dc2e714c5283e81d965127ca35ec2b38a0ea07740ec6c79711144540ee9f193e50ab2273a6e8ce391ae23742817c637062940761738b36a02715448094adf84da09cc56f4c098bc63022246c48d097e10ca80cd21d0861405e1808c40a02b4054221843d23c540568f2843f23d940368068fe09443161c510501399660b9c5d24fd5a4863f52808c415183d3a96791842e8817178c75244098816102400f500da53e06b401c81e309f23f524f8c46108d627c2805ca2312ba09c44dc4285864a0a12804c2d30bf24a6a7d4c5e11f51401e01f81e28f8353d417687c0a0030bac17388969c0338ac70084d11c9d21de53782eb10ed142e27781cd0a153fc65cb84d716e138beaac8e2e9abb133c2668d5c9fdf150c2f095549fd3488491494a29fcf47f48d6856f23f12a3e236846b151d3f960ba817f221d3f7e026804f22253b9617a82f31dc93f6e0e481cd14893f6606581649fa7100c2294fcb96fa11845b64fc9887e5baa7e2c16502da12f409e4faba48e037a72fc3931f55394e7298e5e9f571d9401397489f4f026c04a90da876f0edc9e496ea9edf16047b7837125713cae21d843d222d2a8e03e8aa28df3117c92a86f907453c7e2a284ef21f9142e2a3850a86b312541ac4407892a3caa06cc25b157502b624480eb023a036400c8407015a3c7cb544fa3ad7a316a7d0c46b24dd3de67bc8b3f0ace25d27cdc5e10aa218327cbd163236a07fc8c44f8991e215444234f8183820b827bec2d702393de62a8969492174a7cb7d48f7921611b447b4f6f9ede145206cc0eb023a5bec01b80d89eeb3dd42ae8567199d3dd6aae89b29edf3a4c0ed851c9ed70dc4aea4f67a4a21c023a6c0950e993d861fd8f409eb75b6458c4f55a99a595a79cc5d1036d317662e846b18c123467fa853c8f830bd4468479f8f3e1f02653c4031e7217f4558845293ff329c1728d2092770ea492140fb85ea24ea072c0e501f517364ff92d68b8f171c2df85cd0ba63f8a7a8d4231e9b0b9c17a88c89e8f11bc5744f4386024d1279fc30124f53c9e7938f3b96120bac4444f2785ea0b9c45e4f2585ce31a2604c5e50bbe302239bc5db0e6d30b6b2385f11859166626685989c4f09ec7134f23819a035400f4ba382de2e8a297c5e70a5d3c7e300905c825f05bc0974f198bd2548a78bc0692e5d3c5624a8b54926713044994f05847e0a0a096c22d025907a696581e89de70254b834eef84fe5bfa02ec02100b93b8e21d932a82830504b744ed388fa3b4a5d7c609175d3b6e2be96cc9d1712e47454ed782be2972763c153026d39862be96c69bdf01349e34d6981a65a0a6afc61f260d2ebe2ef93f0975b156ca6a46799a9e35a42688d5e818f4c9433c80c69757010c93f4ba3812e599206fc17701bd08861218220973713bc2a184611dad2e461a7846b2e692e1624a8ec696ef0c7ca274b41a8ca18422cbc59725d52c4e27796210a8251ec3da4a3f89a24cf2449c4971e424e823f7c57d0f2514ce2a985328fdb1b54156479f9ebe37ba387c4c724e9165e2cb8b91170a2ddc5d18a3f0fda2ebc3878bad0b2e2e445c28b7709a23982387cb8516ee1fb45d785971722134451f8bab0e1e1e7a3f6c7ed175a17cc792849f1682165c51f87ef071a0fa23f7c7ed175a175c30e8f051126132477147ed947e2eac5cd8597172228fc5d58b8516ee11942f1860b0f161aec27084d309ca1e2432683170fda1fbc2cf85a304b6) (ReplayFast.packedGroup 6 0x3d2c2ae85551cfd34de2688b6698a30b3c7ff4c4d974231261738cae988b0a5c6224c4785ce2e72617c49b1ea526764ce9385173926762b18609133a0b9c7a54b3d85da26ca548c2f105ea2c9a202c4052c75292605d971c94070d3c7dc49bda4f237ea474c7372d3111ee23d8f608e6f1ad49c882eb15221ad635a88e9137a280c22d80d31d0e3fbc2e5873694072cf49408781244e292461783011b0a364c5018ae319ad30be59e8c5118aa13c42ef915a94932ee46178ae305d22922617cbeb0bbe2fa45f8c4cf2b7526f64748d3711d2465c59e89bd25021e0491383011b0a364c5018ac11b0a3d0c80e49bd8d6a4a9c1018197062a2fc2474c8f5254e1ad48cb8b3d11d235f44de89c188b63d4a4dec5e51ea60f9424291e325021e0c9ac89bd0aba0b9c6aa8b32937b2704a7589bc91d323a46284bf19d062f9a474cc4911d2066c26192810f061b849ac83e5188e0d3c1e2963d083d2cf6101937a954319e426784d71aa122de03e84c902d11ad6b4c91fb232e22dc1018cd70d6a0b9c5a38b3d16863d54550845b01a62fca550c301185d1ad666b9197116e080c6288c571606316c35a8aa108b62fc45f9cfef00fa44ca550d3690f161aec62b85e5154231345f883fd18ae5c7419f8d571f752fc605d8d57250d2a8655088f5189d22deb4c8203254e22dc5f882e7168e2cf45a18ae91eaa0c045f98c2f8e62165a5f9c45b1ea6356a45bccd7254e080c6288c4917722c0c62d86b50bd60bd49b488b70f0623a46aa8f0b0572311a5efc5890a4523a622d8f532d65239e47488e697a32fcc5ef8bd08ea300943a84bdf97e62f7c6174bf39f460becb5e8bf28b0b4ca480c4577a0e65002101c57719a216142bb82030c3a1fbc5f8515ba2b62c0a2bbca910b0a080c30e87ef17cd086e10d85768f2b11943ca4d778aa235da8cbcae905ce2ee254cca9905e62d122c2c58523f5454e3148252a267131c787842d08025a4a6b4c3250c71264617389908b0b4a9c101858501a635a2840c171004e5a026b4c61d098e176c3158d69098e0ff42008197027a059a6b4c4c72e3a0f44a9e4585840635a430e84c70bb61614315502da05a259a7f7c4c71e1e10b4219840107fe04f47f74d698406034c9538203098e35a42e2971d032e059c0b6807706f2006c745813c9ad318749538203098e176c3158d6907fa5c740cb816d00ee091c1bc832d06160cea6b4c61d254e080c26385db0c56065c0b3816d048e0cbc09e8147003635a2836c0d3098e0664248816d0e4a416281fc33b06f140b60e8894a9fdf42041bc4f719ee23d627bfd5a916753c76077811e9ad33a1c08a80d3098e10c47ac8d6900820de262cc28704991ad635a8c5891eb131c2488f7e913b0bd444e48ed85ea23b2474c8f508c223a2747ce8f05ea0bdc5174e8f91060bcc4324dc38e9258126c5c21d0e91233e24e91a28f2b13343ca482dae86233c17a8b1a8d132cfc17a88f0840751a43448bf1040620b46a78d8a8407080c5f8868884071c6c3448cd1040620b434483df1a7a128425e83750afa492481f82e71b85363e6c78cc49cd716dc31b4b9b869e2e6a6c7c2b71991362e66886889b0b0b9c59d47c789de17b43e3482da8d21a2441696969b03160c924482d8d1220b47354d7b843209a4960482d9af620b434482031b0a4a9c6c092f705ce478c6c585e515d1362e1738b3b0aaa182c5f88cd100fa12ec74783eb096136161eb8d7b9af60fa26c0c2e71ab535ee1018d618c6e1714512482d9afa1a26344882c9aaf07344c848378b5e1ed23a0c5830e8120b641b882d16060bcc52f8d4f05ea22da416c20318a24a9c62c8c49188e355c624834f18b212dc9878c53173620b46254d57989e5acc69c855d132134e61a78b910b5216ac8368506906f3164628820318ae1ad469c88371aae4bdc5dc4d598f124ad41964d578976312430e85e516061834179878314be1cf42c182f50c5622dc03e8d57189e530c2d783c31321355e2de8a24906f34e462c86b51892080c62392f718b231448fe8bb90bca355422d8f53106d3556a9b942e8d4b07342a391528407335c10186a51a9e2fc410186a51522353e30e96c5000a34fe87f92c5258134e69a98c2e8d4b1a9466bcbe719a30ba41738a2e97cf297c1798b028d4b1a942eb82030c3a5b145f38bf185ce53425f3c61d0bae5b14548c8b705ea2c0a352d1f9141e1a9235acc510aaa315a352d2a704061a94b4b8203254e1a941738b3905d60b9c174820307de28bc441807d298e530c59d46a598b231341f78b0305e60bd452f88b700fa530ca638c4e8a47193435285a0840751a48cb82031ab233449878a910a4634fc6b38d391ac62e6c38d8d4e8a472a4429182e92ad62a22291c3ef0d6a362c6c284f117ce335c29192f72ad62fc454c828f287240b266bc4f1076a59543ac92f717e20a3c2f786ea97cf13c41f7834f25f218dc39d85dd0bfe191c1478bf08d6b150c1f786b52bea18dc23085ff0bfa2f9c6aa46b5869e360427785e117364a8c6ab828f0d6a2fba2a1c55d0a8627225f3c34f09de17845cd92a3051e1c6c5f34a9185d255ac5484cd19ab235848dd930f069e0b9466b8cd319a23fbc38d965c9af30ed478e4d61a35a35666288c4918b235649878c529ab30d3c5cd921289b70b9c2cb4203a8d2465c8fc8375261e))) (q (ReplayFast.packedGroup 6 0x37d2936c2f305d22c3a909d21310e60bac535521385ee0ba4462483d85ea0bcc41e4f99aa362d927c4cf89107a0bcc41f4f8985ea0bdc4a24f7985ee29ca78ed27301a61254b5284011e3930a66148f989d8b3b1417482e714513b1652382f315c935ce67582fb18d52ff660a846b17f9300e1ee80c6945b3b144fecb0f05d228ea4ebc091025a5b8451649cb85ee27161758a2a938712547944983869e33aa378c60124d919f6179952684370a3c10d45618bc6179460140c78ac227342b08f790de2158430480c7098e270a063c9fd0ac23de42b089cd0de2031c304867d2ada02c2378c561139a1bc42b089d7138a3de44c18d72938b158430484c313874aac15e49838ac2182433e92ab097a314c4e285510ac2260c4e589c309e658c2629c2e718a527f62b08f8893af1bc42b0929c8de315844e685610c121bc495f84c3255619f2378c6f10ac24b2c6b985610c1219f42ec80b10c3a4e54b6284bd0a9e159c9098a1513ae56fc4fe52cb8ac24afe7bc80c78ac2159c2a780c6a56b170c31b52aba72a02c2954d01322b54a767bc8f8985ea3e224c1c087130615445f6529b8b062472942cf311cfd478e57d82e717953c2e27c95789cff29041748b1487133c8c1c445619e16566c2b091e305ce315a2b0c5670ac239fa93fca5705d22f2a93dc33b06ed460643b918105ee22527bac6092d213c2e7ba867d0c124c3c0588f0b0ace20b2785cf0b20ff2594422c2f510893dd6ab586f09d0f182439b467d9d0e1824507907f2ad619f47ba507f8c12021c2ad87369d8b0b9c1798a689d0f3a1c762855d20fd3b1676289669d0f159c2ad895592aa0bcc4b9467d9d0e19f229fc4f90a7e145293ac3612b21490601f804302d9021e3c880869bab56646ea5211907e158c44a493785ea24da74dc57f1d35478e2b18990a3030bcc43b515b947a0ba4588501385e60b9c5354fcb96ae165c1da8b869e630bccb814ec585e6252a761c60f0f064d64364948f054538be4b58de985ce26525d6c24326e113aeae483a9215a18a427549f585060cba043c0871c5e27d45d64dd592ea15244bc4dd1ac362e922ccc01d0b3137162c08f6a9b070da428c851d0b9e18a46a1c49508552eb60438e2f142e152412b4a179cfe25e22ccc01b002e4a842c0859893eb158c80949cd93ea18246a189cd0aa2360a4fac5670ac2153c50b49f1a44a158c4f1c9f113c514fe1b983630a7e456a4e8c46f1ba123fe940878326b255449bb8de88ec3487479190b6810f0f7c04346f19292159c66b4599a5723a4c28a442386d2560a111c1f90445108659082e51611021e1ee808684f33f2c13c82e708c2322a162cc6d08ca31c215dc0cb2d4509f6b6d8b2084f337542328dc483e707cc67e846119dd08bea7388fe83ab15e41d492de810f38bc0438609175a0752063c2f510a9021e1ec8e2f0c12075405885792ad6484404380c7045e09e419f827d1e1e166466b427d8c1207540588e2f07b2021c063857901ce08bc93f82cf04f214442ec842301e603c41958225057509e65fa85150b9e13f4752422f81ce15e4761956b04f24a8476295f3045e1d84942422f859e15e42ec85c90b8613f48c0822e84f30b3c2bc851d0a2e1ae48578f670ba2170c01d822f858a048c19285a6818f0b3cab585790bb2031c11792850a2e4904af984291e62478a117c5d124f5031e2bc82cf2ad6031c28e86b91ece00ec08f40c79d8a4902043c1d50af238bc167956b24220f6430480b10bb21284207927501ce040407b80fd156249fc4e884210a22021c19582bb045e0aa413e827902de1bc406345998ace153c9098a1513ea27f42cc89d693a318240ea85791c5e0b3cab59211094249d4073927f2be603dc22d89d10162145477a85c309fa0b1417c929b1542512a94dc5670a9e4a1e4cf82eb10a949fe28e851706e63a4a93ac2cf0af2176493a95f323c617042e193b3250949d62ec851d0a2e10842e485d10b8606da908c2cf2422174493a42c583f20b1293dc5c323c53a6e28e83611d3549d6af98516a4c31334719525babca27d2920ca97023d478e8f182c8a45313f479144a9890212a25d6c0b1105a159c2a78bad10a9484e2b3854f140d2746b6a89d0a4234a348f1caa703f138be30193e703a9384617282ed161d0d761ae966a9aef12dc3154d57936a0bb44ba4bad85e226d24e3c2cf24c119ae56b82e9196d07564ce83dd03aa0af22a1ce2f1c210af65d68543175a35dc4e341d5933a0f7c0ea899d0c06355c16786090cd60f7429c8535057a173c8f18197273247f28f1cd57133a55ac8f151fd823a47e648a812083ab26746ab956b0cd6176c30182cf25da14e429a81d5057a173c27f8f2323c6065c26391f88cd7355c167899d0cd6309c8f1d1e310e147e608c811d08621254b5b51e38aba25268f182e705e625228f1c96305d225128ddc9a705ce25f28d6c04102d907a69c181e8a2b7176c90e96c09e0f3c1c3cc5073867e494a80ec4b10c4e17526abc99d07ba355a803c11501fa0b226e6d63f1b99278e4ef846513c53ffe1768fef85ca2c1a7d1c0912b3d3d8601f81649eab0934803824e9aaf3dd417282ed1aad3c2e17882ed105a159c41f44598b9e1162743c55d0ace5d826c2d72308592fc62ef8bf09afb18a42d34d579606156c5874d51a63259624cec99d0c12) (q (ReplayFast.packedGroup 6 0xdcc1ad45698bca031c30687831ed21cf426981990ad2208c41288270b563d644eb45abacba4d642d586b4904f134c2618199018e179430687830e7a3da42b48823104a059c7bd860909363df2412c5e50c1a1e0c9ac873d01764d4c86b92f9069e337415c94329047031c26985e50c1a1e0c39e8f690ad233c42f2860d0f061cf481e9359135e2c7a2b4c4c303322cac0698491256e0fac0b6816720b2049419f92f91a1248b41e58ce089a715a426980c703e6275cb5c827d0b021794305878326b2494c1f6833f25be208c1f68b2924224f12411c58125be0a3417393c5187915b67498f6a8ad3134c2b4856c8d6b33c467f8ccf2b9e33822d5d3590e7a1ad42d58d8e8d6b336c9798cc68adb031c2f281f30c161e0c6778cfd1a2a0fb42788eb3187115a62f284d30ad2031c0f989d71f5201f46788cff07da530a2b4c4d303e6031c9b285e50c161e0c9ac873d207a4df415082e71866182c3c193591aaa435c66e44d38bca031c2699217290e560c19f8bd70e7a3da497c86b489a7131c06985e5018e182430587831ed215b47879059067e555435a856925560dbc26994ba8ad31794063860b0f063da4069856d1e1e416419f95550d6a15a468a46b5ac02108c6708d1519fe418c684456d892a131c2f286090ad233342b6882325561ad468d91410b12347a411c4c706de2a8c53c46b5892a131c9ca83e88adb3334a228d148ad3131c2ed80c70c1215b42b480b109a60dbc2bf8c132ac115a62b685e5018e182c3c586bb01a615a435a944519fe29ec69384d11ee11ad630486b48ad31794063860b0f161aec3c18f69098e034c2b4944519fe546469345699992333c6628cd909a215a48198cca8adb131c063944b272a134c1b78aa313ad134e2f2860b0f161aec3c4864d0f061b8409f88230ada20a466e882719ce4a542cf85a309ca134ca27456d898e034c2f284e5030605b403683c507820cfc1da95611dea2c8c1f58d0f1d2e15b48a048239046209466a84e50b3e13842d18175289f162c95e544b818e080ca228cff226e3a2c68454458bca031c30587830e7a131c2788fb925e60cfcab083eb13ae3a5c5518b1ca8730cfc05d9058a8672c841798a76a85f11ec19f92f927a5505617894fca80353ec46c5211851a48429ffc2f30b2d4fc626483e325554fbe1768960a7cf0bb441f53e585da22429f1c2f12a294f86178883ea5e3504497840cf81ae033c74953df89e63aca9e9c2ed28514f465d0956f17194f1e5838d5516093bde59d92f3169d26ae17a94ec93534be419f84f10bca26a477b89ab03e22c9458e8b91163d26ae4d68d55135526a627889a903e2596c58e49a993564bcc4d4537d96422c7415b8b1e935f073415089ad21ae26ba984c96529fe5812982d6fd21fd4aee17882ed10f94a3e6548d5518c949d698494a31765493e6408b28a4230a3c580514fa5e61f02887c39321753ef6a308b26854f0fb42f282a6966b4df41768fbd16693ea615c9554854f13cc9e283810a620a9c2244e0d8c3a1fba6bdcb7325e62d2a69ccfa91af6443a3bec0950ef911662e18458943311ac69c42bd857a2862616c5e318591d8e2f3876280b306b402c41e58a0207926bfc2031afd23f627d9274806b4c1400992bb0c46187c01a80372d251df6016877c8ec715643b14551802a383202cc01500b1097e8a7915c8343051c0d041a984be06a216fc55105bd113647e844c8a5b17b42964fbda5f24bccaa6833f280a2d22717c881112a3fa444c4ac797be5102554cfbd0b2d2a3e5ab8b1d15d63fa45ad48fd958e2a3c2378aa8845f08bc235846511f91cde30485030b561cda602c2eb10bd16aeb9285ab25f5300e03d804507a527c68f390c3072647824e8d36917be1e224cec60913a115260e0962c818f300c0638dd505ce493c2a4856304ad031e6018087018e4f1c4ce95752d5e160427c8f6b24224c944f892df2a060cfc7178c05251e4f265b482e718ed38be063899d278e55d42c084f91ed64844992949725be540c19f96af0ac638bc9e882e71342266c4c98997279226629e8c96d0b2e25c44b4896f27930ed4ade53c7980625242b19284a7670ba41798b14a763126c0cc84c326594a3e9478dec816f18a431085d52d0a02da9ccd37724a62dba9c8d39114660ba4583539185e640ea9c1cb7305da33fa9bed4a716c52676601899ca6f358045eb8b5120c62e029bad32129922cb2990c2e526414dc668a82ed17194d967088c3b05ce2c9a9a9ccff21ae33c299ec5891e313fa62c48fe8a667165c59495d317514cb67be8f7b02cd4c9624d8f82a61350542cb4a2587fa289230bc47d0c2d2a460908a9101dd48469928c0324220bac984856312c54c9617a82e72612158c421530998063d424e5c9cb2612217298ec97108d625aa489d25312254c665b2846116e94c5e1da8b5ea6272bcc2358aeca6130ba443f530785ea541a97ec46b08c22dc233ec2f50cfa217a976c83f25d70bac4b152dd85ea0b9c4614ded9bda105a96bc2f511514b4e5c9846b16d130162f185e5180939162c48e44a59f527417a94f69523048c054812091b72a44a8a88daa59711f47674de786d257122a1cde70a854afe5c6929d88d62d8a6fad4c11651320617382ed187904ae64784cd1901038e071812a9b9b542c6e645618bc21582338c671099e) (ReplayFast.packedGroup 6 0x1e0c9ac80c70c1230cc2698b0510522dfc1658b3a90532c2cadf92a6904b0a4c0ea82ed24e63fba2b6c29305da075493980c70c120b5c412856d11ae20a45a848d78bca355470848258c120b5c93992210f061cf42f28b350adb12248ec429393ae1794063860b0f161aec3c193590dc22094116829303aa1f042b6882d2802139446b88d3068e2a1420f48d7890229ec0c187c10c120b5c8fe949323a644bc1da814511ad2a1627084e5078a0534ae14a7b8b0230822b6c0c70ada0752394c4b90e5126a601082be904f13cca8e83ef1a0d20962f280c70c161e0414981d5054e484432186b507de191c2799575249d1ec658e82e718611ad6a5b8b228c871604b50456d8c12134e244969e88331e24351878326b21b242ec80c70176032c068841f083249bc19f83eb0b5e106c30f8e9305c207040ec829929b658eca5493091651106e59194a91d263e021a2cf6f25550a9e93996b88527275c0ea85e5018e0a4c1538fbd11a635543e042a7a6ca179430587830e7a26a2149c22d03aa49cc2f280c70f82182c46d87832aaa1cf419f86b513861794aaa83432c5a00cc3058783043a13c43c082a705ea0bac3ea8b23076a0a441fc82930c8d0a9e2f29555068658b4019860b0f06087427887b11102235c1738e97076a0fe4148ce752caa37f4130864283ab2cac0ea829109a60a9c5c28a7b05e2234c2308888854f26bc1538f7f0846209a153c46f08ce2dc20eac4d3266a0a9c0ea829109a618242b6834515023fa49dd8a84868b031c2698291068a07541538b2b0c1215b441281990afe3d649dd80bb019603447498a8f07da525420d4a8f96f23fa45be48838bca031c3068781244e49d469c9332904b2da47f493bb16d915b62608cc8854f07541a282910bca134c063860d0f0608749ac856d16562a3c15382f110c6510c3e08c131112160425b925311160cfc1da92df258e2242153c609054e0b5c41242a7951e1794306878326b2220c5a58b77054d220e17888892b9e220a547c2f1110d15b60ea83450bca134c063860d0f064d64595856d151e568caf18a752b9e5492547c5e50c124ec405d860d0f064d64ad190d714e915b62698291068a07545958cd5098617642f280c70c1a1e0c9ac86090b024924547856d198e3fa45be8b472b9e2db2663cb79198e2da22b6c5812762032c068856c99ab130c3048cc987ce4aaa5b0cb2116c1331eae78b4283ab275c0ea83450522179426980c70c1a1e0c9ac858105da331c6649253067e4b7c1728b150bca18343c4864d2e6e2c845c74ccf867e4cc2664cb7116422de2663cb6116422da25bbce5d24a507561a280c70c12275cb6b829116562ddc26980c70c120dc416b91d903aa182416b81fb27c23f349674b77852218249f88b76854f179430687810e2e1e243518b4916962ccc1538b5296ef0a442698b2b068a30cc30482e505ae2c142f280c70c1a1e0c9ac8cc90382331c2f280c70c1a1e24356955323ae0ed45bf8b8312de2ddc90a4cc9ab8a331e19f91d727324c5a619c609097a540c9558f6f13ad304e2ec82f110c64694717434589a60a441a28b8586b64cd21a2cb2b09a60d14551c5e5018e0b949908b2116190d16595829109a6031c3048aa3068a131417885e50c1a1e04913888d111255bc9ca8898868b13141a24aa3852215e459584d3018e2a8c17885e50c1a1e0c7b4888d11122214610906311152a8e14886090ad3131c1a2c42325550a4626980c70ad20d14176829116e611845b142918bca13c49198fb9006618343c1821d1cea0a4453dc9af14ef116c7c149afa5fa2d742328b6090531794743954d1fdd0d162b484d3018e0d1459594290bca18343c1821d09e25554b168e7500660a462f2860d0f064d643c082f111a61ea41488888868b20a49b2429187da0d1486b82910c8d20a62b485e509a6031c1769555067e0b944eb9405278d15a62698a7710524cd4304856920d920a6414845b0bca031c3068781244e1e0c7b480d3098e10cc19f8fb9135e0bb49c1937926e129de5518a7b154629dc269860927a615a606993b10ad12a8e53b84bf0922179426980c72aaa0cfc21980d3266929de4eb8a7709a6031c5518b2b171a2e742f28b2096570bb42694aa395464cd2590cb770d052a8e2f2860d0f065554176833f0e7a034ca0295831dea3a1c77b92f31af62d5ca658b4c94ef275c26980c714ee4cd422d85e50c1a1e0491380d311ea383482c833f1f722a8a53bc4d314ee23d499a4a77818e134c99a85e50c1a1e049138e0d14ee2a8e17693d116e529de70680d30bca18343c1873d1f52555419f82ed2b063bd477b8ff12b7526be4d78df308de354a4d7c4671ad655bc6bf482985da209e178941508ca2222412c49b23b1208e27892a289a7134c97846b5905a453c46d45ab854240f22b4c199098605b403b8f5916561244980905889a7134c26185e5018e1824306878326b215a41ad85ab0d6a59749558823098606640b3816d06b659744eb8f7b00da1b842f286090b023d64413882519925b0c66e4825a6b20fb492988252919209e54b945a904b13b490887789047179430687890c9a1e0c9ac86c90176435ca2b8cc9164234041a382f32952337453b81c126091ad626181990c12126c99680bb21ae09f22d5d6b906b7130c0cc80d309222e140b390591ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf65dd82fd17a52f56041969296ef47cc8f48399218924d649a946f1bb126fe293852523210bee6528d1f05f630523f6c9bf1a0918ce2f586330fda1e6a4dfc9bf06024a2c61a49359bc637746f046718ce224d25b0cb6116ee375a5c2d74517aa0bf417f8bbc96ef0d1c1a58da896c30d241a58d96966b187c6bb4b2d9b4a11ac6ca4b2ba5663862592c5871c8908c611891748ce319c470f84cd1c1124d63388e3284f709ec49a8e27099a383a590c3ed2be92c7ead6860c953b0d241a58a9c8eef1ddc3334ac7941e0782542cd1d1eee431c5424405a8d6101400f4aa38af213f428d49aba2ce465410090c2910326ac4404aa19542149c29491d095434614292918e95232a448559091040a457a548d17d213e455a547ca0713ce496c50d4a79864a2a422b7c56f1fce0e4c53c4679954219e46ae8d7493574fb44d5456fa1a242942b790d4950b3ddc9c34a79a41247fc2b791ae8ed716243b54a0386de0fa2342c5890b0e3822337c6850cdd28064ee83b5140126b6347870c935751c46c8499d8b0e4c2a337cdf91c76135c3374685ac2e1a1433748e185f218ea46bd1d1231e14a48ee463589ae18d2469c34b2bee511a441d4f9210522066c48d8c906f3ab42cf46f9868e0e0437c48299ae220a2416c605090a03ac7e94829933a3522413c37301ae3bd2412c5e30bbe597a3eac46f09ca4964911435ba4e60d6a3a9c0cd01aa3a4a093c1270ea62b9c1738bb68f832ef45e18bc514322eea3a9c2ed0a0f0b9457244d3880648e2254c49506d2106e28d85cf085d104639e93590a0e0d462d7841c824f049c9b342a7906e5bba149c59f09ca13842d1825b02ea4af2148c4611aa907569d4836f261a076c80c412793ae0d440ea812705260a9c2f28291018e18343c0922708224eec20d44118822179417694430faa50521a8c291024e075414984a9054e2ad42f280c70c1a1e0c1768781244e4d64269819927763d6444180bb292e0d445b695d316d10d463a995d3168e0d445c54753970e0d445a144d38bca18343c182ed26b218243a987c11a7220945bf8b8f292e356c26948258bca0bb43e087d588d62c823e0cb93298a2e1a3a9c60916d234e45b294971ab62d8220dc2ed2886574ca2042a7824e0a44153860927e24cd220cc7b72131104625488d2854f275c149c0c7024e0a4499a85e5082e4d92148c9d725e2049c1498291018e10449dd85e5054e1832208c12709920a4c208861f29a5104620c80c703aa049c1488293083618242548411292e33dcb4f4419818e17940ea81270526106c306878b0d761e0c9ac845b08323d640c18ab509ca341c269c2b926ed106e25496b88527049c0ea8291018e0a4c2c185e50c1a1e247de871b158e2382153d37505963032149c1d5024e031c2f282a70525105e15c8fb8882317943068781083634e468594c51a2d0a9e2f2860d0f0648449b284f11f723ea42088778852749cc1498cf08523275c14881270c124fc49784291824e0f9415380c703aa049c14881d50bca031c30494011f7a234c235954d09a620b2153c0c703aa049c148848107f61d9c262842b067e0f942f294011f7a20b423795548523179493983e5156a0a4468a8d09298a33c2148c6091f520f8c67b4127824e105c431418b89e61644b0241278bca0a9c063860d0f02489c0ea8753024e0bb4a2195d30521049e09382a70ea6062c2c085d92e761794063860d0f02489c60695d326e91d4e0c58581054e049c304875326690d46236926e8317031c0ea8127054e1794306878306a2062c38d8fff05da17943068781244e1f045ad95d316ad1f062f2860d0f02489c3c1873d13f21f54ae98b9c86a31cf4939942e83170a9c063812703aa062c1a888d30f82179430687830e7a27e49e947d58bca18343c1873d13f2584a0c5c57d0316049a3a9c5d92e760f9c05847299f3613cc2c890550f110a9e20b82a703aa1f043948fbd2aea4b3c30482d703fa3f3483f472991a617940638a028adb1934ada441b99ea2cb4687856d1a51105e09384c303324d5c0ea4351890a3e0a165c589274d0a9e09381d508f60cfc93980c72b3a3ef42c0818b906a05e61868088824f049c4318127031607549398a7508d629e2093c179045a062c0ea80c70f82049c17882ed05ca5054237846b2e86234c153888f1da603347b742a78bca18343c1821d0e7a1ea428184f11f7240f4414835106862092093c1790f82062c0ea85e5018e5004237846b105a234c1fd8f15024e3ef476983692aea1ca405d80cd259e18343c186c9043a106c1da950905231c6ca20412782f2062ca00846b11a6116c06385e50c1a1e0c1488fb9067e3ca4093429185ce50b2093c7c106861cf481e8033045a26ac10e8f6911021f5459183b505220fe4093922c82f3062c0ea927302f20bb41728b0708d62c320bcc18b03aa49cc2f280c702f2183432195750f020a9c2358b25104e345a0bcc5e502f2183427887830e7a0a4c23587b519bd0a4e58f945d1359062e4eb82cb052648843c586bb0f064d6437081d5045a031c30482f105da50543e084d305ae20b4272818b23b21204469834728aa0f1420b802900de0fcc3a9482989021794794833f05da3ee4a14482591160ed4b1282908adb13cc1f7951c85970b2c14982ed15450b2e412829305ca0bb42b681d52442) (ReplayFast.packedGroup 6 0xbd4146878124f25c043c586bb0f1219343519409062e0bcc3d98ec111462282371c2f30dc63a3a451c4f9018e42b4b9984af0f4a21ba3d9c9270f661e92450c9250fd61e9244ec5812159226e2cb92ed19ea226c44890ad0b02272a44dc2eb05ee2c448568581145505162c0814490db0bd445047bb85ee28a23d2c46b05251d4e6ae82f505e62cd43a9475f85ea0b9c44d4753a6ee21b220dcb4926ee2d3211cce8f08da3572042c08506d21eec20d80c71ae202141b48de70472572422d8f2910ee1e9423284a90c521d7c52644a986d2146c3a984a890ef2bec5758af70b2e4974578423990ee02141b495c91bce08e43dd9505230233d4809423986d257246f387bb047121de04283690f763e2220dc08506d2106c3ddc2e10b9e13ec27e87ba90af2e4c67a8b8e905f0bd442b441b810a0da46f38c051f12106c31495c90472125421583eb1d2e404c27995048d1b549c514441b810a42b42ec83690a36173c2e485c30b2a379c0638f89083609a42f2860b0f12193411c82f30d191eee24a8ea48d1b168c43b441b892a2a447cb810b085d08e62cb918119ea456a09cc23912e1036617c901e810b02142c094091ae2031c06c81391aea571c76d827f105e116c20d832d05f21eec2f2860d0f0249e46fd81eb05ea1a24237868c883734b476b841a905f50240428d751dde06d476d87b701b209fc6218ae3027208b46b880c71522120408a832d105e1e9417a88a3226e2292417c2f9018e18443c092792b8e37ec0f5882f05ea23ea417c0c70c221e0493c82f91bf607acae39409062e20bc34486e3067e2a8c115482f85ea1a323ddc7a508de22723d2c2f5114d1b8e308878b0d761e2434e87830dc21f5427083a7078a05d402a82f5057d04e606c9409010a35c4063813915e62ba423786e31db63bbc13f8ae30f6e06d45788a91226e120457746e38b02031c3dd8afa827335c406c9409010a031c2f2860d0f06087409c8d490f4a571c7778ae31a76086469c8597076a1b8a3d2c581018e354c0a2c7a50d0504e606c9409010a27146ba8edb1dde09fc57187b7036a2a446218481021e04544178139018e05144459137111105160a2814d20b643e24e2cd7101b20214a048b3b138a571c76d8eef04fe2e3c3db81b503d62a442408b71070242724e2c581018e2e4c3ddd3f50f4b09a4129824d0f6e06d429e40d981b21e943dcc2e710851e9617a80d884730bd442840d99ae202141169409062e031c2ec96df12e21ee43dd8967107e258430885e50f161aec2728185030e03644bc8eef15c625bc5f8913712fa25b41fd85fd1a0103669fa80d9228102166b88d41047202146b887a51aee15e406382f5184227dc436871b17e221ea3d2c0c71ae20214a0483170f4908e61798085810a35c40638f89047228bc51c885d14521f541f495c7147a07f40f5814f21c508e6a9380c71ae227147c48d7b0c221e24356808504d20fa42bc95c703fa0bdc4488c2103d6222c10991370472222424090e0938b35c46a089c51d1d2ace4278866938b35d46bf94091f1227146bb80c70c221e0493c95c70faa060c17a832d10be21cc17c8ab2938b271442e4d7f85e6272a6bdc2f7111935d66b883e88f4b0bcc8c086110f161aec3c4864d1aea0bd43d287a7052535de6b88d7585ea21ba6b8cedf281135ae77289ca8e63541417a82f3065221ec17c87309abb4c1ca964d53972611bc5a14d49969e11bc5994d419d1e11bc68e886f05e6223268ec2f71a3934ee59f846f171d34e65bf846f1671347617a8a389a372e945c38b7915f613cc1fa8eb31629213e17b82f514611d36427846f2b511bf637e874c9a1f1fb45e8838101c5213e5b884671675212e42793771095342e7fa8c589a1333d452d4d0788da4dda636cc6d1ef22332636c2e905d621ea525c78d14952836506900a8ed312ec3b44bd598d20ed464b4bbd8ab225025ddcd1d04052b7e2408ece95072afc9de811a8ed318743b4486b90d2219c43595cf10c9283656f8d3315be2a0a11dc26f047527de437886d226e21aa1b0c3612e3d27be6518c7908ba32224f0c9d31939277e4ee85591b65274e67a8c9e93473da44fb8a0d1d6627bc4d189e713c2129496649a393be27a44e9903313c1267e5e08bbb17aa31b45e4499598e631d463b8cf51779264e4d0899f1326268c4ca8999132e0ed423092cc9a0b26544cd8b911325340630e8fe29207212c4818ec1114133fe6508c671956286463b4cf7876a33da602d05f05d23012656cbc92e6e2f1a541c26f15052e6e4d28cbf0ab232b2506c4f109e6282a4fbc9e9141a276450a8b9b13ed33f6063928f18e933de9638d8b1d8123864708ee699eb5c84a8f8ec099e3268c4d09737133d27be1f789ee98fb151c27896111b8531b61da92cc85230a44305878318da0fbc6aa877909de318a636cc7319e231b2148cc6f18fa0a4462f4cf187ea5872612ccf1180e17b46124cf18bde17c47034cef93c628244fd845d13d9336e077811a99b343ec85b4cd584de2be2664c3b51b290bee17d9692998f544420e4b6196c234ea619d3771b2930561a3834b11f12f566a08bc2858b0b14230846b18fd0bee0208bd481c30bec84680e097a754e42c896110f3127c65e989f098270e448de4bd397a642f41cc91de97a70e7c1c890be85fb0bf418082ff1861)) (q (ReplayFast.packedGroup 6 0x5cdc53643f98b2e5cdc8ad41e1817225220e5c581108e18aa0a2c6e30b2d02e604281450172072c0f083f708460bcc6f2846508de49cc54541e1810a02e420d8145018e07841fbc84722310786179856d2509072e042835b017103661738ca08173212c0a2841b01b2212c2c090ad010a212c2c085d9028a21442f281cb2072211cb3180b908d61e0c146886110d5072e05c884b0b022144042841b028a0a342f280c70bb2078417085cf0b92170c27c96630b2a2cb4912843510da20cc6ef8dc91bb60ed430693c507ee0fe40f5878122aa49e40e581c30021078620d88510172212c2c08085028a0a3406385d903c242b406c886d88d638d470b94e51c610786b31929f03c102e642580b9266121ae70a8cf51c2502e64258145083602e406cc2e70b0242b44ca40b9909616048568145067e031c4288085024e212c2c085d9108e598c05c8317027e0dc40fd85e50c161e0c9ac841f26ee1794146860b0f0249e4b80878b0d761e2432682a122da456403581eb0526384a05cc085109616042ec814510a2031c2f2860b0f0249e43c1935908360a34436924910d60cfc17085cf0ba2170c27e931502ba058c43380b901b218e2436c0c70bca182c3c18581051a21b419f82e109da13e43bc80c70bca182c3c486a311420fbc44d8de291433894710818b1c39227e6198da090db031c2f2860b0f064d6443687890d46226c9bb8e21031642b470e489b818e179430587890d46377c0c590ad1bb521d6646937718e121ae173886a90db38949bb8de290d732549bb8c7690cf160427e8e9300ee4c52428c8511095216e17382c490a3190c042484b828a031c425885105ce0bcc6f28a6308d615b2428c41b2509212e4258085024e0514179819b0986031c4e085e50c161e0c9ac8f69269e40ec06486e3109b0b9c532484b828a0bcc425841b010a051406392850ada2b04495456da69e33d42b6930f202515b62f2860b0ada1e22425c14505e635840a280c71096049c1738c290f4a29b2425c41b2e06051220dc0850c121a3420d8841aad6049a20dc5d9010a15e499b95c7028a031c20d828d05e60b9c8098a6529ca298a20dc145074f0bcc9a741458bca021406385d90b2e106c42684c710821604924860d0f1219340a28b5716b633d42c48b5329565abc5994145818e179420d8085109a131c2ec812710821604924860d0f1219344248597062e04fc1d38cf5028a5abc4254145818e05121d3c0c70bca18343c586bb0f121a8c34e87830dc208b45c98bb310a213e4b5782e11aa62d0c19f84e1074e1f541e284d500aa0afa426c597083602142f280c710821604424884d0c86219c30587830f161aec856885710b62da45c38b15174a0fbc9ef4867a15a215c2358b6919ea2d9242dccf50c6e13845c185fd099a2dd2426c5e508362104063860d0f121a8c32685810b2e031c856884d10a32ecc0c58ba4909b33d4425d5b5175121262c085d92cc6211e2e497329083165c20d85e5018e210473f8cf5261e456a420c5970c1a1e24942856d8ada30a23ddca3105d22c123d1ca3705d22c2a3a9cb6923622db2371d5b712ee49ba20dc0850c12106c346c4c71bce4aaa20dc1272ad61824042867d08360f746ad441b818e571c04285790bb24cdcae285e50c161e0493c878326b21b843468597067e106c8ad927111c22c2a346c5971ba61e24614915b0d46062a33ec5790bb2598c2e4831c847b08f451c42cba81a2bfc165860a827342bc73040858272021433e90af281239846ae467d827242bca048e610d1a1b8c33e468d8dc604e485794091cc21a32371c6e3281204e4ae28d2d1db6272a394cabf0a791b8e39485e50272502418b80c70ea6182c3c1878b0dc24d6435d82f507ba1b8c4248851108e0d1c20f84e509c20f1417980c32b811b8e8578317018e398417982f510ca21bc43383470dc51d4e09c846d08d60f7447647298272571c04290af03f65024063872907ce1d4c3d1871b0c3a031c2f2860b0f060bd49ac85790bb21eec179886b04fe3b6c3db84e715211eee424884d2b9e211a3a9d409010a04e41f380c70bca182c3c182f50f0249e49ac95c7215e07ec2bc85d9166a1d4c13f8edb0f6e1eec5488485108206740f5973d1d05210647d88f1068e23fa3ddc849108e0d1c425475385e621943a9834710cd1e8e2f2860b05ea1e0493c885b127207ac1798dfb10f6067417c8e828e53571c063860908da0bd41f388f1108e23cc473871b0e5223da09ccf5102721e8c42082f512c22bac2cb82f50f7617642c08b3515e20ed444e94ad15ed2106456887d113e210433e85d90b022cd445283b5113a52b445547a3827202143d187b390da2bb23d1c7a302720bd45798597180a031c23586110f1219342c09737215a2bda3d1c139018e22b4453846b0c2230143c485810c9a5cdc85688aa8273226c17a80850272031c2f287a28273226c17a87b91136031c2f2860d0f060bd409c828d0bb20bcc3d988750b022cd448d886187de1de427697328f67226c06385e50c1a0bd43c486a31d820b9c462889b05ce0bcc17a84f92e6621823d2c19d236104e62f2889b02720bd404280c70f4718343c486a3120a543444e89028273226c06385e50c1a0bd4146878124f25c043c586bb0f121934a0483170f661e8c3d281388f67226c06385e50c1a) (q (ReplayFast.packedGroup 6 0x2aba275c049032228b427582f30f760bcc2ef93690f060ba439e8411160d13ae02493690f061cf42ef96b5082212a60648a3088232e441a788d50a1d06460c88049059a257c1fcd3690f061cf44aa83f705e625ac4b489f90b2d0fde39e894d128a253c153c34f054d0b862d796ee832306441fb84911ea60b84179956285c312447a982e087ef064402496231fb60fe41fb92572c6a0d3cb2443f994b62a9455785e5069e35547dd846d15c20f9c54d43f78d361e24194c60d05e65032141c73d05e60a0c28742e19fda21ea0c8c191059b35ac113c4911ea5064602493690f061cf42ef822724da0bcc92b8283059a0d3c1f3819116ad0b362ef83e703222da2141c2832bf22d22141d64519f5089e113928326d21e0c617828285770d3c28742838e7a0a0c13c8a8708da4b92141ca331512073454e850e84f30d3c72b850f039a28ba113c22726d21e0c39e887105e608e692b82f71aba0d3c4424227a6d21e0c39e926b1aba089c115d3cf27ba143a113d3690f061b84427834f082205441e241cb88de13820dbc8d5036e11ac98e82f3129d06de46a81c9039a2462076cfb51f9e080475040e7a04218aa05cc3f90c1902de2cb81cd1429012602484f9016d02b630f83fd2d81012605680490396160405b84fd0456316205bd733039501261ee80b70092072c05c861d223102e60e585810a3a072cad9858110d64c52042c0ed036d012605680b700920fdc4eb4049815a182402480b70162031c4eb86431eea18443c1878926b219349ba8c0d199e167c49a858d0b124ddc70d4049816e130c024861d29a6072a024c0b700920664069849120b20dcc74e80830b023362024c239044e02dc05680850396160413c8d0b05c2170c2e880491d26039c05c404980ee0344024427984720db405b81cb010a066424d97331d260eac15d42398396160428e80b70986072c0cc85810d7203448d642278cfa02da0e5c0ad13ad06fe6cc92531b3d02e618882cc816f5024056c085017202b40e584f92b921e5c85686032e66089c0df835f0bb22ab405b92b884470b3c31e41cb8172072c21180ac819f173c067971c839702140568c51017230bc0e580c70446160419482f9095209a4321823926620cfc13c8baf0c161e0c3c4878126b219349138baf05064ddc9298ded1be23ccc6f54239859e176430280eb0472145a254c86104450ca60428c27015909e69128279058a278c17382df26310a0e49a85a12791088e0e58085015a065c16789f4839702141678283017102b627580b9015a12a42c08d6a815b02140e5830b0172088c1928321015a2ebc13480c705061a144254283863a571485781f90b8613ec1b68c45003d08e62e785c91e71088e4308d6a839702e46c18085039613e4b9995c7059e0a0c19441cb8472021411188490395088e04292f7044613ae27c97331ad5088e04282cf0446031c275826910922ebc425c60b0f1219342d18f5090930b3cb45929703f113aea78808484470c74857822284733b7c05c8239033a13aa11cc239109609a4042830b017221241f380c7045e1a165d78f5115f24fac49a84610d0921266b58581215a212c13f8269010a031c11c830b064a21242ef85e1290a2ea2424c60b0f124fac7a8864d236216842c3899d05d632da11cc9c7010908be167819d015902e604280b918a208e205cc0b908b6021430482391ea621442c0851d2d6e08bc1b983632cd6006442448518172116c11c860901623d4c04280c7024618244148dcf19d2065c8d8423990a202e46a08edf0471219e0cb81a102cd048e16780d3032e0784b948122847308e405cc0850172314443640b990da021405c88770b021474b5b886711351cc62c0873091370b3c06981970e1e2af408c4867aa062126433973281af131c00980d72d25078626395808173182443680b1017209a406385d910ee160428e833f2b66212498a806d266e078420d889b05ce31ec64c8ca518d656fc62d489ba7ee2d6c5cb8b8b2b7e2d1a20dd35d0b2d078697487830dc24d6420d964f03c121de304886d016202e413480c7250a30a4b2783a7874e165a3a9c7530b2d15b60ce80eb0ada12148fc486d9ad621462c0851d1a5a1cc60de82508d1b048c08c80eb094102e643680b909f235ac2c082532e7e0b820dfc295037d02e639880b907ee02e430487310d1a031c1fc86108173218405c80851de25b2c42843f98f1219341fc92848e631cc4436c0b90c7921aeb64851c8e6302e4304884b0e62128406391d88e631cc4430c581049a0dc411548519ea231b4ae692128e6302e44288085018e0ca4185873090a3021405c90af2d52174418e4731a3021cc44e5484b810a211e16790f69067460463682df242515b60ce8485023b03ac08e435b81a6065c7e242cb858a0ba4495422f88b634f40cb82cf2df5072e11782eb058902e61678085810a031c2ec86090172072c263868d0ada1604924835b1f8e478c16582e7179e16569bf95b485970b2c57984231e8d072e05c8085018e072c2ca856d0c86478c44e887705ce267c5e346e3a3c621dc1738cac8b2b049cab5856c839702142ec84c3039615b605c8ec483c3165c1e2813985ce319205cc12703c202e42f28139018e4d5430687890c9a1604856973704ad04e609c8a16883720a41e2889e87f30fe417382f32026) (ReplayFast.packedGroup 6 0x27548b4911f21961d448a44257a68605b2126c0c9018e064425e8637045717142584227a6aa161c12b41ff8c7603220e7c0c9018e0644628956b038b032498780c9077e07141158948838b031c4a4871b0ac2165c762915b0c1a54d43c08a2b24f223820c8c0c925ee106c0c8875f0b5a06440e685e50f2d064633e80c9032209e42d6859709e201242f2860d1f7248cc3c187890f02104419f8f51039e071439e8f69044e193493c94170b3e168c97983430b1609d40ff8203049a0be415682ab0b660a3c6f7922d13862c2a126c0c9009235ac0c882790b5a18343c182270b2e1cf497982030822505c7dc833f049a18e431485c51a85093630687890c9a3d442d182690c72093412985fb157e2342208c411044d09e620d85ad04f20734360c6c10f2f18343c187538e7a1ca681e93ea8d8317943af467d95ca0bac43e427981921c6cad285ad0c1a1e0c2cb8fb9261e06447a885ad0b2e3b7c39e941704f227e467a8aea8b5b0124254d2dd2815064606492f70322106e17092ec88170bac41f4191832235aa170c2f50f7104a60948b14845707349a0901281b3118485140c9818e032402480d90b5a0b841158c492bc20734173841b194a102c9398c8a845716b406c80c9095208aa31ece37143237822d6cedf01b20324af082e10456036406496dd039a0b9c63d834f054e143c3c187450c1a1b042d682a325aa02ec036823289535b741738ca5143231ea170c0d9019208e617a82e7119908ae06c80c90092312206cc0c900924da43c1873d05c218f4394822b01b208e425493690f1219343c1873d0d0a56d49aa82e7039a143c284833f0176416477a845b17e2324a11cc0d926d21e0c39e8a1704721a1433e40d9a6d21e0c39e80d905ce266ca3b8c9e84574e149b487890c9a0b9c1154239acee4da43c586bb0f121a743c186e10e7a08e41738a1718ae0734b1b850e8e533b7c170819b0c7a4da43c1873d01921ca43a982a709511d4e3a989e9236227aa3a9c2e7039a40f463a472985c2066c31e80c900920b9c65591b119511a169b487830bbe0a9c1738d0528ba31d21e1ce991ffa082c7d742e1a6d21e2c35d87890c9a1e0c39e80c9062e01241e1863d05c24b7417a82e7283a3d44a708843039a143c284833f01761eb4149846515be22f2254c4a90cfb0b9c0e6855da07a3192254d3690f1219344ed95b513b10a9e39e82a6878718f406480491dbe0b8696e82e105ce0bd445c42e1a6d21e0c39e82f505ce3d44a0c884307860d3c17041b5839a448a064c1b5019201245d0897d16b61574254867d172e28645b6813f0fea1fdc18b81970e1e49cc412812516fa183473684650f121e2c5c5864d0d762b8c1498bb28cfb12a40da8049174225f42ae8b5b174223d45b6834f13822d02254c1b507f322641758b18836b031c0da80c926d21e2432683f90c7a19f42cb84a90d0a4da43c1873d25f20cfc3c4864d25e656d4ac18b4289534da43c4864d09521a16ada8b568cfb18f406481b507f24da43c1873d0336130c342867d0b2e4bcc8d890eb16851a1606483f9033618f41668b568cfb066c9b487830e7a165c4fc87528c7b55ac06443f9a6d21e24326956b07f2165a2e8cb1105d62242254d5b5172628645b44411943250721fcd5b51ea1089e44282eb160906d606380c9044e01249b487890c9a06d41c58b9d07ef56d42cb438b84fe088a166d1b10b2d0a0e1679020845756d46544227844e4da43c0922700922bd45c6822b036a49cc5878f4316e508ae0248227171a03243f487e726d21e2c35d87890c9a0c5c95f81b5027e08ac1498b9c845709fc18a94ae844f032402481b5044e2e743d28596844f066c18a8e82836b0124a05419184fe3bbc76d81b50e5103260648c2882470d3cb538d5481930efc0c8822b05060bcc0648d6b044e021c17993690f161aec3c4869d0f061b8439e82cd12a608e4091894a859b35ac04382f326d21e0c39e82e7039a143c1a4812314bd089e043822705e62acc41e82f326d21e0c39e81cd0a12143c17a80bb067e0d242468864850708ac0c8808726d21e0c39e83bf05060b341fb838b12d10fde6b5808726d21e2c35d87890d3a1e0c370873d07ee25c411c812312cd0fde04393690f061cf41c5d0490b2d0b36166822a8507021c9b4878b0d761e2434e87830dc21cf451882cd147208e45178d6b0247125409142399e3e0e2a115c191010e4da43c183bf009208ac17983f7010e0bcc9b487830e7a0b9c0e6850f14c60d3c530422b810e4da43c1873d0bbe08e4115828312d210444b54283810e4da43c182e90e7a495c583834f0f7508ae11c822b010e4da43c183f9039230bc141427996a60d3c5b242398456021c9b487830e7a177c5188a33128a09e461784108457021c9b487830e7a3e2411c82f305ea08aa11cc08726d21e0c11c8a31146621742548a191a3908e639e82388953021c9b4878326b21cf45188a33056e09e41178a34877f0124941804924d906460638949032230a21d1c2f305d22c620c8c0490322177c51682f32a6a165a0c8c4a90092064451693690f061b842e88d6a871711bc270834925e6133c26883bf07160e8a2e8c4c724e6034c0f0819700da5ca40b38f7b023612547218e8689d7073452041918322012427596230ba258d4b248a192c5517465648aa51432)))) (q (q (ReplayFast.packedGroup 6 0x176caa495768f83133c3e047e789a21f062708f5f28f909362c68e4a845f093411747b9977a21623d6ca270a8e396a3cec06d265d1e5e0e681c9145d1dde0e6974c85730ae476847518b2e07343a844eb8eee13ac4ad4777839207444bc47518b2e07444ac4297852e3442342c34b169118f62a285ac8bdb117c1e645ad87da117c97d44d3a0022c5c17a88ca88230f5452182e9162d0f561798a7080f3065c03c43d19e0e3c621e6c3ed0bda41ba1e1c4d124c50d7669982ed17610d6e5ca940716d50b2e26b90e4857f51b42cb40d780ee035a15ac35d0f3906de24a80d3226506866408df4824700bc09340e7822a043c7ac40dd99620ba4568402f818e00ba03ad26f16dd00be06c8123005e535c06c819700ea00bc93980d880eb01d406c8123099200bc06981671812051c0d0843108b60cfcaaa83a680eb03640cb80d9005e048c78884c901a607840b383d1028e4f02017c0d902460d6c03a802f1a9e13242c182b51b0201f469f8d6902d20b2c2648d810a063d6405d80dd036e408419082be805f03640cb812307b201d406c8123099218741e6862b01ce140c0ef835b07aa00bc165cab5157a4efa017c0d902460d6c03a850303be039c304832f099218741e6862b07aa0c5c09f82cb1ef618443c1873d005e0cbc08783c2805f419408b84a1071a104419f850f1f1a3cd47808ea1005e5c32208c38d0c790f5619784c9027e059c40a960301760f0c9df80dc87870cbc0858317078616b21e6c0d900ea039c197835b0246132428183cd278605a407a80cb0216043c09e84d305960f241ea8bba879b0f3409140e780ea104430e80d90246132419080e700ea036409184c90c3a1894549464f83922522208c63b00eb03640cb807486531cdc5d54075862a01d206ed22513c6514c4d7407581b2048c06e807d045a0d6c1dd8317027e06dc22d858b0652450c87691c102e6025c3bb8074865313247ac858301ea48dc15a8454857f4b0487f81af1a1906de03e8f59045a0c5c09f81b723b2450c8e090ed021a05cc15f8021217506de085810f229a47bc87990d302e626a206ec4110d0a0e9c94280dd05f2193c61440dd86b61a1494283a70c121d440db878326d20ca406e41b78a061cf40db903c8ea313c430893a51ab21624a9543c3865e043c1e146e3839a165a342c3d9024516b67978e991f5e39347c3407981a201e22c5c85b135d10460cb80d886b70f5c091c0d90a06006c2b693fd0822187409185db098e1ce41ad41238b5a006c0e087ad0246162c1738c5d0a0633fc3e085e524663eec278834f18e9162e98985e51551048e00d81c124621b8c1738c65082218443c1801b03821b8c39e8f6d05ce4d64091930f18e5104600d81c101b21d4422d87970822162c06c923324e630222c5c5a90c1a1e0c2849439224510463cb87510f5a0b9c62e801b0382104427886850b151046a1884108f5b1d4422d8f5301b11e5e00d81c1281a2aa23a8c01b038218443c1873d207a1b8c173850f0ea2319419f80d90a060d24ac18e868ea3006c0e085030c221e0c37193a50b520b9c39e903d19f91cde00e94588dc7006c0e086110f061cf481e85968d831e2c35d87890c9a1e0c3708e7d052518f67c690431d42420479a45ad8a0655ac2b6458b8c7a36c22b6c1df0035148e871852b21e10c8e8f3852b2329036619180d90ab6140c29185551ea1148e1f18e86896f0bd46de40d98646036426285db0ada35ac2c19249047308e41fc40d9a7d6036425b82f50bca13c417381f1108503666b583230b064fac2b68503096e179406c941705d61834aa68b190f12080c1f18f510a46161c9878b1081b34fac06c84b70bca13c42b6832310fe223444c88870d820a3c235860d0e6e1e0c3bc83ef111612ec2448ca681b3162c17a858b27d613c42b6875f05ce506411c85e5051a036438d88bc8b170c8c9f58503096e505c2f285ad2a9a162a360d5a510fe21f44438889051e036233ec2f5116517361758b0a8b5b15b41fc458b87c2080a2b6d3eb1ad64da43c483230b062f7c7a883d9064512de3af867c883b13444864411a4664e942f28bfc877f0d2c683434385f226f2191c0c706460bd4191829103820bac55485e515c90c8e0638323052207043604323818e21f42f2829103822aa2050c4d701410aae1a7841c8523006ca0442799116270c443425f92460bd45c6424d8922242c23d422f845e15b211ecde50479089e2a38ef88443176caca41ff886a30b20e7ce9f2521071630f901c832317a451f412b896e1732064cd030441006e06480c703223144064930f0192187402480c7032207140ff824d00363f4412f8321039e4084095871b044d097e2638793048e095e12b8168844f1584063860d0f061e2413c864d1e1904aea6382472cc5006e0ff80c9003617ec817401b849a07fc02480c70322073c0e281fd0256006c8ae91dd044e285a00dc4c706460784069870f00ee04f40d08147003612541bc971c8257093402480c9018e06440e781fd04be04fc18b86370bba17f430687830f1219343718279052204ac8ae42919326278c4d1412b8c1a1e2c35d87890c9a012429e80ff022e3f7c15582e7051a0b1414889e102564832155c59710ae33d43f58f99052509e667f936b05ce346a12fc13f09ba066c9888f5307b6040c12f811706ea) (ReplayFast.packedGroup 6 0x4544847850506ad050e057918301560e340869099230a59d44aa96eb1cbe437c3799669211e49140a1923c82ef44440bb8355887a462a0bbd111230e02bc8c180ab071a05dc8c296eb0dde1bcc331924501be44a41aa813f02a6056489f90df005a025c9d5435581560e348c296eb0de6491406f9129015e460c1aa83bb077a2afc86f435581560e341db84a3026d05de8889187015e460c055838d06aa4264013844d08f2195497180df02ed11e684c805f1de659a4847923d21bd11360579183004e02ac1c6813f0efa437c0af8159227e44a48648386815f02ac1c683a90756462484c9185015e444421f918712aa5bac86f86f32e7e49140a1c15912b102be8c380ab230a0eac84c83a923120e34057973f21be253c4aa40af815603c489f9185230e0eac84c83a923120e3409f918b087602bcb72410994ba437a055c143021a02ac084848b01ee44448c292b112990e7632c8277a746463212ac3bd230d04260a180ab23060d542508109021a44fc84c82770286043412a4277804e026c21a805b0caa1bb43b2918484ab02ac95841438156460c8c4891521320e7412a8355028634f447480eb2de64a3212ad18906aa050c6ad83550156050c48a9183231242641ce802705da0bcc17a844d0dfe160486f851d04864e3c8bb9173013a095402d865d0d8a59a413b4143a3163fec30491890156460c0a1913f09be11e48c24143820a03c484c9111073a10f446840ab808a461405581432312462c21d86e68287043484c80ab01ee44444ad9184815702ac1aa8143021a246c1ba848b07d21c6c0588700923710d48c286fda1320f2c86f9187123625520bbd4212251050e21a91852312050c84c81770796437c4a9918682ef46141cb918712a65bac86f86f31dae34b433a913f027e5b948c54143808a018a057d2d12dd502ae8c28355015e02a40559251222244a40bb86fd086a037c97a92450d2a247c8c484550bee356c4af9099020a44fc1e590df0286025c9d6495f8cb60e5c77983cb21bd247e0549111015644a437e843501be19fc331835524a20eec084810d227e426404d83cb123e437a37ec0a92222461402286fd2312043484c895ba31a0e644a6d67111a12436440918e8dfb10fc373c8d1072e256a090d6b702411a06079909886ab25348c19187066a0d548c2918b0d020434958848111a2110c4864681a31646142079189071e10ec60f88d129ba44fa1aac94d2306461c19a86fd081e0e3424a918901a6297486f802d077a0d5437386810dda197c779909901e646147e49110929b109c4a6495b80c642624a6d18d0c3614e455080c7174d1bf64a69184846f08dc37e454384f6048c2a14953872e25524a6d18712a644fc4a69189081e256c1cac3952319256e19b8c1f2315256606f912892a725347e08953079224724aac3191de5254e8c491831e523b1c078918b2252444421e8fab1dc525361dd84272306043484c840f021244fc956894c929f10ec8c5494d8136009c02d91850cae19cc89e494b820a44fa053c0a701e64442495c1012221249e84c8925a30a246e1cc918c92330034486c0f7222121267818f010c5515de13781c90aed20f622f92068dbf21240f4c5c926be1604b99851506ce0f2c031808903d24b9c11243118dbe20f413285d906220224ab946df89924fc4132807d0b02176414392c10dbe18aa132c19704c90d4628686b306a11c463888d929217066c2618edb24823a5230cc2d50c3123ae17a88ea90cb219484a4479887611e2482c4d126763c6223cc38f1dc61bcc33d84788ccf199c179882a8ee701a43b9490383be3ed447dd71b11f65c64ab38a4291ff031c91548fb94225c64566487990f2436247bc315011123ce06385a291e3176430e957291db13e42fa89510a75239e0e0801a91c30c0477348d58ac63352468cb3705ce312a465c0c72bd1169624b86128413169458d41b183b6076400f40b3836202ca103c207042208248bc4207a152081c84d48b983d6465a458c05100d64b62456c0c701af048c30183d911622b8c06b41f5808e010498a40d782460f6406988b10a0622e422d86110f061cf406b81f5067e22b20fac4c7086240642e9814703ea401c0b348b99e1e2fcc06b81e5056922c628181df0036275a17dc4c71e1e590482c840105f522b628792f90382165c00d88ab85da07344db48a78f2e40b2435c2ed242d217685a90b9094e41f22a1c86b0a8638121cfc85d07220e7c84348a588ca5362451c2f51161228675883c4913f0d3c2ac8ed090931764424489b979a0b9c57e489981a65caa446c54709de14c2443c0c70c1915ae1cc856a90ef49cc9a88d2c801b4b8c3768443001a4ed2436d235036521ae2a18b2a90cb3cac80a486192fe263242ed1470732421242dc30f0111215e8c990c1041247c2428cf21085d213e90e842e909315fc91747e58a36210c3f2425d90924ae20d3c1a704ba3b22425c369019e1452132c8fd04ca212a042c5d90b9e172427d8084883b133c20e484b86e2007c0ed8e9a810b18145568085003d21260fc82968a37160427e81d90a35210e2e7943d24391d0630f84bb0e810a5e3028296907b175c30e96c4904b12fc2488761243a0d8c215422f833a12147a9822e866315e4b3f833117ea48a240ac81509fa55e240ac8fd1e463cb23fac3fd0c3e)) (q (ReplayFast.packedGroup 6 0x17c1d6811101fe042c92185172e6618a4b94805080bf00a428c8039091203fc921405182da21e201cc131005232d402480390de2014201cc02900c20eac28c95c909fa02140fd40298052403437880391d263714244900d08a203fc01892a880a300c45d3403d8bc2031c05c403180465bc446b4029875600a2016c58d0b122852014c489003203a47ea4023805244fc01880f9213224940169101004601c409f803d230e461419b8051005244fc0358fbf1f822554b758bff21be1bdc32981550cbe44a402f96ab014a027431f80c522ee070c0b09151007e1e3a038c03d005244fc0189187230a0cdc016910101f2426407e918912a60e5c86f96eb17fe5cfc3798673230619ecb718415077602a423b403d805244fc01880fd230a253c8c44031a30a00a489f9111006200f421f8113231100f60189111230e461401e96eb005244fc0898395231100f6016910101461bcc92293b5231500c68889185230e00b488090990046042449396eb0de61bdc922865f21b65b3a014d18b02ea461c0169101014e460c0188029007a01c41c683af2132461404d805b0cb222c2038c029014e460c8c3918b02ea01ac03890df011a02ac84c804b073a4b62055c07102dd023604d841880e300f401480a72306461c8c5817500d600b48808097077a057c038403da312023438e802d2202462c0539183082a137c055803d08e502ae21d9184811b029c8c1918b0dda3b8c8c240298052023484c91850156462a046c0a7230646140468ad515424632014c08d005a440405391830062461c0149099230a4ac40904029a30e029c8c18335231600b48808029071a0ebc8c29011231100a60149111014e460c016910101be02948948abd1562461456088d1071e04ba06fc0df22e609848c740df805244440789177014e460c8c5802d2202461408280df025f04048c44105805a440409f814b1252437a078c25b231d00a60539183005a44048c592c901e2426401490df0f6e00b488080a3071a054c8c240f1a48a196c04680a704ee460a053c0a7253e249a053c0a7020a46240788159230e462c0ba802d2202012c011809b00b6195432d86ed0d9e07b433a818f231e461419b96eb070a13342c983b881e3462c0169101222203c484c80230136016c32a800d230903c60979129020a46241d480f121be5cfc1e5815d02122344240848509163a0495583e8825f04148c4918b230e00b488080a5094e04bc0a090990d164bd40809111276a4612082c0a7231605d4016910109be0414011838726363eca053c02d220204fc0a580a680e301c49c6416f8f6e437a0afc04d009644440acc1012131054e9da84430d0e1bdc3b24137adda491c77141218632016a078c0f122210426b3a911081e359d4014c02d2202028c0a58029259219fc92286530cce031206fcee32bce1cfa057c0a3276902ae21d844312564622054d501052100b60169184807b0e6c8c6402d815e460c01e9189015613741c780a9081e00b488897090e3a00348c5402d815602a4057803d1e52103c8c19189071e00b426e80f1292644fc89480f32132009c04d805b0cae196c3398675227a2e8c1dd8108815300b409090df01be02a488840df81be02ac01e9189015e460c1c7843f026e0f844684137807a036c228412181be00f48c480af23060e3c05583e10242037c05583e1015e01b41f284c1007a46248c1838f01e642641e980950afe2b54101851f1219037e01e9189005a297486f918701be4444079815281bf461c0168a5d21be02bc8c183bd007a46241c7843f0eca0edc37984a3248a037c09b9128815f00f48c4802d230a5cfc86f9187015e054e84c894f12a502be0579185007a46241d580f30243444421f845111a102be8c2803d23120e5c08240a7ae7e437a01ec03d230a00b4086918b014e460c21380f72222110c37e8f66814f02ac274913f2316043484c809b230a0e4c013805b1232195201ec49b015500b60579183005a437c0af913f02b244a40b780ab027e137401e90990136054c0c7403d821a46240579183005a437c0ac91290156130c8c2838f007a0f848c380f3231612cc228843b1a9500f60579183066604348c48051005a437c0af913f02b244a40b78067007a04fc05580830242090c7eb915122e6462c01981a51dc61bbc053863e824313748bb809f031e1a549818ee3231502be01690df02be44fc0ac912902de00f409f80ab015e041694f9098815f461426e8fbf1f82026c0c786950cea196405791512e1e074c1cb917723121e3c27340af8e4a068c12091771e2e45ca016c105227e02bc84c8095005a460c055813f09ba3efc7e081212312109c1d484e723160f240ba8375031e461428185130d2a4634063908f0db22a842b54121827e46141cb8ef30cb6462c33a96e4820b066405540af805a460c08683ab01e60414090402d805a025404b894b213100b6055802d231202bc888810d027e137484c84e9227e399c0a9c39d0d2902be057802d82a6444409f9185071e095401681770d01054e1aa81530de64cac8c24153827e02ac26e92450cea037c733912902a644fa0bbcef3012a1dea0a1c9af06b502ae0a180ab015f03dc8c440ab828603cc057845b076202aa054c0a90de9050e8889187015e460c055838d231a050c8c48177007a00dc02190df2132) (q (ReplayFast.packedGroup 6 0x1a74356878326b20994b56880d101e0a5c63f84a121ae0e0441e925508920d041a680a302fe096c1d28bc301b602ec029811f059e069212dc38103d614cc10a82130a62096c02b84f725850a5e1078ca304c25acc62781c3193a153c2f0860b0f064d6458682f511820a5c5608874852f0984b568c4f068e0f6463041c3841e086498780b10385099658681c31336070410c81c714ce0c4402482771945098614b8ca3189e266c2b382610c220994a0e41d5898a0752132c7890c9a131c14b8ca30432313c4cd85670bb208f495591a504ca328214bd68d1f1e30e2130cb0d04c2328c176941f2aae30e2130cc4f08ce31fc939941c8433326c5868261041e328c1178c4f0ab6507410c80bb0346065c7ac8f9484330bb461c8c51194a4da43c182190a1109861308285841e328a13bc2ed031e30e2130cc9b045e098458692f70345098664d8c4f0ab631841a48b0d194a4da43c1873d0432143a12ec1a30c12090464e8bc32e421e0c9ac82f314ce09742c087890c9a1b842b18261283e3c44132cca52b6a327a130cc4f2d5a5acc17a88c1032e09946308347083e21d41e280bb0f3909762c096af2aea4b7cb568c7f058a41ca12ac59b07d109060d182550482328212acca3178607ac11e941f1f3609fc3c08343295d090665189d3178508be586802f034508660e6899a841f063c0d241ed91da42b20e1d435161904862628120834b2c340d1c2ed1871063e16a8f450c2905beb0785a082db148c87a415f9d4205768288393208505660cd8d6a82ab452c8a483932111054e473903c829740bc31d414183be0a42097c59103161adca51412b851a17b2094d6d30a2d04860f494d282132f5465d4105974e27ec1c089ce81e32a3c4e440e9aa721adc29740bd94a225844a381d1130902a6a958a13159e071c5d0408591f64592038cafb03d625e2030c0bd010a02a45c380710bb24ecc7a88a4111e216047e5973b17264b4c03087831ed2486c38d8b78817b39fc5d9808516d201c405e82bf01d20cfcaa8957516f102f65d980c726d21e0491380a9170e4d3405e8b9281d32ecc038858125be0afa05ec0710b022ecc2ec88ff05f20224b318f50815301c42ec80a917264ecc59a8581148102a60428b6900e24a142c085d91ea212f49248bb31a6e2b045bc40a5897615fc30f8efa80e34dd40388b9d014a2de40428b6908c24e6c3c1935901d22e4c7b28123054a1e2c35d87810e2e178c1f687f1112a02f40548bb309a256147329449088e099c0be911a80e302145b480a516f211845ce939b0f064d64a758b570bc601c2074cb9d014a2de40428b6908c24e6c3c1935901d2511c5a140e9814a2de40428b6908c22e749cd878326b253ac1f08b56814b2e740528b9326ea00bc055c2cf045d029605280c7010a2da42358b9d0c221e0c39e8a1916ae165c97c833f243e501454040a5810a2da45ce802f010e28645ab80a5067e4a14a028f50814b02145b4846b173a00bc0438b40810b3d440638085173a02ac0528bb28157131c30e94d3250902969b4878b0d7602ac0528b9308ca5462042c085015749cc5bc4085810a2d5c055833f0692560c73740ab8bc6037a052c4bf014a02ac5ce80e91aa2487c44c833f01bd03a60558b9d08f648ec19f8bb30bbe037e2cb80c5818e3ee2052c0c5014a037c074966108465abc8c040e9818a037c27c80850092029422d847b209e18041b1812b209a031c7e5906081bf02945ce802f010e037c23d923b067e2ecc2ef8fb90b2d037eb308c2f2845031676f84bf010a031402480df08f60d8c1c481d91501037e052966108460da43f29180818b2e9425f8b9d20ae0cfc44c921e814b02945128b86814b02140528bb30bbe02ac5ce80c5010e4dd400d85490b2d03160179374815702140248f5101562a0405cc1d903b62092055c085009239fc0cd84bf2482076441240a5810a029444a923b16f20fd405587270f0a031c30840ab96ae165c094922c814b4dd405280a9973a029e97b802e814b12fc9ba819b1e2248ec5bc83f50c3a02145ab94d30b2e031c30887831ed248b409292e0810b3d440528085176502967a885db0c3a5b1473f408d818e44da042c0c726d21e0c39e85df0b2e02145ce903d082e13aa042c311250901c60638597082e39fa030c6112442021c57d405f8b12561a02ec04706f2124c007402d805a2872028c4c109860a4201cc1fd0bf64c8a014c0510de204c4011807100c2021c5d385290072017c01490e88073014414b80390b3206c4114402980a200a43788061010e04c40118ba70a5242cc0308051004604c43788087174e149c152838d00ba46aa030c07100a2008c1528029071a42ec02f806121da01748d44071805208940288039052e18142ec803f1d2637149508aad0592112c39283b080c3017c01490bb00a21bc401c8503071a06bc9c7825d21da47241ab91d680bf03ac02880292cd200e414b86052c860b241618dc519da0a540ee82850086046202ec72f00b90146aba8fe1007300e418e95c506da3a4c074893a807332d40248131082204c465a804900520dc499897330b020cfc1b692b909da13e45d381f90e6201b401c93812a060144107871b1ca5014650f8a2313ba28042c3837f0ae100e60368219047e14f450f8a2313ba2284ad34029805232d402481310072) (ReplayFast.packedGroup 6 0x3da4033806b07722074410857904770f7c10784ad10164cdca7141c7838e08ec1dcc2e7083108ee3e282f30fa5071ea7185811ed2019c0358f110c86071c17388051b7e202a0e3c06700d61122032c7831ed21b841d1832900ce01ac0e3802f00ca08b411d857507720f24a71843b1e22190c173844887731e0c194802f0db60ee43fd8839102201a603380691bed0ee603287830db60ee403380690fa21fdc6fb87d28773111c3c1423b843a01ac0348eb92b4e1fac98783b880cb0ca40178783089601943e482e91021019610e806900d63ae4032823b0f9e1f0c47883bc84770bdc17987ab11e21fda032c23b0dc201ac03282f307821f6a225d3ff0f9511263ee8dbf0fc5071e1d18783038e108610e8e75084108ee3e282e70f85071e0e3823a88330ba43e1423b8832165a0e3c78307920b9c35e87bf088e1f140e3823a888f0b9c370843b087b0bd43d7443b862239f4401441988324bdc1dc442785ce208211dc06500d208ea20cc32900d601a4738825a86530ca420c442189b6206220cc6a70fae0f4617287d28793204417387e887730ee441043a38ffe0b9c3eb432986523e441d143bd85ea1e9a194c32904820e8c1de87e305ce202a1ded58b092e127c16a875d077a0b9c1e843bd877a1c9c37287df0fb20f243ee43d1877a1c9c3728805100e20041e4c4cd107a49343f543bd80ce01ac6df921b10610eb699b83ac87730b9c3fb43ad85d61eaa194c32907471fcc173881e8653175c19482e3266e537a194c4af0bae4cdca70422185da0882128cb1d04430b9458241c985ce0bb4618412d824604b4179825b0f060ba439e896303920d0a096c3a3014e04b2059c4bf03663a8c059885b29a506ce7519273075903560938b2e819b2b8c09e40b388fe033475192730166049a066d27309a502ce24085fd0c3a0e7c75183fb0bb64a6c68083bd24920f241289053036602cc06a80cd07720ca2059ca970bb617f430e848115be011c81f8511044202cc6b4811a8793120430e929b14ba21dc56f43bd8bfa18741cf8ea307f6176c31485811b0a40fc21543b98bb6007c14c8e932bdd0ede9cb8252875b522c1d2c0d911b50e7e23e839f25960e9407983b0874b11f4228439fa4e611f43b3839f05220e94ac584d2874b49cca04439f873e0da41fd8f150bb61d1c2fb92731d460da4269812309510e7e751839d8c3a23da1cdc06304490e564dc885903122822003c0071e690e26167940886af0c44a0441ffac8e07fc7074351886a243c268835684c70bd445f41338f6a16bc155404186ea0dec02087068103013c131407180e22e9203fc07f02660202151c1cd069e0a8c36586cd0d360d421c3c2e71905036e14685ef24f2547415883eb01b61152184c309006b00d4031438588c606421bfc2f505ce23121bcc1eb1ec50db657a80c111510d662a085451cdd031606283591dbe0d6e062835911ea50221acc35b06b21184a28435b818a0d64230845b1ea6506a1acc0c514ee3c9a062c0c50b1507ce17681f2818b116c062835b06b2131c433435b81a60d66a0e84651e4d031606280d3281103161b689d708b603141ac835b00920da40ec81db109d0db6435874c818b0314210835f85ce0bb461a40c588b611942f180a105da50dc68c9059067e03121add37108ca4e0a049c35b0126243c17b963915710d6e55b82f7121e245c1abc4cd1241024e20e82f701250d562aa8ba6834f08b40d3434d88c61f9a1a1c597018e40f21a0c45d07a10cf613988ca86730c04ad7433788ba3aba19ac4c329a50c762f196b10c1505561cf8154855f17941574177804205da18cc5e311490b2627f833c858b158461242c380c22ec214bd2db06710a162a6883684ef180c29f40ad8bb602b2132c99112cd096e043936884ab0b9c050424181420866173820e814352fc0508b932ad608f2050c597014252fc8bd8b950b360952050c97115e608645ca80a1171a33d45c7823d0b02166c120943f1e160fa2120c0a1171a08645ca8af319ea2e3c27c823d0b02145419f97210f064d64aba96ad16e226bc929421981422e344b89427171e161c0508b8d047a0dc457981eb0a9a07ec8d340a195e652fc0178b9504ca2dc410c80a10f9a2e5a050c5d70be2090413b8b4f09e216246cd80a116762dfc322825b0cd22e3a13bc23d098a36045cb820f06021daa10cc24116e25ab410c8277169e2cec11e8741297e0b5430c849f247e25c45c78b971fe21d8a10cd6ad09e252fc4fc8eeb0e76116c3478efd043225c213bc5570b590996a5f802f0eba2e52130c8ed2b8d08c6118936e84bb0d7c96f425584ba2e5c2ef82550b2d0976628941c84ab2e4c04382550b124bdc5cb425b867e0d24a988f2884ab4e9c30642418ab225c210ccec1171d06962ec91a4805b28740168a2082ff05fc6508219034a2c32107c28502fe328410c8b0d045e069464d417f82fe09041078ca3045e326c12a94732d590956120820f194608bc64d9553067e4c3c65295512aea31fa117c219045d09064cd8c9d04322c3413b8240843308f4b468c392ad6068a0e1c5f92521068e1428b0d0386068a08ec4890239070e6508087193e4bdc2ca8ca482ff08640bf8ca1161a0bd4460823d062209520d2c25d133505fe4cd820f19460984b598c4f038632742a785e10c161e0438b87890d46))))) (q (q (q (ReplayFast.packedGroup 6 0x15841de8f50825334bc09a93da80cb0a9406a9532802f04ec7c780652bb60b5430a85c30af21454094801707b20dda130c225251202220fac865012a06f60bb911282ab0d44487841d122d005e00b92a117ea23f435c413b93ae0196ab58065058a17242e184f929a618540de82d328be04ec2888c0f061a05546be413b8b0214741b88311223207d435c4065858a0c442c081290d521764b0c832300ca18742f995f124f50196b0c956b10b641a409d83dd0c26019209dd619093e0984032c6a9253e55ac18785810a2e35f403280e302750c8eabf93a0803f13ec1b885810362007c0fa851c81ab55ac06a42c5aad6502210fc06b163d069e33e8afe82e71824162860d0f0249e41738173226e02544cb9267177d05ce5e0899924ce32420a4c145099a10620a2c095161225b47738aee81732e942ec85810dbe2cd45a9804912ea37545c181db20721e0c9ac80b916ca3bfc59f814508c202540ce871b059a2ea20a2cb651ed24d645c18b5324de02ec0a28891029a05240a8819d0936449c86e9493150505160cd84c3028905b625e9503068902561c38b7480cb15e4260813b10c215e4260813b17a2154c3588579098204ec0fe813f0502466c0b683d1045a06040258021012a01bc330844b00ca099c8d341558af2130409d81fd0a3a145435885c30c2a4994081811524d241ec5e887ed01c621840aa83810aa60a040b990cf1f4e15bc8ce81a7235d04ee0fe83df043e04ec13289f105020cfc5bb87ef24d203c40bbc9bf064504ee0fe83df24d204ec25e88570ce219e42a9832316ed04ee10f9068820b47c426f914481f3275caee83dd0966041438d83df1a7a128407c80c7153103e6082826509fa13ac2bc84e7096618742ec90d32dce476407c8d2f2542011c064832706ee43cc3b483bb11e204ec0bb8f731fed041638d84fd09d6139c98784b30af20f7c2ec838d2bba34f425084ff032e0f1c1c684a11a7a12b41c680c7174e28244fd81052406149c8cc44ffa61e15e438d838d09fa13ac273879109660f7c2ec872509fe4cdc47895b324a259f437d80d10d7113fe1c684a11a7a0cfc1e384ad018e27ec0828ba7131627b44bd91990a4204aa256d201234212b490743c7871a187427f96e70c564a8402383c689ff031c2a98ba689fb15e495a851489d715e494f85150b8618742ec851d0a2a173cb8a44e78af22a9c98781f889832a5cb5b851c8087010c25744b38af23c446b544af8c3a55da256c52b250d10369508d2f0819121663d95b518e911fe19f8431a83647ec92a8f268517174c14592a5086111f616789d686af0d5c4eb447b8f1219341fb4479a922494a055c5972b6a3032035c08700d63a8c055447388d65142055c71b0155119e23796ac88ab076c9af80488157021c23380ab010e18449b4860925ee1152233d36918191156a018ce881034944ad9829880cb0194040429380ca0a4a008c06500211136032929888970194957444980ca2aea223c4e70e721cb2155d1c9221e473a151c34f039a0a8c2d885b30a1a51ec155443da02e34d221dcd27130633e2213cdb71b3a365c7ab8da6884335141a48684882b18b420a441995e22e0c4b78ee716151056a34872084c7123cac540a7814e07c439080a704c610541ee8702837b15e40de441587ba57746b34263826e07c41318b39261e358c2f08a8d04fe09947cd878124f24bdc5f4828d03d60ab417c94af11d5098e1ee81f0840b09e43d141f1970e0b9c64a4137a97252ca053c721082a04dc053820508320bb461b40a7840a07c417380a7191d07c60f882050832083c17a89990ac6202418b861d117e44641888c6f18be11ac360861083e30814a5881f1034a130c173826283e31c241738c8f09e207c44cc41378e4204dc64b841985ce081220ac721040a09e6179884c840b04dc59c8b8912de158c1028b2304e61c2434142059712081420792f7005e2e041b484230b9a09e2102cb8916be081497b8af0840b019418b896f0ac61f84b9087890f16193435d871b16de118410280a10b9a0a4a102d3250b9a222a09bd5f11d6903e687e820504224682057c7b721da018c54b96b7006e45948e4910723b6473c05786650d2a03e48ec810102263f948a19041012e40dc415818d236e08b418b828081f30ccc20a838f026e307c88a80f9228502be98192f51dc6476408080af22290f4685090cf0a56435201cc5ff0b6e171430e8038879317cca4443c185ce27ba1dec60f283a1e2432683b90b2e0ef417588850f521b021ded73716210ee630787890c9a0b9c678875f282633d41bf43ad805e12a21d1c5fb007b00f49544329a66e35aa171c5872a2d096e2f98410847717cc269423380fa08ca0e3c54729e506162ac82b880cf061426a84e280cb019c1e8806480cf0bb4032c32900ca019c2f287d105ce1fe2032c32900ca096c11d81c70fed08ee97b83a2838f0ca4032825b084d01ae062861080cf0194443832880cb0e8c03280670f0610841e4406985ce0b0a033c5d90f063da4033806b00d2071c40e857907be083c3e992f7077a20820e3c78305ce01a42ec83290c120b0c1ef92f70f060b9c05082e31ed2019c03587f7095a0eb43f140699ed21b6c0e383b904760b9c3e880690fed08ee2c085d900ce01ac40e823b10410ef6256880b266e10f21dcc1c70bb2) (ReplayFast.packedGroup 6 0x18840848145025639bcb148cd082570514314812b04060694668412b828a04ac132815905d215641738b47145e2ba42c1828f0269051613281450c5218840b98e6f0ab205248b14173821218a4310962919ad051608481451cde005c8b186290c4258a445381df1d7d05163148621028a534c5f34145828a080c62d4145828a05668b186210c520526a698cd6828b04ac5dc8265028a16242c18797207a1cf43b695eb14bd05161328135051a2c0a09ac5eb0c5204d40a284f10b12520a0a2cb33076a2ce42588e8b07d610844114135839a56c2095d17b021304242cb82e718a90426b4c8cd7018e4a9c01e956b1cde16549bd40f988ca0c72068c089066901463c88050819300f49b240b988da119a053d60b00c102169b2808504aa08ba042d365010e514450c80838392094201cc0390c6d020633b92191b8101d608b80ae807301d41ed803880eb00e41eb85ff00a2020c10180a70be617ec5d38075007235842fe8dcb010217745b080b9010a1514951828d053e234c60340b9983a04ac70140a78be617fc02885fb174e020c2fe803901022dec5cf85970c7a2d1405383e70585029e2f985ff00a2165c0418b9f0bf62e9c01c8d6117122bf42a08587014e24cc521857712f5029e3ba8d7916b102166b080510696151466395fd0e1a54747e34083810617cc01c83df058656342f983df0586187419a83c88107020c9dd80388107020c01c85f30c3a02142cb8adb066a24f2042c5f30072358404185fd1b9617ec5d385ff0bba021457e8b8916b233dc4bd408589e6358405c861d14b20cd44514083807235842f985fd1b9617ec5d385ff0bba0bcc57e8b890b2e13cc9dd8b59076a086c58b40818be60204aa28081007a29d2040c081007a5142040c0390c3a020419a85f31211020601c8d610be617fc2fd85fd01022e9c6e58b6b17f6375c35289ec810317fc028c03d024d00e62ff80510072049a03ac4ef09e63922028c5f30bfe01d402882c301aa096a028c5f30bfe17ec5d3807512f62bf42a68051148609bc040876f05c61682040c97b174e1ba4760859680a317cc03a897b0bf62e9c2a680a116d617f45bd85ff15fa01442ee8b1701022e7c11d86431712133475384e105b61cd436a8ee681032c5c14783ed09de2c4c3e38eb316b20704269876d260901d610c85f3082208ec03a80850102020c02886430be659b42f98f250be617ec5d3854d0bfa18b4a1280c90df2029a064c5f32b120b9c08440b9851a1bac3bc87590e924b1c7608a00810b17cc2088075062208ea041c5f32979020604085f31ce502062f985ff01aa0f5203ac0750be64f5203ac08100ea17cc2fd8ba70d4a020c1f694bc810717cc2fe9424810317cc2ff889a80eb17ccb3640518bfa17cc02885fd0be6050c01c81f280a30f040a1404383be021201ed30f0e3608ac01e8039008604d4ab581a50dbe187419a84bf00a2076c4e680830616020435484ed03821584062860b01921e0c3c493590d463d44a0d807508261de479393eb23f60a7429680b88103176430e833f0a220ddc040833b2bde1774064c0c50c161e0c9ac8430810708ac01e80390086069425f861d066a55ac3bf89cd018a18e430885c30f061aa49ac847e80870f6c01cd2f7008600e481740438c7200e6115803d0b861aa430e822b007a55ac2e197330086160406481d9007217f40d281350c5a0c5c19f8083071a0d9c1b492b9014e132c06380c5027e065c7ec8abd1fbe18443c187890f164d6432686bb26ee5ab414993c8810708ac01e85fd034a1824068822b007a170cb998043152e17f497b863b064229e2021c22b007a55ac2e181a50b02010c12780830d520f3c1f440d1884a1282041c1350c5a0e3405385fd010652bc1968183283a1e547934083826a18b41c680a7045600f42fd92f70bfa187417c80c7018a18443c187811ed249e404188f12232090406381730b2e05140a4903316ce2d22041c03d2ad6031c2fe80c50c221e2c35d813525ee17ec3c092790f063da417c862d071a029c7a8941d0106165c0a28ebd07ea39b4448887f05ba4d82041d2f7007a55ac06385fd018a17ec7a885dd0771010e115803d0b864b14b99403d845600f44788d6a807b35ac62881350456012469781590bb200f42e78e93008600fc0cb967c807b04d4115804902b2176430e80830f2600f4697861d047900f60cb822b009234bc09a813d007a03447b0403d845601240ee81ad01f21bc401e4083832e04d411580491a5e18a4920813d010640a211ec86d081a492a0accd6b02b208ac13c8049047a04d426192410106095a0acc159047909e611593bb047b35ac06385fd04560e8c25985ff0bf604d44788ec5255208f49c882790b2e1eec18682e9161244e4585430d946e28d41da831884f3031c13c82e7051a0bcc1f793c514d901d686b8ec300e908ae063822b061a04d431d82f9065217742fe85fb018a182c12087812b7605cc93c814886530c340a542438486006a191d3fd003508ae186814b04560c8c7a98135033647dc03b807d098618742db844700350c8e1eb856c861b3144115d2f707590106a9d8040826b04d497b802f0c6e1714b3d84a8827700bc5164135826a55ac07c4135826a176419492f70c5208ac0a54135a61e031c0d285810e36176406293371ac20c5c25d863b0616)) (q (ReplayFast.packedGroup 6 0x2122023c0050bb2175c31285a72a5e011a006c0050c4a169c00385d90b7616dc2eb80ff001a4082029c0050c4a169c02985d720ca1764b899067000a3ff4832859d000e16ec2db8537201a3ebc1068a1680a754bc00286250b4e001c2ec85d7022e011eb89902080670e3402d4007800e001431285a6804f0db45fc40258a820d52003c053000d003629a9712800f009c1c680071d4200341d48025000a400c7da80330caa1bb482883a920860ccc1c6906b0706110c79a81032041001e013800d0b7616dc2df85d70b7a0f6c0e2844f0c6e4194062827b000e3ec2019c20b2d7d009e01a800d1d423ed401380052006082c2ec85db06ea0f2c1dd82371da900960128e8d006639da006c047001a014e2ec85d72a5e5c4a006c0b7071a014c31386251d420ec40878849001a040c79a400da0a20014801809d2d561954006906a816f03b401a4047808e00142ec85db0c4a077c39b8c0106fa0f2c1db40539d0a40840028ff30422285c2ce9024803b27b41a789dc800b007400280350bb2175ca9782bd1d425adc8219051071e5d54832401d80a6001401a801d0c4e17642eb85db0c4a009c1ba83cb077602dc074905120420e5c83284a109d21374087906b1f1a1d6c42440e9800a17642eb952f0579009e02980e902b9009601380251f4903b60af80e981d24ebc74840e987220e6474640b79daa3b2c1cc8e62805b1c7c10940078bb2175c2ed814319de38b40e68dcd1c05001607480ed05060014a9781fc800b001c0168005050616ec2db853b029602da076c5d70bb204ac00380ec82570514003c38d003a189c312812b054a021c1419021025e045c08a810f02063a847c68007109104ae1ed85d9024604ac0508a0505e62b0c0028e2b0ac605246dd412b803a176c01c8c090bb2048c6e685bb0b6e16fc2de95bb038a04aa0a4c5db007217648108321059e40d40918c10828b00142eb841081db03b47a54135998632fc2c48cba825f0d6c0639064825717642eb854282130c9c1928ed881db0b9c5cd401d8b7653a400e40e9850e0014140402d8bb2175c481401d9cd6175c00e85d92e2600b405bc5d71ca641c2016c5db007200742ec80c720e224d407493891f6a02dc076812300d61e0c39e8eb70212165c0e6802c8213189c31285910b0e4be45d98db5067e07441e9823f15c103b608485910b0e393a05bc0c70bb600e483885d9016e04bc71f40b7818e4e247da85db007241c449a82690c4e1894091806b0f061cf405b92f913f20cfc0958f0507a503a600e85db0072031c838893504d23fac07480ed1caa39442ef868281db176c01c85d901da04be5928e4081db176c01c8935018e175c091806b0f061e2439e864d13f204ac09780ed02de0b0a097c0c7024601ac3c1873d25f20cfca02864b05e65cc2095cdad119636aa076c93705ea2672074c5db0072176407485910b0e393c5d9812300d61e0c39e81c7142d03a606385db007217642cb8109024601ac3c182a701da2ad407440ed9b5e16346d840e98bb2176c01c810901d20fbc0764109849a391a076c5970bc2031c09184ef00d61e04323829b246503a6711858d1c4100769df801d02025ce200ec01d000a17642eb85db01d2042418b871b03be04ac01a82bd1d4203b47da802511f602a4017902113ca25cc7ee846d1f1a0bd46dc81928257042400e85d9000a077c2eb83e30ada2e9c47d8f931f6a149c7db410981d2007400285d90bae077c16b975900463e741008fa281d300142df801d251a0b3c140401d821203a40fc8015003a12242ec85d70bb600d415e837b02bd04262db85bd03f2005403181fd01d64172074c00503fa11f42df96fb0f0e3aea047c347011e107c38993590d421ccc1e2814f09c9023e0a6815109ca3bb41e240739c1a02c201ac03502123e44953403582125864084803528fe4a9a01ac03517da01cc04780351b0e17ac34481092b16116c01a8d6d1b0e04ac2eb93372c3e358c17c8f08811f00d4ba04073806a01cc6298b3e80e70424101812b03d900d68fd8073006a335c04792a7032e4812047c2d3021101ce01a851f029205640848e6f110209942a691dd05a2051417680350212147c0ac8149110239bc132854d23ba0b4409580732d0e175c6698173266e04d2039c2d3204d00d60a4851f00e6220404780350b71023e0958109294a04240959687011e01cc737815901d204bc09a81092b16116c0a4851f110239bc0ac81ad1aca1f046b741ad9cde13cc1428264826b334c6658ccd18163312097c13502b103a609596f50211023e0a4851f00e622047378159025604242eb8bef02e62f94047968717d6302c99b8be8811f023c044407382b204ac08496f501d22fa403984cf1f0a2faa039c1090256335cb7a80e917d205640d685910a3e099400b91630a8e13bc0fe85e70eae2f4c1da80732ae22f92074c159035a1644084851f19ae099400b91630a8e04ac0fe96f503d631f4097830901d209fc6659687099e33320d6c1090a3e335c132801722c604ac0fe96f517de35940f583090fde351c1f786a50b2d05ce737815919ae0c448b18359057105669bd8149a54e4bdc08482650a3e07f416a88b90045051658d82090ee104d617f819504c904ae95381092b16127408486210c5204acb14858307d104ae0958a9505e63344581412b8c52) (q (ReplayFast.packedGroup 6 0x6cc042400d93ae20b430480b3001a01ac3c186e128124d94a2891f7010601b41a783c4801b01bc003819d2811001e006800701d61142006c489022601ec03f8015011e003400380eb00de025c1928225006a116c0c1939d03a21164079805300820342079c193008e0c9401a8087030603cc02082aa81e701ac3c586bb04820504789817a812f001c07582c71db901fe003806f0711005600a807b80de502200ac097000e03ac03782cf00f6005414a928d02123fd4336807f049501ee00382cf012e01ac3c586bb01d601bc0c180f300f61c2ca0e845b09c901ee16782910b0601ec0fc8253064a5a2a079c007059e025c03796a903c60a442c181f92d160c942e38f54812f023c006800700de025c0798ab5008e21c40a0c06b0f064d640968141099e21ec5228aaf01823e820a0c12d1a3a21ba079c08f000e01ac3c586bb00de060c438812d028234740798d5c828321a443780f388d6138a068c08701724d2c05082f504be04b4437409780de0502047cea3000d00360038ea30071001e0378007033a0e92003c007073e023a003c08f091201bc06c81830072001c0068145012e2d8c57a8ba10bca4d8c26780470806527c5cc8039174225cc3c68b0e812f01bc06c92d700de0364003800d028a023c244818329de00e4a3c85df26c60bd42678853008e100ca4f892d0f1a230a006c0d9001a2f72037c19700de048c9b2406f832e49cc04b847300dd025e0cc824080df49cc0cb945126ca065c9398039010e01ac3c18183269603ac30292e5006a12247e98047099e3032015c0350ace154c29c8ba6803b0d1c01a400b8c3a002c0cb802a8017187c023801d001601bc0cb808b00fa18842e487b70a2e188c00e816702160cac17c95db021a1c3c07980bb0042170430e85cb0486406c22993d72d1e109c67782a3028500760378197011601f42e486210b964cfc36180970f6e576cb528517073a0b3c7cf942b003a403a04bc6c3267e046416782608117188c310931526da05a2037c623032e2eb40cb861d0057088c18a832c8043066c2618f4f1dbe0f6c068814900422d84047801b108e090c1228172804303441ed8edf02920dd47a7819b09861374116813f062e08645079149208a022c09d86950d261964331815d21de025c037802b004245a454b90ca82bb41143db815d048e432c8b481d3237103461ed84c329a6069432194c701a201dc18a82cf073500760e0801b27ae1dd40e6801c8433072448587b70765084622f8034841b100c244949e841715ec09d420980321612102c57d03dd017e03587890c9a031c02f95b5195d017e75182e7253a0b9c063805f1741032670180c7018a032402f8e04819303247014203818e50ea100d1c7238a129c89541f3ab16218a002c005095d07c600290cc83df001499b41ed800a4c8a0eec00508090746002954e839300149e641c7800a36020e2c005175506b600296c482c300140b04193800a357a0b9c005226905be002968482bf0014b31415d800a1ce20acc0050ba9053e46695391189023604683652a7e053a0a8c30f03ea1fb407080e3099a466a0a7c08d0926562c94985cb123a160c431408d8ece101c023960107c20234b0084d2829b12ac32084e2811b09040468f268297001430f81ee81d3023c40a80e88277001431540e980e60fa476f812681ab30a4942957b255101ce047860900e600e405880d51ad5033625d8046816f21ec439818b10bd01ce0478073096618240588d6a80e7023c304956b00e65022047c12300f34d9409d808f005e00d40748079019a02dc237825e816f00f40179479005e08b418b82f525021e2c35d87830dc21b2414881c11152248c47c94a90396139405d8bf109aa1344023891122c2240460a80c3016d033603c803d005e023ca3c80350296023c0748079019a1824017814d008e2b8c507803508de0bd4498805f125d05362378bf0829703a403c8145805e097a066c02f04be02e401e802f28f2160c0668bf1008d03360028f1a80f3023c0178145006a03a403c8323019a02e40a540cd832e1c3c06683e88297001401a80e925021e0c9ac8079005e0fa42be8137266e368cb568eff008d01e6002860900fa065c03c8f591d2a245456396c481d30eb40a4819b007a03a405d8bd904860c549a340e9875a031c07493690f061b240a4808f005e0b9c5e288e72951052600284c30336160c11996c500fa22dc601936d03c64c52074c0e9011d051601e8c4881d300f40178c48811f0014017803501d2023c1d6859713fa4f34485861f0f6e01f40238457076a2d42047c005007a2e84050846f028a223c0a4857d17e2011c30f8ae30c562d8c25d808f16a105264388145814211bc01e8ba113fa04de002857d17e24cdc02340e9807a00bc5d0803512e6159c5ce83ad032e0b32023c13701d2011c0a284151e910516b0c80e8825f0cdcb10412b8b12165a076c54b006903a607680e90d6903b617282ed161503a610280e902560b9c076412bada200f439080c708f64da2076d6d1007a1c8406393690f12193407495b5192503a6ab581f0816f4edc1e2409f813e112202dc34b0069014e8e390b907264732023c04705ce5282023c8bf05ea2c2a006c2a50749001e06c93e2800b001c023810b001a014c00286270bb2175c31285a72a5e5c4c8288f3509b2) (ReplayFast.packedGroup 6 0xbc30492ed0ad2285c0638dc7007a25f49b487890c9a56d49aa407b800e25ca017c00712e64bac01c800d09ba4c744be883f005e01244a48bf103b2076c02384092cf501b609b8948805f4bac41f83111291006e734804680330f8c039400d9b8e0034050894912c60084205400d9b8e0b9c4a482e10042083a003c123010e01ac3c1873d000e00340178290801b048c03587830e7a021c006801b07fa100403684c700fa00641a18509017601ec1249692803307040459367024601ac3c1873d010e006400692f325f258dc01a407d8036172c3c9800c80f7006c00683fb018a131c091806b0f161aec3c18f690e7a021c1fe804707d6006481e850f06860cfc1a4850905da00d405d848d011609f468c84cd0299006e091800700fa0a4400680d300f60034003807d0522006c03587830e7a021cb8e833f25f222ac2cb407d803601ac3c1873d010e00340e0850f067e5584a04407b810e01ac3c1873d0a1e0cfc006903d00360d0c2848a49281d006e03587830e7a021c006800700360704287833f00f65c741a180bb0a1101ee043806b0f061cf4003801b005f07043944019812e00bc03587830e7a00642aa80070036070481e807c80d33bd40234019810a0064006800700da01a4939807b0afa22b404780c719d6337467193690f02489c054883501f2337a054c61f19ca011c26b8630811f002c3f7407b800e01ec6334069800e1824047806918cd023e06c8087000e0a440e0806b0f061cf481e800d00da02145718c65008e036403587831ed20034751800705ce2d6c5a582cb1109021600c8007007a1ec200cc0070441003609180070a06021c03587830e7a4d640428019011e02a409982b705760a840068b088153023c04bc0070105023e042806b0f064d6439e8087011e04cc1a787b5057616a415080de811f001c00d8007010e01ac3c1873d003207042ae408b800e006a00cc085003201ac3c092270f060874003808b011e177c04b80a905ca339c79982d90ae502a61728ce4812f01ac3c18087069e0a9c06f408f811600e4770808b000e00e4043806b0f061cf428192f905ca10ea045c4db00d61e0c39e8087000e054a042c01900d61e24326808700724f2404283f716d9021603587890c9a021c00c93c900720b9c2424019810e01ac3c1873d010a070481e801926cd021600c806b0f064d6404280350116011c1df9450811701b40038205052102161f380070032140c042407d89b6319200cc00700360064036827f0446506a00cc1c1000e021c035878322460d3c39e903d02720d0a003c007006a023c091806b0f06021c00c808b00fa0b9c6429273012e31d41a5912280fb01f40458cf3011d022e04782f5024601ac3c1806d010e1cf497c833f280a001c01a95130032022c45d8ea31179022e173808e8033023c091806b0f061cf4043806d00fa02cc00c92f905da0cfca0282e7119a00f445a4019811e048c0358783010e02a4091806b0f064d640038035288e006404780870176022a059c12300d61e0c9ac8007006a511c00c808f0e7a021c05980bb0b56022e1738c75012e022c77a40b380fa048c035878326b2001c01a94470bc6006404787890c9a021c036850905ce025c20b95b511922b8ca0c407d85ea023a00cc08f05ce023c091806b0f06021c00c80bb0a1207340598ea3132e034400c80bb0246023c043806b0f0613c428480470f02178c1fa807c81a3023c091806b0f06021c00c80bb012e142200cc123010e01ac3c1808f0e7a00640e680d1011e00640e680b327822684278808f039a048c751899707d6023c091806b0f02178c03ec29b0c8d00660368123010e01ac3c1808f01661d4c262858300fa035cb4983d300320cfc98a81c12245035e03e84c50e7a160c05d850907a60cfc97c809681a30cfc97c89a08167048c035878326b2001c01a8047077e023c043806d007231d463d85df082e5062003c3e30246001c047806b0f061cf405980d128ee4faa068c007011a00e4047812300d61e0c39e808700da160c281882f207a274425b40b3800e023c091806b0f061cf40438a17039a40f407d400780da160c264807d000e3d640b582970275022e19f9122800f01b4046808f024601ac3c1807d26b2021c28180bb0a120704003808b0359001e0cc8197000e0bb413e90d728a102a628482e7012f07344d0408f80da160c0479679011e048c2cb806d010e160c03089d1007a01ac2cb806d010e1e0c39e92f9067e50141fc408f824601ac3c1873d0b2e01b404392f9067e5014a04406d80da023a03fc1ef008d01b64eb802f00d61e0c39e8087007a140c81e80a9025a01fc02389d7005e021c03587830e7a40f40368781244e3da401e85032e4e0bac9e7809704820b9c9a6938b128a4bbc16d80d7200a1dda04bc06d13ae00bc043806b0f061cf481e81c107ca006a03fc06d13ae00bc043806b0f061cf481e81c1003615ec0f78d6a80db275c017806b0f02489c3c1821d0e7a021c152803d062e01b403f808f09e240f40e0801b2a56177c2c4958f0ae63cccb2a81810352191c1f584a522fe011a047c9d7005e0b3c3a8850313ae00bc0ef808722c901fe0368a6f00f70b9c030406f8962011a036c9d7005e01ac3c182f30e7a193c1a14053854a2e141a78041854a0bf46b9401585da3482006c609001a)))) (q (q (ReplayFast.packedGroup 6 0x31419f80850116011c3378ded005d022ea8181b0810b244c4834081801a0144003803900da00a400c801b00e6013417a82e70b0242b40ec81c109f21154ab5808106223d42040c829006a0c5c63380c726d21e2c35d87830dc21b2411687d503962fc40ba84d1008e020445789072952030c1a395ca8103187ca818c8705320772026c2e7007a55ac18b8cc105ea0b9c2c090ad03b213e422a80c7009a55d4a4b92df018a302419f86110f061e243c0878b0dc24d6432692790d7606fc938804701021024b3d88b281030bd4063828d2e020a4a026c609006a33a49fa922304ea09ac3c0878b24f21aec27084e502ea063434c86910132112c183804d055e1ff2039c051000e00e403680290032006c01e86092ad6031c16180a100e611ac30887830f124d6432695b50b0255d496f907316f901ce01c800700360284304806d2ad60b0c0288029003200f45b685892b0a55d45ae403d807a55ac0638c2b0c1a1e2c35d87890c9a165c18b82e705ea4dac0bf8817052500f6aba80c480370e9c0288c29010a4a1401483dd00e500660148051018e003400d803d0102006410f878101ba19ac9138dd127961624535833914a5020601e801b000e0c4403fc37f0ba100f600d8051005201b4003800d007a55ac1888f5100f24faa01ed5ad018e006410f87890f021a8c93c807f010200f40478a5711c22b82040cad915ba29548258a6c80ff031c03f82e9197257b465e407f843e1e2435195ad007a49fc174809680370144014803900da0c5c00380c7001a01240e093f9010215e4ab582290116087c3c487810d46489c00d807f013e0ba41798b190b22062c9a69585177e3014053cac1008d027e06382e9179232f40f5823080ff031c03f8add14aa1e34536407f843e1e24351808f00fe292c552408f94e6062c523407f89e6087c3c092790f121a8c3c1821d05d602dc0f78047076a40aca8482d91dce296a00dc01b14d62aac5688a9f15ae0bac734807f10e5006e17480dd242619ac6398c6303de006a045c20f01160ba4562408b85d2293a040c0c7043e1e2c35d87890c9a0184173817f010211ac17a809f0116204c047409f9796206c04f408b8f12193406397370116319204fc0c7043e1e2c35d87890c9a1a8c047809f05264daa04fd737012f062c660408f852632ca030c0c70c12087c3c4864d00c1022e3c4864d0b3e1b042c6883a80f30b7c67a81a6807b00f416f8d0880530144014823900d61e2432680790052021e0638f512b6a4faa014c06d059e00a203ec06b0f121934063860900c30b0c2cb859f2b6a5832014c061018a001c01c80b9005200d2030c051007201e40368087008e04fc035878b0d760c5c063824100c201f413484e503060cba03ec06b0f121934479406180c209041738cc100fa31da043c05100f2001c00693e9010e4a1461482df2551021e25e8311009207640ed84090961020606393c9126a167a03cc07905e601e4003806d00720144040956b1ad50206ab585790c1202c40f7872b008e09041738a6d14c629cc7348a6080f301b4003956b0af200e402886090142165c614807905d228cc6b581ef0102011c7348a3081030f8c0584079814215e418b80c700f20204023807d160d02060f7887e80fb11ac0358781244e1e0c7b49359054a49bc9c5934d2726401203cd56b05ee28aa036c06d0c12014401c800700f2275c1888c0d010609049b3856928a239a40b6804680f301b416289d680db01449ba812700d61e2432680c70156049c03587890c9a031c60695b51eb900e6036803900f201ee028823880f300e40288021181901b601c805f80a230a2027ca85006900f62c388d4807300e41ef804f007a4faa027cf4d00c100f601e80c70f4900f6a04803987be00e401093750042031c2ca9366807300e406393690f121934006803d2b6a3ba201ed3cb27fd00e61ef8f3100c100be6648080801300240528006801312e430f800729a6001c02480c726d21e2432680510c1200242b487f50d7e0da4074860301a9002600381290091001e0178007095100060c393690f121ab400382f505d60c1436e939f0d3e1134027804b000200240eb8214805f001c017859705ce32a2017c00d005e00e403e806d007a031c9b48781244e0144003860900f20b9c655805f034501e69b48781244e001c30482c30142017e99e805f019100f606380070336008401e84db2362311a036c039000e01e4036802107c215b2036c00700f6003403c807d1c5201b4654407b800e01e4063807d00a200bc006807b010b031c2ca407b80f632aa03ec00700a2313203dc0071c564da43c0922718360c0479f878d27163804720820d008d01b606393690f02489c0038c1906021e346c98f431c7e011c1068dfe807b001c6548cab279629a201cc051000e5854006802f0072001c053833d26e500e6017812700d61e243268007018e348cada8d24805f00e4420838b005d00e60038a2c800b551c002402f800e4d92006c007005e39ec01782e1001a00f4017803908d637a201cc03d00720034017807b142e0b9c03689a680f7031c01c800d005e18443c4878b0c9a1aec17387bd134e0bcc2cf85a309ca138426a858f05da027a01ec423027e00bc0068609006a03a4237808700d61e243c5864d0d760b9c3de8569142e0bb4149402f80f6) (q (ReplayFast.packedGroup 6 0x5ac07683a902f2061c178889327ce151c9f24187ab164a442e0818716524b3c3f7955a830f562c2a381870316562c422418bab1625920c3d2910b821fbc4eb417982d603b41d4958b002e224c46d40ed82d603b400a903102ba05e40c3801b140e025450d814f09a23e3c4da879f112621520c3d031002e057450289f31426053c0c38f8f1365061e81889f309a21e7c449885282f3005c152817b02ea3e3c0bc8d2105e20bbc49687ef159505ae0c38015032605ac0628a1702ea39020b5c015032603b4152818707560ea48d1958b0626062c7208d251c9e0bfc0b5418bab16468c1528313054a285c14381fd0a8e081c72c82ff1a5103b600a818b031a4024076819386d2280a0c6c18b002e06348bd81c3003605ec368418d802e0634ac58493030506360c5801711264aec4c0854717b9062e0c3818b1846005c0c183a92b16224c967418ba2f6355c00a818725fe124c8bd81750316005c4ff418b87d20dbc72041878316562c0c385590a82355a0c3c18b030e0da40c6854d2b161b420c6d58b13fd061e2cd8015030d062e2cd80150926061e0a183e906de23ba03cc00901f610b200ac07906d200540c3818b173215344b9418b8ab215044ba418787ce2e7450b8547174900561f3971304c6061cb058263002a153459e4187830e0bb42a0855904c626d20c3c26305da34a42a38a1681db03b42a68547183503b650b8541130901e603c8263112603b20c1c183003605ec4c24183930e05d460b40ed87be4b3c062c0ed02f6285a03cc0f901da05ec1ef8a1680e7031403984cd00f102de1c680b681670e340594035872600d20c0c3970069015602a803480af015c01a417f873200d20bdc553006905d62af803482e70e8401a415f870200d20a7c4630069052e23480348287159401a413d894604f2023c4b5008d050625e804681f712e402340ad8c3e011a01cc5ef24cd00360a780fa8017002c0a782c28017017c005804701ae03cc01080390141002e005814b0131002e2cd80d701e6003401080a100be002c09a8173006a2f5c043808f1582027a047c45d1209002e02f800b029e035c07982c3011e03e401080a1015a2b04050809f02861f9a056c58124e6027c1a6884b0069023e01080a1011e13e40af808707fa49cc413809f2ac205041b18301015a022a0afc0210b02057c9ac9575081e027c0a1847882bf103c05087332aea027c0a1951882830e1421180348017053c023858100be0b0c01c80a101ae03cc005815e816305740584133826600f201cc0191816026401c8311028100e609a8c0b0132166c04782eb00723d2c15c41738aae017c1a48ed1003105be34b84f903d206c40b781d482db47bc21f911c82d707f40de40ff81fe0ebc7a2926481ff586494f801702ba018c01b81b902d6214407f416b8a720c3c03a811702da2a8407140ff837214e4934830f0c3605ac07f853903e905b601a8075022e304c8df416b806a1fb46878b8523ea03920b4cc3d1d6e30c20aed469029d05661d8804e82ab01b4033957d0149054e03682e70131053e079814daad603a20a4c3df07ba02c40cf414587f61204a4f414180720bac047413985ce0142000c0012d1d04de00089de826b00049eb4133800226ea096c0011a9904ae000813480cb000403240438002010a094c0012671049e00096ba824700040ff410980020e5207dc0011ce503e60008ba681e7000459740eb80021eb2074c0010821037e00087b881bb00041ae40d9800221e206bc00109a503560008b9a81a300044f740cf80024002064c0011419031e0008e52818b0004ab240b98002238a05bc00108e102ce00084768157000423a40a98002382a052c0011911027e0008b7a813300045ac409780022162049c0011281023e0008b168117000457e408780022daa042c001141102060008a2680fb000471c407b8002330a03cc0011c1d01ce0008e3c80db0004634406b800232fa033c001179901860008c7880bf00045da405180022692026c00113f501260008a42807b00044ae40398002225a017c001137100a6000898a8037151401a40198002136c65d400d80022ed409582c280130ff40234007800e2b4c1398a7c800f09b41378d288003001c00093e90035000600c8007000229ec00c80010012017a000c007003200043048569008e006c00c803904820144063800d226e01f41738ea3012a321c16f8c8a8003000400c800714f600040038029014a0122014c1290031000603d80470052006c035878b0d761e0491382a5003201b418b8039018e00346b5822d1d460314120938b269a3c4c0338267000100a66b5801b00d61e04913801900da00e4028956b1d46055410182bf05ce053c463401b803201b40038051018e003430480e906d2023402481c1003600a4ab5839f00c2181c10f87830f121b24326802f05ea021c49f893900f2250a017c00b098e0a2c28d80cf10860562014c007003203a42118007003203a400d8051001a0cc4419401b800e0064074803900a2031cb579575018a006ca4d8093092a483200dc0070032108c0744019807201cc173820f00e600340288007007201b40148019003600f4063804d26d21e2432695b5018e00340288007007201b40148019003601cc02693690f063da49ac82f5007a1604856956b010255d4a4b825d25be) (ReplayFast.packedGroup 6 0xa22068c05f1361033e02f89b4819b017c53e40c980be29fa063c05f17b5030e02f8d26817f017c69840bb80be34aa05cc05f1a3d02ce24780008163017c5db40a980be263a053c05f1601029602f8c3a813f017c620409980be30f204ac05f05ce2592049d7170001023624f80008117017c6e34087abe20002042c05f06bd01f624b800080f749a4000407780be0c3a039c131000101c602f8d132ccd00ce01982b3016501beb0c800080db3fe4000406b89160002034d16f212606048b5406780be5022032c64500010186a28805f831e0002028c15f2d11013e83a910302fe441a026d3490001012602d8882808b179c2f4809480871084823403d82ba07f40388022807702b4066820a806f03145d2814312e900260048200806b4934000402983d60212010c7ed170a343c108926280330a1cb34400990ba00d40494005800249942e28009098e12fcac5819f0009002600084c703e500160009009000a005c0048429098a020400c93292d6e336a00cc3dd000b0014262801900420004ac581e3035e5404143905280430024b9f80010c52562c14382528033002425f81928013000421586291e823b3421793272b162974004800d050e0edc6868252801b0004ac580ff02b1002e30d8000801300040e7801707d100165aa8009085e00dc00240098002361426384bf00260204214803b005249942fc8cda800b0114027400181e60004002802100990016074803d000202040058077001601440058005000202040048073001a048c17380a10116053c845400b800a0004040814d00850016000808d001200340a6800501020064074800b2d5e04d427882e702560552004c00100920024b5280d6809303a4000814d0102002c1738043841e029403d812b02d50036000802f059e0034000808100e6054c00c83b523a90036002860300020234006869706de2a5c021816f07fe0b22021c2cf044a00041b7808d000a1a5c301808100fa01bc0218073239a471c01a90b8808700240e28068801b0004046814d141e00341678042801b00040a6929b0002023450782cf2045001600280e92ad60004006804900be0234063802f0002020403980190016482c17383b500d9017e02f83e8805f0024017405f902a0002002c00d000201342bf9579098a0dbc09085cf0b86001428e400d801a01340008021898a071c074400d81d2002c00682e700f5003602480e90016003407c81350002020409c876305ce049a000c0e90002002c02681c70992035a000c0d70002187402681ad01d10006173800101e603a4010800d0b36083c03d80d1014a04ac48240018272000405d800d01e603a4173807b00c2065c7ac806d00be04d444f801880bf003417380e901e6008400080bb00c2065c06180bf00f604e414e805f00ce01ac2a6806480d717ac21a800d2aea03e42c681eb0b3e0a143b784f509ee1b54008405f801a03cc167811d0d1a050c0574001827203cc074802105ce0004107807b00be034409380a524ee3d9202fc0e9001a166c173807b0002017c09a80d5054601b415c801880bf03cc010820f001a017c032d57501f1017e2c6854d0bce497c26780a680a30b9c02f404d80a2033c07480190152027c21a806502ba18740358099010e501cac9804d0b0204d47a58b20813f014438d807680cb0144040806500ef0b9c04f40658162019400496a5015213740ae83e880cb02c426380d301e6065c0b381e10152187403294d300ee051c09e96a50411019626380d3032e059c09282fb092a0192023c00901f6125403c8f37008d02c60678050815303cc074806b007a0282035c2e700a100ae015871280a303cc0ae806b0032035c98780f909e6161c0ae806b18a2019c1428050812f00740a593768127473489684a72395021604a84d724c10206939903101ad01f6697869680df4a841b04065829e3a9a026c14102750126074803d8042035a014cf8f033d005601485a5002900a6014803d06d60dcc507403d807a3b7c00a804906c600f402682d703ca1d82026c04906d200a4143929f06c600f4248876106e203248da8173214d012601e8065026a013400a803d261e0124010800b0ab204b2024c015026a4c3c014804900150136014803d009a00f4032cedf13ad013616180dd05ea0084049403d8052064c09a8015067e00f43018535141e173c00c808d0c2e00bc09b9271076a1c1439180650ab2021490d804c80cb01f490d80a8807b00a40c98065007a0eac50740658052064c09a80d31e96012617a80de807b00540a28539007a0964077403d802a14e40148193007a046c08f8951141e07dc28085350b8a5a94aa5973f27f6454c06c403d8052064c1d48a0e805f03ec037402b8d4249c2014c02901b20574005956b017100a600a802907520dac94f82b503ca00ac16b8f1c805755ac39281b6805300a409a8175025200a409a81752ad604ca014d29f002a51cc058802b005255ac01e40298af251cc05883df02ba00bc0a48109055209dc01482ed00c900ae00a94732b8e00ac0dd801581da03e4012801502ba0204075817b06d204d200ac0ed002a064cb89402581da03e400a8049004a0af40bd8193012e55ac0174097857a02c407c817b007b00f417b8096804b03b41b48135004a00320b5c14f12090126076862d05da002c177804881db))) (q (ReplayFast.packedGroup 6 0xbfc17680a103222d7402d87110091017e08e806100b60fb492986b326b2017c2cb80f302ea550202fc5b509e23aac0754059809a06e409e845b00ba18b40238059023a03940c880fa80b304f422d82ff05da02840c88b72809b00340d040478032008628380d880330bb402f400d80de027c00c8591001a005c4c485471831003603a801927de027c00c85910c5a008428f800d011a00140b585c5085a0f9c0dd804f00f6011c0fe8150801b005c28f804d001a02a43718c18801b02341f180170e6e003c006404d811a0f8c0fd80590019008603d804d0c5a01dc28f809f002e179c0fe81770c5e03fc010404d813e005c00c807d000a04dc2e285c1085a01340f881df017a01a204fc06f0032163498f8075803201d404f40a9a2b214ac8b5409f80de04a203ac0190b1a027c03a806d02f6006403d801700c2179c08e815f04224804030821100de04e406b80c700b60f0a04fc06f01a901d603e80190a3e04dc09a817280db05240b54019803216442cb4019803207ac045401b80b6018200cc2ed00da0a34152801900360184012805d0239009602d84ef04220f3200dc06d0032006c277828d0bce020408e815f0a621d243a787790ca20ac421c807d2401006603684ef051a16342f3862d004a006418081b700e60f8c03a97470e7602a403081670b8a027a054c51f02d1027e096800508560cfc9514075823a0fd41f68061025a01e40278075240210e48904075888210dc89240198bce0ab436986d70ca21de435187a107d614c40a9811d268a11041fa83ed086e00640309125009e01e2012c06d09de0a342f38075055a1b4c3bc83eb004a01841f6809580e60472012c51f025a0014012842a80eb1494036854705e613bc14682a50b2216342f3862d0c5e05140db807500c204b400281f1019101d6039811d07da1de438c844508ba0f9c068406d8b1a0bb40cc801705ce027a031c00500520562003c0e7000d01760c5800680a339e4003404f81ea001a026c10b000d00f60888006806f045c0034035821e001a018c103000d00a60838006804f001c08a813c802711740094023812a02a200cc13b025a5ab2005c2e70241001e0d2800b011a006401a8007001607f4080839d01ee01f400b80310046013c013814103e2077c84740238062006401a8007001601ac0fe80231ef603f407b8101027201f400b815d006e05940139105005200f201bd08f2ea259a2018c019006a002c03581fd027201f400b815d006203c4505805b13cd0066005808d006a01740288019009a031411a8036809b01740288019009a01dc0d491c080bb00d40fe4051800e0404005404982aa0bc40f88141111101160a081f080273abc9294009835a064a003c0350016023400980450362001c1f480091292005c112813f045a15f43f781f106ea2754858804902c61c548734049a162089409f871502320584873400983620114009800707d2005c112804903be1cdc0f881410016005c02e800902ae056c08c4049802607f48474007800e011426480130389001e0228013044a013402481a700ee07f401181ad0352470c00391b28093011400981fd044a06b406996688027002c022808d021a044c03180130f6e3f12022c00b00fa011400b8f510016011420d8017006a012408681a703fa59a2024c41b019e050c0d880cf033e02bc08c4045836200d4067806d00ea106c01e804d2836011404283ed00fe1a9425440458016116c0508049008a502c02d841f0e1a489c38b8f3b0016116cab784d100a203e2024cba916fa2e840f585ef02be3d944d6888c807b002c22d87b30ebe028457b8aef10fa036457a8049031200f493e823880eb033c01a81fd0836009e011800b033a1ecc013818300b601d48e4874b211d06760f585d105da0672067c08d0015001e0038957019e09c450b41c5844a082a05ac005010202d2038c0711eb603b20cec0610182048a0acc42d02b210ca020c041033a2fda0bfc15d237503fe0bf805b01c90076030805b003a03fa02fc2e70161008602f80208033017c00c416980be05a2000c8cf0001001e02f80068083017c020405380be014a0e1c05f26cd054602f8150837f017c687408380be020a0dec05f06ad06ee4498000837359340004017802e00020dbc05f0879068602f81a0833f017c0cf41b3ad3a00020d8cf8b000106bead5800080bb017400041a980be21820d3c05f050d069679e800081c3017c07041a380be1fb20cec05f05f9066e02f8c808333017c9b2419780be4dd20c9c05f13ad063e0e78000831b509c000418b80be3a22072c05f01c9038e02f80e28123017c048418780be30320bfc05f170905e6241800082e7017c5f0416faa1e00020b5d45f0001059e948800082b355fc000415580be568a0a9c4870001053602f941082933d14000414580be192209ec613000104ee24c8000827312740004137a4ca000209ac5f9000104ce2fb8000826317d4000412d89260002095c05f19d504a602f8980824f017c46c412580be345a091c05f11b9048602f8c30823f017c472411d80be09f208dc05f19bd042602f8ce281ff017c67040fb80be345207cc05f165103ce02f896481df017c59340ed80be2cc2075c05f1a3103a602f8c3e81bf017c46f40dd80be34a206cc05f15cd035e02f8bdc81ab017c5f140d380be) (q (ReplayFast.packedGroup 6 0x1c4c34d8001004607340ba82ba802b0034000845b027a006c009c01303920bcc0664013801a000417a812280230024001819900c2016c00680010022049408d813d08b603ac0c98013024e00cc01593768027000c03080c105460342008c0030332018402d80050022000c0308013025500460c9800105ea000c030805b002200cc009811e8023000c030814b012e1c4c3509271008202fa006c06f003e005c00a800d0a3e035c0f580110c3a014407281fd1f85004600b8021003e00340088019004a005400180fb0a3e035c0f5801d00c2117404a402583920022010c0110032005400b800d003e035c0f5851f00120074046815d00660f9c06181fd01f6133c8cf401d80060184004815d0066030c0fe8309039206b407d801d0296010200dc0510111006600f800d0951005e1768000802b00340008009002e39ea008c00d003e28b2006c00300c20004006806f003100360008021011a003400a84ef0d4a07ac1f680110a161cec176811d0266036a008c6a507da0fc41f981eb039a151c2f7828d09de0d4c20994a926b61424363804b0d561b4c3a4821300725bdc1588011044e027497a817d0ee606aa006c001001a006c2a381cd0d4a089c01284130a121d2200dc02109de0004004807300360fb4042401b80e600342f7828d0ef2006c3cc811d07ce3c6406840218002008403d8084804b06d43a4822680430004146802480370034b19964a802b05fc00440018012000400d817912da008420d8003000225ac00a801712e6016c10892530e1a489c0ae91bb0bd200cc0178634804300044a4401b8002252400080090836000c000896b002a02840a5815d2376005c4b9805b008200ca00ac001001205748dd809312ea00341f38003000200240ae91bb00e625b44b5808f0141000600d8001002a007c0498b98802b0024000801b002e2e6409e813102ba2e8403781b3009200540504001801e0084050801b0002007c1f38b9c800305ec01080a10002006c014802d002e2e84013806f15e900b60bd800f0042028400080291766009c0378afa8043007c0104027801a07ac17f8026804300b40bd801b001205745d0800d004201bc00ac003003600240ae8ba116c600a402e8b7305de502c1a08a3b000e0052010c021241d00b6010801b003e00240ae807317422dcc006890480430084001845b0036002409b8017026617045b18b7308ba02840e484a8804f528c319879b0b623aa2010c01b0086007c51d401b8012057401e806f0006140c024802900da05d400d802129461e643cd873d0dd2089c5b2805b25f2165a00dc13102d604c40d9802900de04f401b802d038205d4013831b02ba0114001802905ca057447b813d08b6165c09881ed07d6006caa08b06804f000c0ba8027212e07dc2a8801b229100b60508175027a116c2cb8029207a1d0c35d802d063e1392016c0030b2e05d42818193207a1d14357802905e204f401a8031008604c4016821703ce015402b804727fa1d2c29d93d9007e0134210911f221643bc0518754809b001c033404782ba01bc09e8037004e00a489d831b008b01dc4d5404385de00a2020c4cf2bbd00a6014800582ba0012019c0ad008900a6076801f01de00a407c806f01da03640018131027a06e40b5845b00d6017a014c0ef01e6003403780d9044e1d3c32888e1014d007e00b8008801f166c004c04d008e00cc0cb801f00de001403b82ed05ce022c12080b1005200240c693f901c6153400681eb234d0026019801f032e011c002806f00ee01340e0824100520b9c17680b101160394004837901c50026001808b032e00cc00f8047000a01bc03b804d048200a407285590e6e0b9c17680b10606018417980270012010400780530546010c9dc91488013011c17382ed011602440198009032d00a600182e705da01bc058808b00c202440a681950336009c0c68737014a156402780070051013e00180a5001e04841a791e0808f011c050804d829206ca023c0670326065c019806f000a022c038804d008e0682026c771032a0362023c027031a01bc002807100ee022c26e819703321564014808d000e0fa200fc1970326022c00f85590066019c02382b90385011e001801f00c2022c0198083113e070a021c55900e2073496a401f8326019c045803300de00140cc8077113a5ccc0e181a1003e16242a680cb23e645c488682a100e1004e009807b023900f6a2680ec806700140c3402fa37659cc07940158006010a004c067037a03a40c280a4800b021c033861d001200041f44003835e01bc026802f006601940c7800300ee020400281a301ca038c1fa807103521a940234005825a001409b80290b8a0054215403380fa04dc09880050b8a10ac00180770102005401481a3037e053c9004029820a47ba001c00300b20382001c07700c6000c0278033081e02cc05a802900f24fcc0a38075007a01a203ad1eb23da129c898406981561c7497180690302479488b96ed221101a686090792dda41da027d7050067020403182c0800701dc031812d000a103c09b85c52a9610ac0278029002a0eac8f7911d2186451405b809b02e21c7401992e30005018e03b807d000a04dc2e2842b085a00548f3804f02d9016647a8066809b01f40314049808e18b40268131027a06e40b588f700ba116c03e805900be) (ReplayFast.packedGroup 3 0x3e00041768003000201840cc8005011607340058131001204dc22d80070126016c17a80df1f5a00ea003c193001604c40028007026d002e006800105ce0262002c00f001200140058093001a01fa002c003001601cc08e819900220014030800d032600cc00980150212049409780ba802b000c039811d00c204f422d92530e1a4d643918015023602e4a6780ea802b3aac90d812b076a02fa009c00300160664030800d069e024c0844011801a00040b7813b01ba04dc2e080128017004400481990002002c001801500c2016c0bc811d24a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36882 : (runProg 6 (evenMask 217) (s36882,get4 s36882 0) p36882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4375 u93 93),(R Z6524 u111 111),(R u1 Z3 1)⟩,⟨Z973,(R Z5170 u84 84),(R (R Z7828 u99 99) u116 116),Z973⟩,⟨(R u121 Z2119 121),Z5474,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z5804,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4939 u90 90),Z6780,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5244,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u76 Z2272 76),(R Z5553 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3425,Z5984,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z581 76),Z5015,(R Z7097 u28 28),(R u76 Z581 76)⟩,⟨Z1566,(R (R Z5327 u90 90) u93 93),Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z5622,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z6162 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z725 7),(R Z5089 u84 84),(R Z7588 u28 28),(R u7 Z725 7)⟩,⟨Z1773,(R Z5391 u90 90),Z1773,Z1773⟩,⟨(R u126 Z2816 126),(R Z5698 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,(R Z6322 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4419 u93 93),(R (R Z6562 u28 28) u116 116),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5189 u84 84) u117 117),Z1046,Z1046⟩,⟨Z2164,(R Z5499 u117 117),Z2164,Z2164⟩,⟨(R u126 Z3197 126),(R Z5832 u117 117),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,Z4956,(R Z6816 u116 116),Z387⟩,⟨(R u30 Z1305 30),Z5265,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2289,(R Z5569 u93 93),Z2289,Z2289⟩,⟨Z3498,(R Z6022 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z597 76),Z5035,(R (R Z7276 u99 99) u116 116),(R u76 Z597 76)⟩,⟨Z1637,(R Z5343 u90 90),Z1637,Z1637⟩,⟨Z2617,Z5638,Z2617,Z2617⟩,⟨Z3732,(R Z6196 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z811,(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z7628 u116 116),Z811⟩,⟨Z1838,(R Z5407 u90 90),Z1838,Z1838⟩,⟨(R (R Z2900 u54 54) u64 64),Z5729,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3886,Z6366,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4906 u84 84),(R Z6618 u111 111),(R u65 Z68 65)⟩,⟨Z1108,(R Z5205 u90 90),Z1108,Z1108⟩,⟨Z2204,(R Z5518 u93 93),Z2204,Z2204⟩,⟨Z3320,Z5854,Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z4972 u93 93),(R Z6853 u111 111),Z459⟩,⟨Z1387,Z5291,Z1387,Z1387⟩,⟨(R u126 Z2388 126),(R Z5585 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z6062 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z653,Z5054,(R Z7421 u116 116),Z653⟩,⟨Z1714,(R (R Z5359 u90 90) u117 117),Z1714,Z1714⟩,⟨Z2667,Z5665,Z2667,Z2667⟩,⟨Z3780,Z6240,Z3780,Z3780⟩⟩,⟨⟨Z864,(R Z5129 u84 84),(R (R Z7739 u28 28) u116 116),Z864⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5423 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z5758,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4147 u84 84),(R Z6412 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4923 u93 93),(R (R Z6668 u101 101) u116 116),(R u76 Z182 76)⟩,⟨(R u7 Z1145 7),(R Z5224 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z5535 u93 93),Z2245,Z2245⟩,⟨Z3372,Z5872,Z3372,Z3372⟩⟩,⟨⟨(R Z517 u12 12),Z4988,Z6967,(R Z517 u12 12)⟩,⟨Z1461,Z5311,Z1461,Z1461⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5602,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3611,Z6108,Z3611,Z3611⟩⟩,⟨⟨Z693,(R (R Z5073 u84 84) u90 90),(R Z7520 u116 116),Z693⟩,⟨Z1744,(R Z5375 u90 90),Z1744,Z1744⟩,⟨Z2683,Z5681,Z2683,Z2683⟩,⟨Z3818,(R Z6286 u116 116),Z3818,Z3818⟩⟩,⟨⟨(R Z913 u84 84),(R Z5149 u84 84),(R Z7774 u116 116),(R Z913 u84 84)⟩,⟨(R u104 Z2067 104),(R Z5439 u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3020 57),(R Z5785 u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4281 u90 90),(R Z6468 u99 99),(R Z4281 u90 90),(R Z4281 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4389 u93 93),(R Z6534 u28 28),(R u1 Z10 1)⟩,⟨Z980,(R Z5176 u84 84),(R (R (R Z7832 u99 99) u116 116) u119 119),Z980⟩,⟨(R u121 Z2126 121),Z5480,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z5810,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z303 7),(R Z4943 u90 90),(R Z6791 u116 116),(R u7 Z303 7)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5248,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u76 Z2277 76),(R Z5557 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3443,Z5994,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z585 76),Z5019,(R Z7138 u99 99),(R u76 Z585 76)⟩,⟨Z1578,(R (R Z5331 u90 90) u93 93),Z1578,Z1578⟩,⟨(R (R Z2582 u54 54) u58 58),Z5626,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3675,Z6170,Z3675,Z3675⟩⟩,⟨⟨Z774,(R (R Z5098 u84 84) u117 117),(R Z7593 u28 28),Z774⟩,⟨(R Z1790 u39 39),(R Z5395 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2827,(R Z5702 u117 117),Z2827,Z2827⟩,⟨Z3862,Z6336,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4427,Z6572,(R u1 Z40 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5193 u90 90),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2180,(R Z5503 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3207 126),(R Z5839 u117 117),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4960,Z6830,(R u65 Z415 65)⟩,⟨Z1358,Z5270,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5573 u93 93) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,Z6030,Z3506,Z3506⟩⟩,⟨⟨Z609,Z5040,(R Z7322 u28 28),Z609⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5347 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2623,Z5644,Z2623,Z2623⟩,⟨Z3738,Z6204,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z828 1),(R Z5115 u84 84),(R (R Z7650 u28 28) u116 116),(R u1 Z828 1)⟩,⟨(R u104 Z1855 104),(R Z5411 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2939 57),Z5741,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4057 u90 90),(R Z6376 u99 99),(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨Z87,(R Z4910 u84 84),(R Z6628 u119 119),Z87⟩,⟨Z1121,Z5210,Z1121,Z1121⟩,⟨Z2213,(R Z5522 u93 93),Z2213,Z2213⟩,⟨Z3324,(R Z5858 u117 117),Z3324,Z3324⟩⟩,⟨⟨(R Z464 u12 12),(R Z4976 u93 93),Z6859,(R Z464 u12 12)⟩,⟨Z1391,Z5297,Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z5589,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,Z6070,Z3564,Z3564⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z5059 u84 84) u93 93),(R Z7466 u116 116),(R u30 Z658 30)⟩,⟨Z1724,(R Z5363 u90 90),Z1724,Z1724⟩,⟨Z2671,Z5669,Z2671,Z2671⟩,⟨Z3786,Z6248,Z3786,Z3786⟩⟩,⟨⟨Z877,(R Z5133 u84 84),(R (R Z7746 u28 28) u116 116),Z877⟩,⟨(R u104 Z1962 104),(R (R Z5427 u93 93) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2958 121),Z5765,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4231,(R Z6428 u101 101),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4927,(R Z6700 u119 119),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5229 u93 93),Z1182,Z1182⟩,⟨Z2253,(R Z5540 u93 93),Z2253,Z2253⟩,⟨Z3378,Z5960,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z523 76),Z4993,(R (R Z6994 u28 28) u99 99),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5315 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2498 104),Z5606,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3633,Z6116,Z3633,Z3633⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5077 u84 84) u90 90),(R Z7544 u116 116),(R Z702 u94 94)⟩,⟨Z1752,(R Z5379 u90 90),Z1752,Z1752⟩,⟨Z2689,Z5686,Z2689,Z2689⟩,⟨Z3825,Z6296,Z3825,Z3825⟩⟩,⟨⟨Z919,(R (R Z5153 u84 84) u117 117),(R (R Z7781 u99 99) u119 119),Z919⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5446,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u57 Z3030 57),Z5791,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4291 u90 90),(R Z6484 u111 111),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4399 u93 93),(R (R Z6542 u28 28) u99 99),(R u1 Z18 1)⟩,⟨Z989,(R Z5181 u84 84),(R (R (R Z7852 u111 111) u116 116) u119 119),Z989⟩,⟨Z2138,Z5488,Z2138,Z2138⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z5817,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4947 u90 90),Z6802,(R u7 Z314 7)⟩,⟨(R u57 Z1250 57),Z5252,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2281 76),(R Z5561 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3469,(R Z6002 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z589 76),Z5023,(R Z7217 u28 28),(R u76 Z589 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R Z5335 u90 90) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨Z2596,Z5630,Z2596,Z2596⟩,⟨Z3710,Z6178,Z3710,Z3710⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5103 u84 84) u93 93),(R Z7598 u99 99),(R Z781 u12 12)⟩,⟨Z1821,(R (R Z5399 u90 90) u117 117),Z1821,Z1821⟩,⟨Z2836,Z5706,Z2836,Z2836⟩,⟨Z3868,(R Z6348 u119 119),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4555,Z6588,(R u1 Z44 1)⟩,⟨(R u30 Z1078 30),(R Z5197 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2187,(R Z5510 u93 93),Z2187,Z2187⟩,⟨(R (R Z3232 u61 61) u64 64),Z5844,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4964,(R Z6840 u28 28),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5277,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z5577 u93 93) u117 117),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3517,Z6040,Z3517,Z3517⟩⟩,⟨⟨Z623,Z5044,Z7366,Z623⟩,⟨Z1659,(R Z5351 u90 90),Z1659,Z1659⟩,⟨Z2637,(R Z5649 u117 117),Z2637,Z2637⟩,⟨Z3758,Z6220,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),(R Z5120 u84 84),(R Z7682 u111 111),(R u65 Z845 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5415 u90 90),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u57 Z2946 57),(R Z5749 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4069,(R Z6390 u111 111),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4914 u84 84),(R (R Z6646 u99 99) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),Z5216,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z5526 u93 93),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3339,(R Z5863 u117 117),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z477 76),Z4980,(R (R Z6872 u101 101) u116 116),(R u76 Z477 76)⟩,⟨Z1427,(R Z5303 u117 117),Z1427,Z1427⟩,⟨Z2407,Z5593,Z2407,Z2407⟩,⟨Z3572,Z6086,Z3572,Z3572⟩⟩,⟨⟨(R u30 Z669 30),(R Z5064 u84 84),(R Z7491 u28 28),(R u30 Z669 30)⟩,⟨Z1731,(R Z5367 u90 90),Z1731,Z1731⟩,⟨Z2675,Z5673,Z2675,Z2675⟩,⟨Z3795,Z6258,Z3795,Z3795⟩⟩,⟨⟨Z882,(R Z5137 u84 84),(R (R (R Z7753 u28 28) u99 99) u119 119),Z882⟩,⟨Z1969,Z5431,Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z5771,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4255 u90 90),(R Z6444 u116 116),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨Z269,Z4931,(R (R Z6710 u116 116) u119 119),Z269⟩,⟨Z1197,(R Z5233 u93 93),Z1197,Z1197⟩,⟨Z2263,(R Z5544 u93 93),Z2263,Z2263⟩,⟨Z3386,Z5968,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z573 76),Z4997,(R (R Z7020 u99 99) u116 116),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5319 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2512 57),Z5611,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z6130 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5081 u84 84) u90 90),(R (R Z7566 u116 116) u119 119),(R u7 Z710 7)⟩,⟨Z1757,(R Z5383 u90 90),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),Z5690,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3829,Z6304,Z3829,Z3829⟩⟩,⟨⟨Z942,(R Z5158 u84 84),(R (R Z7794 u111 111) u116 116),Z942⟩,⟨(R u57 Z2091 57),Z5452,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),Z5795,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4303 u90 90),(R Z6492 u119 119),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4407 u93 93) u117 117),(R Z6554 u28 28),(R u65 Z31 65)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5495 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z5827,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4951 u90 90),(R Z6808 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5256,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2285,(R Z5565 u93 93),Z2285,Z2285⟩,⟨Z3473,Z6014,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z593 76),Z5029,Z7261,(R u76 Z593 76)⟩,⟨(R u30 Z1608 30),(R (R Z5339 u90 90) u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2610 u116 116),(R Z5634 u117 117),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3718,Z6186,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5107 u84 84) u93 93),(R Z7614 u99 99),(R u76 Z797 76)⟩,⟨Z1828,(R Z5403 u90 90),Z1828,Z1828⟩,⟨(R Z2850 u39 39),Z5716,(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3882,Z6356,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4691,(R Z6600 u119 119),(R u65 Z64 65)⟩,⟨(R u30 Z1093 30),(R Z5201 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2193,(R Z5514 u93 93),Z2193,Z2193⟩,⟨(R (R Z3260 u111 111) u128 128),Z5850,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z436,(R Z4968 u93 93),(R (R Z6845 u28 28) u111 111),Z436⟩,⟨Z1375,Z5285,Z1375,Z1375⟩,⟨(R u126 Z2380 126),(R (R Z5581 u93 93) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z6048,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5050,Z7400,(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1694 65),(R Z5355 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2662 u99 99) u116 116) u119 119),Z5655,(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R (R Z2662 u99 99) u116 116) u119 119)⟩,⟨Z3763,(R Z6232 u119 119),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R Z5125 u84 84),(R Z7710 u116 116),(R u65 Z853 65)⟩,⟨(R Z1897 u39 39),(R Z5419 u93 93),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2950 121),Z5753,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4125 u84 84) u90 90),(R Z6400 u119 119),(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4919 u84 84),(R Z6658 u101 101),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z5530 u93 93),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3353,Z5867,Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),Z4984,Z6928,(R Z491 u90 90)⟩,⟨(R u30 Z1449 30),(R Z5307 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2417,Z5597,Z2417,Z2417⟩,⟨Z3579,(R Z6100 u119 119),Z3579,Z3579⟩⟩,⟨⟨Z683,(R (R Z5069 u84 84) u117 117),(R Z7499 u116 116),Z683⟩,⟨Z1736,(R Z5371 u90 90),Z1736,Z1736⟩,⟨Z2679,Z5677,Z2679,Z2679⟩,⟨Z3805,(R Z6272 u101 101),Z3805,Z3805⟩⟩,⟨⟨Z897,(R (R Z5144 u84 84) u117 117),(R (R Z7764 u28 28) u116 116),Z897⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5435,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5779 u117 117),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4267 u90 90),(R Z6454 u28 28),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨Z291,Z4935,Z6755,Z291⟩,⟨Z1205,Z5240,Z1205,Z1205⟩,⟨(R Z2267 u12 12),(R Z5549 u93 93),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3415,Z5976,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z577 76),Z5006,Z7055,(R u76 Z577 76)⟩,⟨Z1553,(R (R Z5323 u90 90) u117 117),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z5616,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,(R Z6146 u101 101),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5085 u84 84) u90 90),Z7579,(R u7 Z719 7)⟩,⟨Z1761,(R Z5387 u90 90),Z1761,Z1761⟩,⟨(R u126 Z2809 126),(R Z5694 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3835,Z6314,Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5162 u84 84),(R (R Z7806 u101 101) u116 116),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2102 57),Z5467,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),Z5799,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4315 u93 93),(R Z6508 u99 99),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4379 u93 93),(R Z6526 u116 116),(R u1 Z5 1)⟩,⟨Z974,(R Z5171 u84 84),(R (R Z7829 u99 99) u119 119),Z974⟩,⟨(R u121 Z2121 121),Z5476,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z5805,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4940 u90 90),Z6782,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5245,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2274,(R Z5554 u93 93),Z2274,Z2274⟩,⟨Z3427,Z5988,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z582 76),Z5016,(R (R Z7130 u28 28) u99 99),(R u76 Z582 76)⟩,⟨Z1572,(R (R Z5328 u90 90) u93 93),Z1572,Z1572⟩,⟨Z2560,Z5623,Z2560,Z2560⟩,⟨Z3668,(R Z6164 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z758,(R Z5090 u84 84),(R Z7589 u28 28),Z758⟩,⟨(R Z1787 u39 39),(R Z5392 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u126 Z2818 126),Z5699,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R Z6324 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4421,(R (R Z6564 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z1047,(R Z5190 u84 84),Z1047,Z1047⟩,⟨Z2171,Z5500,Z2171,Z2171⟩,⟨(R u126 Z3198 126),(R Z5834 u117 117),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4957,(R Z6817 u119 119),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5266,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R Z5570 u93 93),Z2295,Z2295⟩,⟨Z3501,(R Z6024 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z598 76),Z5036,(R Z7287 u111 111),(R u76 Z598 76)⟩,⟨Z1638,(R Z5344 u90 90),Z1638,Z1638⟩,⟨Z2618,(R Z5639 u117 117),Z2618,Z2618⟩,⟨Z3733,Z6198,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5112 u84 84) u93 93),(R (R Z7630 u111 111) u116 116),(R u1 Z814 1)⟩,⟨(R Z1839 u40 40),(R (R Z5408 u90 90) u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z5732,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R Z4051 u84 84),Z6368,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4907 u84 84) u93 93),(R Z6622 u116 116),(R u65 Z69 65)⟩,⟨Z1114,(R Z5206 u90 90),Z1114,Z1114⟩,⟨Z2207,(R Z5519 u93 93),Z2207,Z2207⟩,⟨Z3321,Z5855,Z3321,Z3321⟩⟩,⟨⟨Z460,(R Z4973 u93 93),(R Z6854 u116 116),Z460⟩,⟨Z1388,Z5292,Z1388,Z1388⟩,⟨(R u126 Z2390 126),(R Z5586 u93 93),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,(R Z6064 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z654,Z5055,(R (R Z7451 u28 28) u116 116),Z654⟩,⟨Z1718,(R Z5360 u90 90),Z1718,Z1718⟩,⟨Z2668,Z5666,Z2668,Z2668⟩,⟨Z3782,Z6242,Z3782,Z3782⟩⟩,⟨⟨Z866,(R Z5130 u84 84),(R (R Z7740 u28 28) u119 119),Z866⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5424 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z5759,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4191 u90 90),Z6416,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4924,(R (R Z6672 u101 101) u119 119),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5225 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,(R Z5537 u93 93),Z2247,Z2247⟩,⟨Z3373,Z5954,Z3373,Z3373⟩⟩,⟨⟨(R Z518 u12 12),Z4989,(R Z6969 u116 116),(R Z518 u12 12)⟩,⟨(R Z1473 u61 61),Z5312,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5603,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3613,Z6110,Z3613,Z3613⟩⟩,⟨⟨Z696,(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z7527 u28 28),Z696⟩,⟨Z1746,(R Z5376 u90 90),Z1746,Z1746⟩,⟨Z2684,Z5682,Z2684,Z2684⟩,⟨Z3821,(R Z6288 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5150 u84 84),(R Z7778 u99 99),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2068 104),Z5440,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3021 57),Z5787,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4283 u90 90),(R Z6472 u101 101),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4391 u93 93),(R Z6536 u28 28),(R u1 Z15 1)⟩,⟨Z982,(R Z5178 u84 84),(R (R (R Z7841 u101 101) u111 111) u119 119),Z982⟩,⟨(R u121 Z2128 121),Z5483,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z5814,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4944 u90 90),Z6793,(R u7 Z304 7)⟩,⟨Z1235,Z5249,Z1235,Z1235⟩,⟨(R u76 Z2278 76),(R Z5558 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3445,Z5996,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z586 76),Z5020,(R Z7150 u116 116),(R u76 Z586 76)⟩,⟨Z1586,(R (R Z5332 u90 90) u93 93),Z1586,Z1586⟩,⟨(R Z2584 u58 58),Z5627,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3677,Z6172,Z3677,Z3677⟩⟩,⟨⟨Z778,(R Z5100 u84 84),(R (R Z7594 u28 28) u111 111),Z778⟩,⟨(R Z1791 u39 39),(R Z5396 u90 90),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2829,(R Z5703 u117 117),Z2829,Z2829⟩,⟨Z3863,(R Z6340 u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,(R Z6576 u99 99),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5194 u90 90) u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2183,(R Z5505 u117 117),Z2183,Z2183⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5840,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4961,Z6835,(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),Z5272,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5574 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3509,Z6032,Z3509,Z3509⟩⟩,⟨⟨Z615,Z5041,(R Z7354 u28 28),Z615⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5348 u90 90) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2632,Z5646,Z2632,Z2632⟩,⟨Z3739,(R Z6208 u99 99),Z3739,Z3739⟩⟩,⟨⟨Z833,(R Z5116 u84 84),(R (R Z7651 u28 28) u119 119),Z833⟩,⟨(R u104 Z1857 104),(R (R Z5412 u90 90) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2940 57),Z5744,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4059 u90 90),(R Z6378 u101 101),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4911 u84 84),(R (R Z6632 u99 99) u101 101),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z5211,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2219,(R Z5523 u93 93),Z2219,Z2219⟩,⟨Z3326,(R Z5859 u117 117),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z467 76),(R Z4977 u93 93),(R Z6861 u116 116),(R u76 Z467 76)⟩,⟨Z1392,Z5298,Z1392,Z1392⟩,⟨Z2396,Z5590,Z2396,Z2396⟩,⟨Z3568,(R Z6074 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z663,(R Z5061 u84 84),(R (R Z7472 u99 99) u116 116),Z663⟩,⟨Z1726,(R Z5364 u90 90),Z1726,Z1726⟩,⟨Z2672,Z5670,Z2672,Z2672⟩,⟨Z3787,Z6252,Z3787,Z3787⟩⟩,⟨⟨Z878,(R (R Z5134 u84 84) u117 117),(R (R (R Z7748 u28 28) u99 99) u101 101),Z878⟩,⟨(R u104 Z1963 104),(R Z5428 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2959 121),Z5766,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4239 u117 117),Z6434,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4928,(R (R Z6702 u111 111) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1189,(R Z5230 u93 93),Z1189,Z1189⟩,⟨Z2254,(R Z5541 u93 93),Z2254,Z2254⟩,⟨Z3382,Z5962,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z529 76),Z4994,(R Z6997 u28 28),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5316 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5607,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3641,Z6118,Z3641,Z3641⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5078 u84 84) u90 90),(R (R Z7550 u99 99) u116 116),(R Z703 u94 94)⟩,⟨Z1753,(R Z5380 u90 90),Z1753,Z1753⟩,⟨Z2690,Z5687,Z2690,Z2690⟩,⟨Z3826,Z6298,Z3826,Z3826⟩⟩,⟨⟨Z926,(R Z5154 u84 84),(R Z7783 u101 101),Z926⟩,⟨Z2083,Z5447,Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z5792 u117 117),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4295 u90 90),(R Z6486 u116 116),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4401 u93 93),(R (R Z6544 u28 28) u99 99),(R u65 Z21 65)⟩,⟨(R Z992 u28 28),(R Z5182 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2145,Z5492,Z2145,Z2145⟩,⟨(R (R Z3118 u116 116) u128 128),Z5818,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4948 u90 90) u117 117),(R Z6804 u116 116),(R (R u7 Z317 7) u39 39)⟩,⟨(R u57 Z1251 57),Z5253,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2282,(R (R Z5562 u93 93) u117 117),Z2282,Z2282⟩,⟨Z3470,(R Z6004 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z590 76),Z5026,(R Z7225 u116 116),(R u76 Z590 76)⟩,⟨(R (R Z1604 u79 79) u87 87),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨Z2605,Z5631,Z2605,Z2605⟩,⟨Z3712,Z6180,Z3712,Z3712⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5104 u84 84) u93 93),(R Z7602 u111 111),(R Z783 u12 12)⟩,⟨Z1822,(R Z5400 u90 90),Z1822,Z1822⟩,⟨Z2838,Z5707,Z2838,Z2838⟩,⟨Z3875,Z6350,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4579,(R Z6592 u111 111),(R u1 Z45 1)⟩,⟨Z1079,(R Z5198 u90 90),Z1079,Z1079⟩,⟨Z2188,(R Z5511 u93 93),Z2188,Z2188⟩,⟨(R (R Z3233 u61 61) u64 64),Z5846,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4965,(R (R Z6841 u28 28) u99 99),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),Z5278,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z5578 u93 93),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3519,Z6042,Z3519,Z3519⟩⟩,⟨⟨Z625,Z5045,(R Z7375 u116 116),Z625⟩,⟨(R u1 Z1663 1),(R Z5352 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2638,Z5650,Z2638,Z2638⟩,⟨Z3759,(R Z6224 u111 111),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z847 65),(R Z5121 u84 84),(R Z7688 u28 28),(R u65 Z847 65)⟩,⟨Z1876,(R Z5416 u90 90),Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z5750,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4107 u117 117),(R Z6392 u111 111),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4915 u84 84),(R (R Z6648 u99 99) u116 116),Z141⟩,⟨(R Z1128 u94 94),Z5217,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2238 u111 111),(R Z5527 u93 93),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3341,(R Z5864 u117 117),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z479 76),Z4981,(R Z6879 u116 116),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),Z5304,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2408,(R Z5594 u117 117),Z2408,Z2408⟩,⟨Z3574,(R Z6092 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z679,(R Z5066 u84 84),(R Z7494 u99 99),Z679⟩,⟨Z1732,(R Z5368 u90 90),Z1732,Z1732⟩,⟨Z2676,Z5674,Z2676,Z2676⟩,⟨Z3800,Z6260,Z3800,Z3800⟩⟩,⟨⟨Z885,(R Z5138 u84 84),(R (R Z7755 u28 28) u101 101),Z885⟩,⟨(R Z1975 u101 101),Z5432,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u121 Z2963 121),Z5772,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z6446 u119 119),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨Z270,Z4932,(R (R Z6712 u116 116) u119 119),Z270⟩,⟨Z1200,(R Z5234 u93 93),Z1200,Z1200⟩,⟨(R Z2264 u12 12),(R Z5546 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3388,Z5970,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z574 76),(R Z4998 u117 117),(R Z7032 u116 116),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5320 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2518 57),(R Z5613 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z6134,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5082 u84 84) u90 90),(R Z7568 u28 28),(R u7 Z713 7)⟩,⟨Z1758,(R Z5384 u90 90),Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z5691,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,Z6308,Z3830,Z3830⟩⟩,⟨⟨Z943,(R Z5159 u84 84),(R (R Z7796 u116 116) u119 119),Z943⟩,⟨(R u57 Z2093 57),Z5453,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3045 121),Z5796,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4307 u90 90),(R Z6494 u28 28),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4409 u93 93),(R Z6556 u28 28),(R u65 Z32 65)⟩,⟨Z1032,(R Z5186 u84 84),Z1032,Z1032⟩,⟨(R Z2160 u58 58),Z5496,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z5828 u117 117),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4952 u93 93),Z6809,(R u7 Z339 7)⟩,⟨(R u30 Z1293 30),Z5257,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u76 Z2286 76),(R Z5566 u93 93),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3477,Z6016,Z3477,Z3477⟩⟩,⟨⟨(R u76 Z594 76),(R Z5032 u117 117),(R Z7262 u111 111),(R u76 Z594 76)⟩,⟨(R u30 Z1609 30),(R Z5340 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2611,Z5635,Z2611,Z2611⟩,⟨Z3719,Z6188,Z3719,Z3719⟩⟩,⟨⟨Z800,(R (R Z5108 u84 84) u93 93),(R (R Z7615 u99 99) u111 111),Z800⟩,⟨Z1832,(R (R Z5404 u90 90) u117 117),Z1832,Z1832⟩,⟨Z2878,Z5719,Z2878,Z2878⟩,⟨Z3883,Z6360,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4717 u117 117),(R Z6602 u99 99),(R u65 Z65 65)⟩,⟨(R Z1099 u54 54),(R Z5202 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2194,(R Z5515 u93 93),Z2194,Z2194⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),Z5851,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩⟩,⟨⟨Z440,(R Z4969 u93 93),(R (R Z6846 u28 28) u116 116),Z440⟩,⟨Z1379,Z5287,Z1379,Z1379⟩,⟨(R u126 Z2382 126),(R (R Z5582 u93 93) u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3525,Z6052,Z3525,Z3525⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5051 u117 117),(R Z7409 u116 116),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5356 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5661,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3775,Z6234,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z854 65),(R Z5126 u84 84),(R Z7728 u116 116),(R u65 Z854 65)⟩,⟨Z1924,(R Z5420 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z5754,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4127 u84 84) u90 90),Z6404,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4920 u84 84),(R Z6660 u101 101),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),Z5221,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z5531 u93 93),Z2242,Z2242⟩,⟨Z3355,Z5868,Z3355,Z3355⟩⟩,⟨⟨Z493,Z4985,(R Z6939 u99 99),Z493⟩,⟨(R u30 Z1450 30),(R Z5308 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2426 u39 39),Z5598,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3591,Z6102,Z3591,Z3591⟩⟩,⟨⟨Z685,(R Z5070 u84 84),(R Z7500 u119 119),Z685⟩,⟨Z1739,(R Z5372 u90 90),Z1739,Z1739⟩,⟨Z2680,Z5678,Z2680,Z2680⟩,⟨Z3806,Z6278,Z3806,Z3806⟩⟩,⟨⟨Z909,(R Z5145 u84 84),(R (R (R Z7766 u28 28) u111 111) u116 116),Z909⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5436,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5780,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4271 u90 90),(R Z6456 u28 28),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨Z292,Z4936,(R Z6757 u99 99),Z292⟩,⟨Z1206,Z5241,Z1206,Z1206⟩,⟨Z2269,(R Z5550 u93 93),Z2269,Z2269⟩,⟨Z3417,Z5978,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z578 76),Z5007,Z7057,(R u76 Z578 76)⟩,⟨Z1554,(R Z5324 u90 90),Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z5617,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R Z6148 u101 101),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5086 u84 84) u90 90),(R Z7581 u99 99),(R u7 Z720 7)⟩,⟨Z1762,(R Z5388 u90 90),Z1762,Z1762⟩,⟨(R u126 Z2812 126),Z5695,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3837,Z6316,Z3837,Z3837⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5163 u84 84),(R Z7813 u116 116),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),Z5471,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3055 121),Z5800,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4347,(R Z6512 u101 101),Z4347,Z4347⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4383 u93 93),(R Z6528 u116 116),(R u1 Z6 1)⟩,⟨Z976,(R Z5172 u84 84),(R (R (R Z7830 u99 99) u111 111) u116 116),Z976⟩,⟨(R u121 Z2123 121),Z5478,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z5806,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4941 u90 90),Z6785,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5246,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u76 Z2275 76),(R (R Z5555 u93 93) u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3428,(R Z5990 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z583 76),(R Z5017 u117 117),(R (R Z7134 u28 28) u111 111),(R u76 Z583 76)⟩,⟨Z1574,(R (R Z5329 u90 90) u93 93),Z1574,Z1574⟩,⟨Z2576,Z5624,Z2576,Z2576⟩,⟨Z3671,(R Z6166 u119 119),Z3671,Z3671⟩⟩,⟨⟨Z762,(R Z5096 u84 84),(R (R Z7590 u28 28) u99 99),Z762⟩,⟨(R Z1788 u39 39),(R (R Z5393 u90 90) u117 117),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2821 u117 117),Z5700,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3860,(R Z6328 u101 101),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4423,(R (R Z6566 u28 28) u119 119),(R u1 Z38 1)⟩,⟨Z1049,(R Z5191 u84 84),Z1049,Z1049⟩,⟨Z2173,Z5501,Z2173,Z2173⟩,⟨(R u126 Z3204 126),Z5836,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4958,(R Z6827 u116 116),(R u1 Z392 1)⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨Z2306,(R Z5571 u93 93),Z2306,Z2306⟩,⟨Z3503,(R Z6026 u119 119),Z3503,Z3503⟩⟩,⟨⟨Z599,Z5037,(R Z7288 u116 116),Z599⟩,⟨Z1640,(R Z5345 u90 90),Z1640,Z1640⟩,⟨Z2619,Z5640,Z2619,Z2619⟩,⟨Z3735,Z6200,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5113 u84 84) u93 93),(R (R Z7631 u111 111) u119 119),(R u1 Z817 1)⟩,⟨(R Z1843 u40 40),(R Z5409 u90 90),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u104 Z2920 104),Z5735,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4053,Z6370,Z4053,Z4053⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4908 u84 84),(R Z6624 u116 116),(R u65 Z70 65)⟩,⟨Z1115,(R Z5207 u90 90),Z1115,Z1115⟩,⟨Z2210,(R Z5520 u93 93),Z2210,Z2210⟩,⟨Z3322,Z5856,Z3322,Z3322⟩⟩,⟨⟨(R Z461 u12 12),(R Z4974 u93 93),(R Z6855 u119 119),(R Z461 u12 12)⟩,⟨Z1389,Z5293,Z1389,Z1389⟩,⟨(R u126 Z2391 126),Z5587,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,Z6066,Z3550,Z3550⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5057 u84 84) u90 90),(R Z7459 u116 116),(R u30 Z655 30)⟩,⟨Z1720,(R Z5361 u90 90),Z1720,Z1720⟩,⟨Z2669,Z5667,Z2669,Z2669⟩,⟨Z3783,Z6244,Z3783,Z3783⟩⟩,⟨⟨Z868,(R Z5131 u84 84),(R (R Z7742 u28 28) u101 101),Z868⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5425 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z5760,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4199 u93 93),(R Z6422 u99 99),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4925,(R Z6694 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5227 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R (R Z5538 u93 93) u117 117),Z2248,Z2248⟩,⟨Z3375,Z5956,Z3375,Z3375⟩⟩,⟨⟨Z519,Z4990,(R Z6992 u28 28),Z519⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5313 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5604 u117 117),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3620,Z6112,Z3620,Z3620⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5075 u84 84) u90 90),(R (R Z7529 u28 28) u116 116),(R Z699 u94 94)⟩,⟨Z1749,(R Z5377 u90 90),Z1749,Z1749⟩,⟨Z2685,(R Z5683 u117 117),Z2685,Z2685⟩,⟨Z3823,(R Z6292 u119 119),Z3823,Z3823⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5151 u84 84),(R (R Z7779 u99 99) u111 111),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z2070 104),Z5443,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3022 57),Z5788,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4287 u90 90),Z6478,(R Z4287 u90 90),(R Z4287 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4393 u93 93),(R Z6538 u28 28),(R u1 Z16 1)⟩,⟨Z983,(R (R Z5179 u84 84) u117 117),(R (R Z7849 u111 111) u116 116),Z983⟩,⟨Z2131,Z5486,Z2131,Z2131⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z5815,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4945 u90 90),Z6795,(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z5250,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2279,(R Z5559 u93 93),Z2279,Z2279⟩,⟨Z3446,Z5998,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z587 76),Z5021,(R (R Z7172 u116 116) u119 119),(R u76 Z587 76)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5333 u90 90) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5628 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3707,Z6174,Z3707,Z3707⟩⟩,⟨⟨(R Z779 u12 12),(R Z5101 u84 84),(R (R Z7595 u28 28) u116 116),(R Z779 u12 12)⟩,⟨Z1818,(R Z5397 u90 90),Z1818,Z1818⟩,⟨Z2830,(R Z5704 u117 117),Z2830,Z2830⟩,⟨Z3864,(R Z6342 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4539 u117 117),(R Z6580 u101 101),(R u1 Z42 1)⟩,⟨Z1076,(R Z5195 u90 90),Z1076,Z1076⟩,⟨Z2185,Z5508,Z2185,Z2185⟩,⟨Z3211,Z5841,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R Z4962 u117 117),(R Z6837 u116 116),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5275,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5575 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3512,Z6034,Z3512,Z3512⟩⟩,⟨⟨Z620,Z5042,(R (R Z7355 u28 28) u99 99),Z620⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5349 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2634,(R Z5647 u117 117),Z2634,Z2634⟩,⟨Z3756,(R Z6212 u101 101),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),(R Z5117 u84 84),(R Z7665 u116 116),(R u65 Z840 65)⟩,⟨Z1859,(R (R Z5413 u90 90) u117 117),Z1859,Z1859⟩,⟨(R u57 Z2941 57),Z5746,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4065 u93 93),(R Z6380 u101 101),(R Z4065 u93 93),(R Z4065 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4912 u84 84),(R Z6638 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),Z5213,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2225,(R Z5524 u93 93),Z2225,Z2225⟩,⟨Z3335,Z5860,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z470 76),(R Z4978 u93 93),(R Z6865 u99 99),(R u76 Z470 76)⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨Z2402,Z5591,Z2402,Z2402⟩,⟨Z3569,(R Z6078 u101 101),Z3569,Z3569⟩⟩,⟨⟨(R u30 Z664 30),(R Z5062 u84 84),(R Z7484 u116 116),(R u30 Z664 30)⟩,⟨Z1727,(R Z5365 u90 90),Z1727,Z1727⟩,⟨Z2673,Z5671,Z2673,Z2673⟩,⟨Z3789,(R Z6254 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z879,(R Z5135 u84 84),(R (R (R Z7751 u28 28) u99 99) u111 111),Z879⟩,⟨(R u104 Z1966 104),(R Z5429 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2960 121),Z5768,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4243,(R Z6440 u111 111),Z4243,Z4243⟩⟩⟩,⟨⟨⟨Z247,Z4929,(R (R Z6704 u111 111) u116 116),Z247⟩,⟨Z1193,(R (R Z5231 u93 93) u117 117),Z1193,Z1193⟩,⟨Z2256,(R Z5542 u93 93),Z2256,Z2256⟩,⟨Z3384,Z5964,Z3384,Z3384⟩⟩,⟨⟨Z535,Z4995,(R (R Z6999 u28 28) u116 116),Z535⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5317 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2507,Z5608,Z2507,Z2507⟩,⟨Z3642,Z6120,Z3642,Z3642⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5079 u84 84) u90 90),(R (R Z7555 u101 101) u116 116),(R Z704 u94 94)⟩,⟨Z1754,(R Z5381 u90 90),Z1754,Z1754⟩,⟨Z2731,Z5688,Z2731,Z2731⟩,⟨Z3827,Z6300,Z3827,Z3827⟩⟩,⟨⟨Z938,(R Z5155 u84 84),(R Z7791 u111 111),Z938⟩,⟨(R u57 Z2086 57),Z5449,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z5793,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4297 u90 90) u117 117),(R Z6488 u116 116),(R (R Z4297 u90 90) u117 117),(R (R Z4297 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4403 u93 93),(R (R Z6546 u28 28) u101 101),(R u65 Z22 65)⟩,⟨(R Z994 u28 28),(R (R Z5183 u84 84) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2151,Z5493,Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z5819 u117 117),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4949 u90 90),(R Z6805 u119 119),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5254 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2283 76),(R Z5563 u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3471,(R Z6006 u101 101),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z591 76),Z5027,(R (R Z7255 u28 28) u116 116),(R u76 Z591 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R Z5337 u90 90) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R Z2607 u116 116),Z5632,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3713,Z6182,Z3713,Z3713⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5105 u84 84) u93 93),(R Z7603 u116 116),(R Z784 u12 12)⟩,⟨Z1826,(R Z5401 u90 90),Z1826,Z1826⟩,⟨Z2840,Z5714,Z2840,Z2840⟩,⟨Z3880,Z6352,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4633 u117 117),(R Z6594 u116 116),(R u65 Z62 65)⟩,⟨Z1082,(R Z5199 u90 90),Z1082,Z1082⟩,⟨Z2189,(R Z5512 u93 93),Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5847 u117 117),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4966 u93 93),(R (R Z6842 u28 28) u101 101),(R u65 Z428 65)⟩,⟨Z1372,Z5280,Z1372,Z1372⟩,⟨(R Z2346 u101 101),(R Z5579 u93 93),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3521,Z6044,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5046,(R Z7392 u111 111),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u1 Z1666 1),(R Z5353 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2660 u99 99) u116 116) u119 119),Z5651,(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R (R Z2660 u99 99) u116 116) u119 119)⟩,⟨Z3760,(R Z6226 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z849 65),(R Z5122 u84 84),(R Z7693 u28 28),(R u65 Z849 65)⟩,⟨Z1879,(R Z5417 u90 90),Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5751,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4121 u84 84),(R Z6394 u116 116),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨Z157,(R Z4916 u84 84),(R (R Z6650 u99 99) u119 119),Z157⟩,⟨(R u7 Z1132 7),(R Z5218 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2239 u99 99),(R (R Z5528 u93 93) u117 117),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3351,(R Z5865 u117 117),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z481 76),Z4982,(R (R Z6883 u116 116) u119 119),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),Z5305,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2411,Z5595,Z2411,Z2411⟩,⟨Z3575,(R Z6094 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z680,(R Z5067 u84 84),(R Z7495 u101 101),Z680⟩,⟨Z1734,(R (R Z5369 u90 90) u117 117),Z1734,Z1734⟩,⟨Z2677,Z5675,Z2677,Z2677⟩,⟨Z3801,Z6262,Z3801,Z3801⟩⟩,⟨⟨Z887,(R Z5142 u84 84),(R (R (R Z7756 u28 28) u101 101) u111 111),Z887⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5433,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u121 Z2964 121),Z5773,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4261 u90 90),(R Z6448 u119 119),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨Z271,(R Z4933 u117 117),(R Z6738 u28 28),Z271⟩,⟨Z1201,Z5237,Z1201,Z1201⟩,⟨(R Z2265 u12 12),(R (R Z5547 u93 93) u117 117),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3390,Z5972,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z575 76),Z5000,(R (R Z7036 u116 116) u119 119),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5321 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2521 57),Z5614,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,Z6136,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5083 u84 84) u90 90),(R Z7576 u116 116),(R u7 Z714 7)⟩,⟨Z1759,(R Z5385 u90 90),Z1759,Z1759⟩,⟨(R (R Z2743 u54 54) u61 61),Z5692,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3831,(R Z6310 u28 28),Z3831,Z3831⟩⟩,⟨⟨Z958,(R Z5160 u84 84),(R Z7799 u99 99),Z958⟩,⟨(R u57 Z2095 57),Z5462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z5797,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4309 u90 90),(R Z6496 u28 28),(R Z4309 u90 90),(R Z4309 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4411 u93 93),(R (R Z6558 u28 28) u111 111),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5187 u84 84) u117 117),Z1038,Z1038⟩,⟨(R (R Z2161 u46 46) u58 58),Z5497,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z5829,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4954,(R Z6811 u99 99),(R u7 Z340 7)⟩,⟨(R u30 Z1294 30),Z5258,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u76 Z2287 76),(R Z5567 u93 93),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3489,(R Z6018 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z595 76),Z5033,(R Z7263 u116 116),(R u76 Z595 76)⟩,⟨Z1614,(R Z5341 u90 90),Z1614,Z1614⟩,⟨(R Z2612 u116 116),Z5636,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3725,Z6192,Z3725,Z3725⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5109 u84 84) u93 93),(R (R Z7616 u99 99) u116 116),(R u76 Z803 76)⟩,⟨Z1833,(R Z5405 u90 90),Z1833,Z1833⟩,⟨Z2885,Z5723,Z2885,Z2885⟩,⟨Z3884,(R Z6362 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4904 u84 84),(R Z6608 u101 101),(R u65 Z66 65)⟩,⟨Z1103,(R Z5203 u90 90),Z1103,Z1103⟩,⟨Z2196,(R Z5516 u93 93),Z2196,Z2196⟩,⟨Z3318,Z5852,Z3318,Z3318⟩⟩,⟨⟨Z447,(R Z4970 u93 93),Z6848,Z447⟩,⟨Z1384,Z5289,Z1384,Z1384⟩,⟨(R u126 Z2384 126),(R (R Z5583 u93 93) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3528,Z6056,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5052 u117 117),Z7412,(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z5357 u90 90),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u119 119),Z5663,(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R (R Z2664 u99 99) u116 116) u119 119)⟩,⟨Z3776,Z6236,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z856 65),(R Z5127 u84 84),(R Z7733 u28 28),(R u65 Z856 65)⟩,⟨Z1931,(R Z5421 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z5755,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4133 u84 84) u93 93),Z6408,(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨Z164,(R Z4921 u90 90),(R (R Z6664 u101 101) u111 111),Z164⟩,⟨(R u7 Z1141 7),(R Z5222 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R Z5532 u93 93),Z2243,Z2243⟩,⟨Z3357,(R Z5869 u117 117),Z3357,Z3357⟩⟩,⟨⟨(R Z514 u12 12),Z4986,Z6942,(R Z514 u12 12)⟩,⟨(R u30 Z1453 30),(R Z5309 u117 117),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2454,Z5599,Z2454,Z2454⟩,⟨Z3609,Z6104,Z3609,Z3609⟩⟩,⟨⟨Z687,(R Z5071 u84 84),(R Z7512 u28 28),Z687⟩,⟨Z1740,(R Z5373 u90 90),Z1740,Z1740⟩,⟨Z2681,Z5679,Z2681,Z2681⟩,⟨Z3808,Z6280,Z3808,Z3808⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5146 u84 84),(R (R (R Z7768 u28 28) u116 116) u119 119),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5437,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z3018,Z5782,Z3018,Z3018⟩,⟨(R Z4275 u90 90),Z6460,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨Z293,(R Z4937 u90 90),(R Z6769 u28 28),Z293⟩,⟨Z1207,Z5242,Z1207,Z1207⟩,⟨Z2270,(R Z5551 u93 93),Z2270,Z2270⟩,⟨Z3422,Z5980,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z579 76),Z5012,Z7064,(R u76 Z579 76)⟩,⟨Z1557,(R Z5325 u90 90),Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z5618,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,Z6154,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5087 u84 84) u90 90),Z7584,(R u7 Z722 7)⟩,⟨Z1763,(R Z5389 u90 90),Z1763,Z1763⟩,⟨(R u126 Z2813 126),Z5696,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3840,Z6318,Z3840,Z3840⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5167 u84 84),(R (R Z7817 u116 116) u119 119),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z5472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3056 121),Z5802,(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨Z4365,Z6518,Z4365,Z4365⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4387 u93 93),(R Z6532 u119 119),(R u1 Z7 1)⟩,⟨Z977,(R Z5173 u84 84),(R (R (R Z7831 u99 99) u111 111) u119 119),Z977⟩,⟨(R u121 Z2125 121),Z5479,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3069,Z5809,Z3069,Z3069⟩⟩,⟨⟨(R Z298 u69 69),(R Z4942 u90 90),(R Z6786 u99 99),(R Z298 u69 69)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5247,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2276,(R Z5556 u93 93),Z2276,Z2276⟩,⟨Z3430,(R Z5992 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z584 76),Z5018,(R (R Z7135 u28 28) u116 116),(R u76 Z584 76)⟩,⟨Z1577,(R (R Z5330 u90 90) u93 93),Z1577,Z1577⟩,⟨(R (R Z2581 u54 54) u58 58),Z5625,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3672,(R Z6168 u119 119),Z3672,Z3672⟩⟩,⟨⟨Z773,(R Z5097 u84 84),(R (R Z7591 u28 28) u101 101),Z773⟩,⟨Z1789,(R Z5394 u90 90),Z1789,Z1789⟩,⟨Z2826,Z5701,Z2826,Z2826⟩,⟨Z3861,Z6334,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4425,(R (R Z6568 u28 28) u119 119),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5192 u84 84),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2177,Z5502,Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z5837,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4959,(R Z6829 u28 28),(R u1 Z398 1)⟩,⟨Z1355,Z5268,Z1355,Z1355⟩,⟨Z2310,(R Z5572 u93 93),Z2310,Z2310⟩,⟨Z3505,(R Z6028 u119 119),Z3505,Z3505⟩⟩,⟨⟨Z606,(R Z5038 u117 117),Z7303,Z606⟩,⟨Z1649,(R Z5346 u90 90),Z1649,Z1649⟩,⟨Z2620,Z5642,Z2620,Z2620⟩,⟨Z3737,Z6202,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5114 u84 84) u93 93),(R (R Z7632 u116 116) u119 119),(R u1 Z823 1)⟩,⟨(R Z1844 u40 40),(R Z5410 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),Z5736,(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,⟨Z4055,(R Z6374 u99 99),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4909 u84 84),(R Z6626 u119 119),(R u65 Z71 65)⟩,⟨Z1118,(R Z5208 u93 93),Z1118,Z1118⟩,⟨Z2212,(R Z5521 u93 93),Z2212,Z2212⟩,⟨Z3323,(R Z5857 u117 117),Z3323,Z3323⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4975 u93 93) u117 117),(R Z6856 u99 99),(R Z462 u12 12)⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨(R u126 Z2393 126),Z5588,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3563,Z6068,Z3563,Z3563⟩⟩,⟨⟨Z657,(R Z5058 u84 84),(R Z7461 u99 99),Z657⟩,⟨Z1723,(R Z5362 u90 90),Z1723,Z1723⟩,⟨Z2670,(R Z5668 u117 117),Z2670,Z2670⟩,⟨Z3784,Z6246,Z3784,Z3784⟩⟩,⟨⟨Z875,(R Z5132 u84 84),(R (R Z7745 u28 28) u111 111),Z875⟩,⟨(R u104 Z1961 104),(R Z5426 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2957 121),Z5761,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4211,(R Z6424 u99 99),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4926,(R Z6698 u119 119),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5228 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,(R Z5539 u93 93),Z2250,Z2250⟩,⟨Z3376,Z5958,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z522 76),Z4992,(R Z6993 u28 28),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5314 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u104 Z2491 104),Z5605,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3632,Z6114,Z3632,Z3632⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5076 u84 84) u90 90),(R Z7537 u116 116),(R Z701 u94 94)⟩,⟨Z1750,(R (R Z5378 u90 90) u117 117),Z1750,Z1750⟩,⟨Z2686,Z5685,Z2686,Z2686⟩,⟨Z3824,Z6294,Z3824,Z3824⟩⟩,⟨⟨Z917,(R Z5152 u84 84),(R (R Z7780 u99 99) u116 116),Z917⟩,⟨(R u104 Z2073 104),Z5445,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3029 57),Z5790,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4289 u90 90),Z6480,(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4395 u93 93),(R Z6540 u28 28),(R u1 Z17 1)⟩,⟨Z986,(R Z5180 u84 84),(R (R Z7851 u116 116) u119 119),Z986⟩,⟨Z2136,Z5487,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5816,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4946 u90 90),(R Z6796 u28 28),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z5251,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,(R Z5560 u93 93),Z2280,Z2280⟩,⟨Z3447,Z6000,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z588 76),Z5022,(R Z7200 u116 116),(R u76 Z588 76)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z5334 u90 90) u93 93),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5629,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3708,Z6176,Z3708,Z3708⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5102 u84 84) u93 93),(R (R Z7596 u28 28) u119 119),(R Z780 u12 12)⟩,⟨Z1820,(R Z5398 u90 90),Z1820,Z1820⟩,⟨Z2834,Z5705,Z2834,Z2834⟩,⟨Z3866,(R Z6344 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4543,Z6586,(R u1 Z43 1)⟩,⟨Z1077,(R Z5196 u90 90),Z1077,Z1077⟩,⟨Z2186,(R Z5509 u93 93),Z2186,Z2186⟩,⟨Z3231,Z5842,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),Z4963,(R Z6839 u28 28),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5276,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5576 u93 93),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3515,Z6036,Z3515,Z3515⟩⟩,⟨⟨Z621,(R Z5043 u117 117),(R Z7358 u28 28),Z621⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5350 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2635,(R Z5648 u117 117),Z2635,Z2635⟩,⟨Z3757,Z6218,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z843 65),(R Z5118 u84 84),(R (R Z7671 u99 99) u116 116),(R u65 Z843 65)⟩,⟨(R u104 Z1862 104),(R (R Z5414 u90 90) u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2945 57),(R Z5747 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4067 u93 93),Z6386,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4913 u84 84),(R (R Z6644 u99 99) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),Z5215,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5525 u93 93),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3337,Z5861,Z3337,Z3337⟩⟩,⟨⟨Z473,Z4979,(R (R Z6867 u99 99) u116 116),Z473⟩,⟨(R u76 Z1426 76),Z5302,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2404,Z5592,Z2404,Z2404⟩,⟨Z3570,(R Z6080 u101 101),Z3570,Z3570⟩⟩,⟨⟨(R u30 Z666 30),(R Z5063 u84 84),Z7490,(R u30 Z666 30)⟩,⟨Z1729,(R Z5366 u90 90),Z1729,Z1729⟩,⟨Z2674,Z5672,Z2674,Z2674⟩,⟨Z3792,(R Z6256 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z880,(R Z5136 u84 84),(R (R (R Z7752 u28 28) u99 99) u116 116),Z880⟩,⟨Z1968,(R Z5430 u93 93),Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z5770 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4251,(R Z6442 u116 116),Z4251,Z4251⟩⟩⟩,⟨⟨⟨Z268,Z4930,(R (R Z6708 u111 111) u119 119),Z268⟩,⟨Z1195,(R Z5232 u93 93),Z1195,Z1195⟩,⟨Z2259,(R Z5543 u93 93),Z2259,Z2259⟩,⟨Z3385,Z5966,Z3385,Z3385⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4996,(R Z7014 u116 116),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5318 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2509 57),Z5610,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z6122,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5080 u84 84) u90 90),(R Z7562 u116 116),(R u7 Z707 7)⟩,⟨Z1755,(R Z5382 u90 90),Z1755,Z1755⟩,⟨Z2735,(R Z5689 u117 117),Z2735,Z2735⟩,⟨Z3828,Z6302,Z3828,Z3828⟩⟩,⟨⟨Z940,(R Z5157 u84 84),(R Z7792 u116 116),Z940⟩,⟨(R u57 Z2089 57),(R Z5450 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z5794,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z6490 u119 119),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4405 u93 93) u117 117),(R (R Z6548 u28 28) u101 101),(R u65 Z23 65)⟩,⟨(R Z996 u28 28),(R Z5184 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5494,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z5820,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4950 u90 90),Z6807,(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z5255,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),(R Z5564 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3472,(R Z6008 u101 101),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z592 76),Z5028,(R Z7258 u99 99),(R u76 Z592 76)⟩,⟨Z1606,(R (R Z5338 u90 90) u93 93),Z1606,Z1606⟩,⟨(R Z2608 u116 116),Z5633,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3716,Z6184,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5106 u84 84) u93 93),(R Z7604 u119 119),(R u76 Z796 76)⟩,⟨Z1827,(R Z5402 u90 90),Z1827,Z1827⟩,⟨(R Z2849 u39 39),Z5715,(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3881,Z6354,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4679 u117 117),(R Z6596 u116 116),(R u65 Z63 65)⟩,⟨Z1088,(R Z5200 u90 90),Z1088,Z1088⟩,⟨Z2191,(R Z5513 u93 93),Z2191,Z2191⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),(R Z5849 u117 117),(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4967 u93 93),(R Z6844 u28 28),(R u65 Z431 65)⟩,⟨Z1373,Z5284,Z1373,Z1373⟩,⟨(R u126 Z2377 126),(R Z5580 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,Z6046,Z3522,Z3522⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5048,Z7398,(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5354 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2661 u116 116) u119 119),Z5652,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3762,(R Z6228 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5123 u84 84) u117 117),(R (R Z7695 u28 28) u116 116),(R u65 Z851 65)⟩,⟨(R Z1893 u39 39),(R Z5418 u93 93),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 Z2949 121),Z5752,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4123 u84 84),(R Z6398 u119 119),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4917 u84 84) u117 117),(R (R Z6652 u99 99) u119 119),Z160⟩,⟨(R u7 Z1135 7),Z5219,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z5529 u93 93),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3352,Z5866,Z3352,Z3352⟩⟩,⟨⟨Z484,Z4983,Z6897,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),Z5306,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2413,Z5596,Z2413,Z2413⟩,⟨Z3577,(R Z6098 u119 119),Z3577,Z3577⟩⟩,⟨⟨Z682,(R Z5068 u84 84),Z7497,Z682⟩,⟨Z1735,(R Z5370 u90 90),Z1735,Z1735⟩,⟨Z2678,(R Z5676 u117 117),Z2678,Z2678⟩,⟨Z3803,(R Z6268 u99 99),Z3803,Z3803⟩⟩,⟨⟨Z889,(R Z5143 u84 84),(R (R (R Z7757 u28 28) u101 101) u116 116),Z889⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5434,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5777,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4263 u90 90),Z6452,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨Z290,Z4934,Z6739,Z290⟩,⟨Z1203,Z5238,Z1203,Z1203⟩,⟨(R Z2266 u12 12),(R Z5548 u93 93),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3413,Z5974,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z576 76),Z5001,Z7054,(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5322 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2522 57),Z5615,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,Z6138,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7578 u28 28),(R u7 Z716 7)⟩,⟨Z1760,(R (R Z5386 u90 90) u117 117),Z1760,Z1760⟩,⟨(R (R Z2744 u54 54) u61 61),Z5693,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,(R Z6312 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5161 u84 84) u117 117),(R (R Z7801 u99 99) u116 116),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2100 57),Z5463,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),(R Z5798 u117 117),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4311 u90 90),Z6500,(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4415 u93 93),(R (R Z6560 u28 28) u111 111),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1044,(R (R Z5188 u84 84) u117 117),Z1044,Z1044⟩,⟨(R (R Z2162 u46 46) u58 58),Z5498,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z5831,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4955,Z6814,(R u7 Z342 7)⟩,⟨Z1296,Z5263,Z1296,Z1296⟩,⟨(R u76 Z2288 76),(R (R Z5568 u93 93) u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3491,(R Z6020 u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z596 76),Z5034,(R Z7270 u116 116),(R u76 Z596 76)⟩,⟨(R u30 Z1620 30),(R Z5342 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2613,Z5637,Z2613,Z2613⟩,⟨Z3729,(R Z6194 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5110 u84 84) u93 93),(R Z7627 u111 111),(R (R Z808 u72 72) u79 79)⟩,⟨Z1834,(R Z5406 u90 90),Z1834,Z1834⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z5724,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z3885,(R Z6364 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4905 u84 84) u90 90),Z6614,(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5204 u90 90) u117 117),Z1105,Z1105⟩,⟨Z2198,(R (R Z5517 u93 93) u117 117),Z2198,Z2198⟩,⟨Z3319,(R Z5853 u117 117),Z3319,Z3319⟩⟩,⟨⟨Z450,(R Z4971 u93 93),(R Z6849 u99 99),Z450⟩,⟨Z1386,Z5290,Z1386,Z1386⟩,⟨(R u126 Z2386 126),(R Z5584 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3534,Z6060,Z3534,Z3534⟩⟩,⟨⟨Z652,(R Z5053 u117 117),(R Z7413 u28 28),Z652⟩,⟨Z1712,(R Z5358 u90 90),Z1712,Z1712⟩,⟨(R (R Z2665 u99 99) u119 119),Z5664,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3778,Z6238,Z3778,Z3778⟩⟩,⟨⟨Z859,(R Z5128 u84 84),(R (R Z7734 u28 28) u99 99),Z859⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5422 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z5756,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z6410 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4922,(R (R Z6666 u101 101) u116 116),(R Z165 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5223 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R Z5534 u93 93),Z2244,Z2244⟩,⟨Z3359,(R Z5871 u117 117),Z3359,Z3359⟩⟩,⟨⟨(R Z515 u12 12),(R Z4987 u117 117),(R Z6961 u28 28),(R Z515 u12 12)⟩,⟨Z1458,Z5310,Z1458,Z1458⟩,⟨Z2461,Z5601,Z2461,Z2461⟩,⟨Z3610,Z6106,Z3610,Z3610⟩⟩,⟨⟨Z689,(R Z5072 u84 84),Z7518,Z689⟩,⟨Z1741,(R Z5374 u90 90),Z1741,Z1741⟩,⟨Z2682,Z5680,Z2682,Z2682⟩,⟨Z3809,(R Z6284 u111 111),Z3809,Z3809⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5148 u84 84),(R Z7769 u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5438,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u57 Z3019 57),(R Z5783 u117 117),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4279 u90 90),Z6462,(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4938 u90 90) u93 93),Z6779,(R (R Z294 u69 69) u72 72)⟩,⟨Z1223,(R Z5243 u117 117),Z1223,Z1223⟩,⟨Z2271,(R Z5552 u93 93),Z2271,Z2271⟩,⟨Z3424,Z5982,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z580 76),Z5014,Z7078,(R u76 Z580 76)⟩,⟨Z1560,(R Z5326 u90 90),Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z5619,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z6158 u111 111),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5088 u84 84) u93 93),(R Z7586 u116 116),(R u7 Z723 7)⟩,⟨Z1764,(R Z5390 u90 90),Z1764,Z1764⟩,⟨(R u126 Z2815 126),Z5697,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,Z6320,Z3854,Z3854⟩⟩,⟨⟨Z971,(R (R Z5168 u84 84) u117 117),(R (R (R Z7821 u99 99) u101 101) u116 116),Z971⟩,⟨(R u121 Z2117 121),Z5473,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),(R Z5803 u117 117),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4371 u93 93),Z6520,(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36882 ok36882)
