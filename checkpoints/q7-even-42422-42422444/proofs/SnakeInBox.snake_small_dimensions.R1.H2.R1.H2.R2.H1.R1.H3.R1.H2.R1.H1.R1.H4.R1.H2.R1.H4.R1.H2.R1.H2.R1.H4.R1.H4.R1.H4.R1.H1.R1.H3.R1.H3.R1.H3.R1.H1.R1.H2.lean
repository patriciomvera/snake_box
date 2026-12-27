import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s15456 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103509461182251016) (lf 155653) (lf 155653)) (node (lf 1499191) (lf 6789122479731647971354) (lf 1499191) (lf 1499191)) (lf 1630363545429098570) (lf 112162266251316)) (node (node (lf 3288604689) (lf 1103483074110750746) (lf 3288604689) (lf 3288604689)) (node (lf 97926090784102505085681668) (lf 828759094768107568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1121531563521933528) (lf 15301853284)) (node (node (lf 1279039888305635348) (lf 134701986332720) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1531270608053633044) (lf 3211553) (lf 1035930175722225722)) (node (node (lf 1400875) (lf 6051198665889813790732) (lf 1400875) (lf 1400875)) (lf 69825498701911) (lf 3539303) (lf 1117018059967332424))) (node (node (node (lf 1089541) (lf 137998105133068) (lf 1089541) (lf 1089541)) (node (lf 66524816023607) (lf 8560145022098342395936) (lf 66524816023607) (lf 66524816023607)) (lf 69826572574827) (lf 12482773050)) (node (node (lf 14295408787) (lf 1103489671583268896) (lf 14295408787) (lf 14295408787)) (node (lf 48933166964805) (lf 8560145035292481929272) (lf 48933166964805) (lf 48933166964805)) (lf 8523735135) (lf 1116991671687970868)) (node (node (lf 2080595991) (lf 134703328313412) (lf 2080595991) (lf 2080595991)) (lf 103367511432038939215151174) (lf 3424565) (lf 123151745351744)) (node (node (lf 97318390292621) (lf 6789122472035066576908) (lf 97318390292621) (lf 97318390292621)) (lf 7181492323) (lf 3383707) (lf 1008922873220038740))) (node (node (node (lf 13221666949) (lf 1130507970007253012) (lf 13221666949) (lf 13221666949)) (node (lf 12685107381) (lf 90166262317092) (lf 12685107381) (lf 12685107381)) (lf 2007251) (lf 13690830920)) (node (node (lf 12416458901) (lf 137999715745828) (lf 12416458901) (lf 12416458901)) (node (lf 42336231399437) (lf 8560172060188781084734) (lf 42336231399437) (lf 42336231399437)) (lf 3195139) (lf 7822257256844736544822)) (node (node (lf 2886000675) (lf 134704670687320) (lf 2886000675) (lf 2886000675)) (lf 66526426865737) (lf 3227975) (lf 119855223881792)) (node (node (lf 7449600047) (lf 6789095454835348815892) (lf 7449600047) (lf 7449600047)) (lf 128108474179749) (lf 819740902544556060) (lf 1008923972731666518))) (node (node (node (lf 1155085) (lf 138001460477974) (lf 1155085) (lf 1155085)) (node (lf 35738356228129) (lf 855775193363628070) (lf 35738356228129) (lf 35738356228129)) (lf 2007221) (lf 14228111444)) (node (node (lf 50031738724379) (lf 134701315375142) (lf 50031738724379) (lf 50031738724379)) (node (lf 14430150867) (lf 127550328750150) (lf 14430150867) (lf 14430150867)) (lf 3260687) (lf 8486421108292781178934)) (node (node (lf 125905692565637) (lf 6789194527430081380360) (lf 125905692565637) (lf 125905692565637)) (lf 1558297154224275482) (lf 3277145) (lf 963886874261880904)) (node (node (lf 12148170899) (lf 972868784883023894) (lf 12148170899) (lf 12148170899)) (lf 135255501365414) (lf 1026906485403975708) (lf 1117015861346893920)))) (node (node (node (node (lf 548875) (lf 1130488178260787212) (lf 548875) (lf 548875)) (node (lf 34638307581975) (lf 6789149501329412243482) (lf 34638307581975) (lf 34638307581975)) (lf 1126029664987136170) (lf 125356405981236)) (node (node (lf 1812127763) (lf 137999044624410) (lf 1812127763) (lf 1812127763)) (node (lf 125908377247941) (lf 855780690921766960) (lf 125908377247941) (lf 125908377247941)) (lf 2056427) (lf 16107159664)) (node (node (lf 86322065875085) (lf 1103489673193881656) (lf 86322065875085) (lf 86322065875085)) (lf 9003002018649834406084) (lf 3162407) (lf 963872583295090746)) (node (node (lf 129205167038635) (lf 6789068428839538032652) (lf 129205167038635) (lf 129205167038635)) (lf 12913288357932668993566) (lf 3285391) (lf 963882478899740748))) (node (node (node (lf 4630585349) (lf 1103509461450686476) (lf 4630585349) (lf 4630585349)) (node (lf 136351858475188) (lf 828752496087728164) (lf 136351858475188) (lf 136351858475188)) (lf 13503584177088541573166) (lf 589888)) (node (node (lf 14295474325) (lf 134700912590880) (lf 14295474325) (lf 14295474325)) (node (lf 48933166964745) (lf 8560172056890246201400) (lf 48933166964745) (lf 48933166964745)) (lf 1040505) (lf 8043744285419708792884)) (node (node (lf 6375596055) (lf 134703328641092) (lf 6375596055) (lf 6375596055)) (lf 135254427492562) (lf 3359031) (lf 963882476215304256)) (node (node (lf 130304007577741) (lf 6789149493632830849036) (lf 130304007577741) (lf 130304007577741)) (lf 15369789603) (lf 98966515908636) (lf 1035944470984310868))) (node (node (node (lf 319495) (lf 134700107415572) (lf 319495) (lf 319495)) (node (lf 12685058205) (lf 6789167522324991524902) (lf 12685058205) (lf 12685058205)) (lf 2023635) (lf 15435874376)) (node (node (lf 14564139157) (lf 134701181157412) (lf 14564139157) (lf 14564139157)) (node (lf 13758931085) (lf 1044939574134489150) (lf 13758931085) (lf 13758931085)) (lf 3178761) (lf 8412553067204515938358)) (node (node (lf 11476983971) (lf 16845226078) (lf 11476983971) (lf 11476983971)) (lf 136903762043093) (lf 3408201) (lf 1080987063388209216)) (node (node (lf 11216124826914795126800) (lf 6789122476433113088020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9003074083391570215076) (lf 1008892084880932892) (lf 1008926171754922074))) (node (node (node (lf 94568470126724) (lf 134704670638102) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737953509409) (lf 855775196047982630) (lf 35737953509409) (lf 35737953509409)) (lf 7986798679) (lf 128657222615126)) (node (node (lf 102814874558611) (lf 1130507971483648042) (lf 102814874558611) (lf 102814874558611)) (node (lf 14698602707) (lf 118754638495814) (lf 14698602707) (lf 14698602707)) (lf 3162391) (lf 8265123229802647207990)) (node (node (lf 1026915284114751620) (lf 828737102924939272) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1126020867820241050) (lf 3490139) (lf 1117009263874179144)) (node (node (lf 12550824099) (lf 882806686598234134) (lf 12550824099) (lf 12550824099)) (lf 62129454243913) (lf 98967589650476) (lf 1103458883646619656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130494775330652172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015777091751) (lf 7231871362397781671968) (lf 105015777091751) (lf 105015777091751)) (lf 15906726061) (lf 102266795671606)) (node (node (lf 12013707411) (lf 1103509462390210586) (lf 12013707411) (lf 12013707411)) (node (lf 954875284410613892) (lf 882802288686039088) (lf 954875284410613892) (lf 954875284410613892)) (lf 2056381) (lf 8264961099116549947444)) (node (node (lf 121506840682637) (lf 1103509464403476536) (lf 121506840682637) (lf 121506840682637)) (lf 9003002018649834291348) (lf 3195179) (lf 9150593969139103825978)) (node (node (lf 128655344107691) (lf 7969660049559096819724) (lf 128655344107691) (lf 128655344107691)) (lf 6510338081) (lf 3391859) (lf 1026932873683042380))) (node (node (node (lf 4630683653) (lf 1103466581033435156) (lf 4630683653) (lf 4630683653)) (node (lf 1414164371814629402) (lf 7969849213937586257956) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16175177961) (lf 14630469696)) (node (node (lf 99516339626117) (lf 1130494776941264932) (lf 99516339626117) (lf 99516339626117)) (node (lf 57729259970569) (lf 101162452303928) (lf 57729259970569) (lf 57729259970569)) (lf 991345) (lf 981883683269722164)) (node (node (lf 53330676293661) (lf 16442441798) (lf 53330676293661) (lf 53330676293661)) (lf 53332287348821) (lf 3440955) (lf 112158642372672)) (node (node (lf 3288719399) (lf 828739304632549388) (lf 3288719399) (lf 3288719399)) (lf 57731139018789) (lf 123155772080156) (lf 1117009264277127252))) (node (node (node (lf 9740205138888510980100) (lf 134700912082966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 69823350956091) (lf 7231952430489609371686) (lf 69823350956091) (lf 69823350956091)) (lf 2056371) (lf 125358016593996)) (node (node (lf 14564139145) (lf 1103483074916057126) (lf 14564139145) (lf 14564139145)) (node (lf 1974497) (lf 8560262132181328658494) (lf 1974497) (lf 1974497)) (lf 3293449) (lf 963870381587300406)) (node (node (lf 55528894341157) (lf 828737101985136648) (lf 55528894341157) (lf 55528894341157)) (lf 16711885015) (lf 3375445) (lf 125352782102592)) (node (node (lf 1966257) (lf 6789149498030877360148) (lf 1966257) (lf 1966257)) (lf 61029942616103) (lf 7896161312436369653788) (lf 8855491117547673960538))) (node (node (node (lf 385041) (lf 16845226006) (lf 385041) (lf 385041)) (node (lf 14161584323) (lf 972868784883286054) (lf 14161584323) (lf 14161584323)) (lf 16712130775) (lf 123159932829786)) (node (node (lf 119859250954395) (lf 1103500667370799146) (lf 119859250954395) (lf 119859250954395)) (node (lf 14698569875) (lf 127550731649098) (lf 14698569875) (lf 14698569875)) (lf 3293463) (lf 1026920779055136822)) (node (node (lf 10846928735012479320070) (lf 828737105609293832) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14832853149) (lf 3318163) (lf 1053959967663112264)) (node (node (lf 1387139475112869908) (lf 1044936275599491094) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 132506789404901) (lf 117659287601196) (lf 1103472077786349576)))) (node (node (node (node (lf 1335443) (lf 1130507969470382092) (lf 1335443) (lf 1335443)) (node (lf 1107989974220161190) (lf 828750298675085344) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15906676941) (lf 123157516910646)) (node (node (lf 46732801187861) (lf 1103475377931894816) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027664485213765386246) (lf 7231979461982978293816) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1941725) (lf 954862082686713908)) (node (node (lf 2214846491) (lf 1103500668712976446) (lf 2214846491) (lf 2214846491)) (lf 52232775720983) (lf 3211569) (lf 1035930177333149754)) (node (node (lf 26941055131685) (lf 6789095450437302304780) (lf 26941055131685) (lf 26941055131685)) (lf 123709823844512) (lf 3449251) (lf 8855401042256591503444))) (node (node (node (lf 13221568645) (lf 1103475377126588436) (lf 13221568645) (lf 13221568645)) (node (lf 9224227824150620029082) (lf 972867685371658276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 811059) (lf 15704342592)) (node (node (lf 10256777031044682629126) (lf 1103486373316771876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12175256454401242972170) (lf 1044936275599802424) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 925761) (lf 1026919679543509044)) (node (node (lf 15033704604) (lf 16845226054) (lf 15033704604) (lf 15033704604)) (lf 66526963769431) (lf 3547567) (lf 1008923970718318656)) (node (node (lf 4228243499) (lf 882782497745174540) (lf 4228243499) (lf 4228243499)) (lf 1603336999258325028) (lf 810733699129049116) (lf 981902374967394390))) (node (node (node (lf 106507) (lf 138000118136854) (lf 106507) (lf 106507)) (node (lf 1564858) (lf 828753597209968678) (lf 1564858) (lf 1564858)) (lf 9224480056518695862450) (lf 123159530176596)) (node (node (lf 118759605043336) (lf 137999849930790) (lf 118759605043336) (lf 118759605043336)) (node (lf 5839167571) (lf 972885277557702724) (lf 5839167571) (lf 5839167571)) (lf 3244301) (lf 1080963973643763766)) (node (node (lf 125905692565667) (lf 8560027915313891016712) (lf 125905692565667) (lf 125905692565667)) (lf 16711950553) (lf 3490133) (lf 1117024657037197376)) (node (node (lf 3959857203) (lf 882786895791685652) (lf 3959857203) (lf 3959857203)) (lf 108203214755541699262988326) (lf 9150548916650155622428) (lf 1026943868799320160))) (node (node (node (lf 2214731789) (lf 1130494776270176282) (lf 2214731789) (lf 2214731789)) (node (lf 46734412161093) (lf 1044926379995152422) (lf 46734412161093) (lf 46734412161093)) (lf 2039929) (lf 136354475212896)) (node (node (lf 18143888236565) (lf 1130507971886301232) (lf 18143888236565) (lf 18143888236565)) (lf 46734814781461) (lf 3277083) (lf 954865381221597242)) (node (node (lf 12215181474) (lf 855758702299824136) (lf 12215181474) (lf 12215181474)) (lf 14832803997) (lf 3457381) (lf 119855223881800)) (node (node (lf 9002857885867424759956) (lf 104459913379862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 131957033582820) (lf 11543756844) (lf 1103489669972656136))))) (node (node (node (node (node (lf 286725) (lf 134699302109192) (lf 286725) (lf 286725)) (node (lf 34638441930791) (lf 7231844337501482516506) (lf 34638441930791) (lf 34638441930791)) (lf 1630361895557480490) (lf 116560312827956)) (node (node (lf 1204243) (lf 1103486372645683226) (lf 1204243) (lf 1204243)) (node (lf 117111747289283) (lf 8560118009296671146032) (lf 117111747289283) (lf 117111747289283)) (lf 1121531563521933496) (lf 128658296356966)) (node (node (lf 1279038238836817932) (lf 138000521216048) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1531272257522401300) (lf 3244321) (lf 1116994970222854202)) (node (node (lf 90067113590792198824411146) (lf 6124985642184786214924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 69825364451415) (lf 3228009) (lf 136347898544200))) (node (node (node (lf 872488965) (lf 1103500665357533196) (lf 872488965) (lf 872488965)) (node (lf 66524816023605) (lf 882793492861452320) (lf 66524816023605) (lf 66524816023605)) (lf 69826572574823) (lf 119859250413626)) (node (node (lf 99516339626131) (lf 134700912394272) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729259987013) (lf 882806686732550200) (lf 57729259987013) (lf 57729259987013)) (lf 8523735103) (lf 98964502741044)) (node (node (lf 4228112411) (lf 1103500669115629636) (lf 4228112411) (lf 4228112411)) (lf 135254427492562) (lf 3473717) (lf 125351037042752)) (node (node (lf 95119232770189) (lf 7231844329804901122060) (lf 95119232770189) (lf 95119232770189)) (lf 15504023779) (lf 524299) (lf 9150611997831264501844))) (node (node (node (lf 13221798021) (lf 1103489670777962516) (lf 13221798021) (lf 13221798021)) (node (lf 12685107373) (lf 972867685774458916) (lf 12685107373) (lf 12685107373)) (lf 2007219) (lf 14227767368)) (node (node (lf 14563942549) (lf 1103500666968145956) (lf 14563942549) (lf 14563942549)) (node (lf 182524098199620) (lf 882809987951788094) (lf 182524098199620) (lf 182524098199620)) (lf 3260675) (lf 7896044233139708969014)) (node (node (lf 11208532131) (lf 1103509466550960216) (lf 11208532131) (lf 11208532131)) (lf 66526963769417) (lf 3260743) (lf 1026943867054456896)) (node (node (lf 1450033) (lf 7231817312605183361044) (lf 1450033) (lf 1450033)) (lf 9003074085041039229124) (lf 837755296893321244) (lf 1035945570495938646))) (node (node (node (lf 80999653353768227677749252) (lf 134703328296982) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356162593) (lf 7969849215037097885734) (lf 35738356162593) (lf 35738356162593)) (lf 2023543) (lf 119861129461846)) (node (node (lf 85231410240267290920763402) (lf 137999850258470) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14698586323) (lf 7382581318) (lf 14698586323) (lf 14698586323)) (lf 3293455) (lf 954863185017077814)) (node (node (lf 125906229436549) (lf 8560081958509419560968) (lf 125906229436549) (lf 125906229436549)) (lf 1558295504352788506) (lf 3359067) (lf 1008922871206674504)) (node (node (lf 12550856883) (lf 91265773649942) (lf 12550856883) (lf 12550856883)) (lf 135255434215590) (lf 8634112140179386712092) (lf 1035953267077333092)))) (node (node (node (node (lf 286739) (lf 1103469879031496716) (lf 286739) (lf 286739)) (node (lf 93696104730989123407855654) (lf 7010555466210603302938) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16175177963) (lf 126455917625396)) (node (node (lf 3422740499) (lf 137999044657178) (lf 3422740499) (lf 3422740499)) (node (lf 117111747289221) (lf 855780691190202416) (lf 117111747289221) (lf 117111747289221)) (lf 2056411) (lf 16644030584)) (node (node (lf 103914386186389) (lf 134702523007032) (lf 103914386186389) (lf 103914386186389)) (lf 9003002018649834406036) (lf 3227943) (lf 8486484160886587736122)) (node (node (lf 129205167022243) (lf 7231790286609372577804) (lf 129205167022243) (lf 129205167022243)) (lf 12913288357382577635358) (lf 3309935) (lf 1008918475173527628))) (node (node (node (lf 1409392645) (lf 134699570544652) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 8560118002699601379364) (lf 1531963) (lf 1531963)) (lf 13503584177088541540398) (lf 13690830912)) (node (node (lf 12147925125) (lf 1103509462792863776) (lf 12147925125) (lf 12147925125)) (node (lf 57729259986953) (lf 972878680487936056) (lf 57729259986953) (lf 57729259986953)) (lf 1040497) (lf 8265105214304626065460)) (node (node (lf 6375858207) (lf 138001863524420) (lf 6375858207) (lf 6375858207)) (lf 16510550231) (lf 3408183) (lf 1008918473160097856)) (node (node (lf 8707709974640019669132) (lf 747674508923813900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15772475619) (lf 10469572636) (lf 8855491114249139077204))) (node (node (node (lf 581639) (lf 137998642298900) (lf 581639) (lf 581639)) (node (lf 12684992669) (lf 6789194543922755797030) (lf 12684992669) (lf 12684992669)) (lf 2023603) (lf 16643981384)) (node (node (lf 12416458889) (lf 137999716040740) (lf 12416458889) (lf 12416458889)) (node (lf 15906480269) (lf 104460987187262) (lf 15906480269) (lf 15906480269)) (lf 3211529) (lf 8486340043499488362550)) (node (node (lf 15235113123) (lf 5460866824533992112136) (lf 15235113123) (lf 15235113123)) (lf 14564384981) (lf 3162443) (lf 1117015860944044096)) (node (node (lf 11216124835161333678096) (lf 7231844334202947633172) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 9003074085041038983332) (lf 1116978477548437532) (lf 8634112174264247173210))) (node (node (node (lf 112160656171140) (lf 16442441750) (lf 112160656171140) (lf 112160656171140)) (node (lf 4765294659) (lf 882796791127900198) (lf 4765294659) (lf 4765294659)) (lf 7986798647) (lf 131955757547606)) (node (node (lf 120409073885339) (lf 1103489672254357546) (lf 120409073885339) (lf 120409073885339)) (node (lf 14430134467) (lf 127550328913990) (lf 14430134467) (lf 14430134467)) (lf 3211543) (lf 981884782781349942)) (node (node (lf 1026919682161262724) (lf 7969822176946659196936) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15101305051) (lf 3539291) (lf 116556688949320)) (node (node (lf 12550824083) (lf 101159767834646) (lf 12550824083) (lf 12550824083)) (lf 62129454227529) (lf 100067101294636) (lf 1103463281693196296)))) (node (node (node (node (lf 1204357) (lf 1130500272888872972) (lf 1204357) (lf 1204357)) (node (lf 135802505339063) (lf 792721500045443104) (lf 135802505339063) (lf 135802505339063)) (lf 16175177957) (lf 12214337590)) (node (node (lf 14161191059) (lf 137999044952090) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276495052932) (lf 7969876242132420296752) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007277) (lf 837768491032854580)) (node (node (lf 103914386137229) (lf 1103489673596534846) (lf 103914386137229) (lf 103914386137229)) (lf 1761367) (lf 3244331) (lf 1008908579568877626)) (node (node (lf 1053944578930204834) (lf 666609716973174796) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15101305049) (lf 3424627) (lf 1117004866230616140))) (node (node (node (lf 9463472261) (lf 1103469879568367636) (lf 9463472261) (lf 9463472261)) (node (lf 103916399583387) (lf 882795691616272420) (lf 103916399583387) (lf 103916399583387)) (lf 16175145137) (lf 15033172032)) (node (node (lf 117108525670533) (lf 1103475378200330276) (lf 117108525670533) (lf 117108525670533)) (node (lf 99135754527523827993837576) (lf 1044936275599638584) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 991329) (lf 8412724202890844700724)) (node (node (lf 10625612834976808796176) (lf 16845094982) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 48934106603593) (lf 3506491) (lf 1008922871206674496)) (node (node (lf 4228259887) (lf 7231979437793722482700) (lf 4228259887) (lf 4228259887)) (lf 1603338648727339076) (lf 125354795368476) (lf 8265123247394833252438))) (node (node (node (lf 9740205138888510980100) (lf 134701180551190) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 69823350956087) (lf 828753595599355942) (lf 69823350956087) (lf 69823350956087)) (lf 1859795) (lf 136353133035596)) (node (node (lf 101165808386184) (lf 1130504672680280102) (lf 101165808386184) (lf 101165808386184)) (node (lf 16175079629) (lf 972881980499361854) (lf 16175079629) (lf 16175079629)) (lf 3326217) (lf 1008906378532094006)) (node (node (lf 55528894275589) (lf 855758700152012808) (lf 55528894275589) (lf 55528894275589)) (lf 136904298930389) (lf 3391829) (lf 1117019159478976576)) (node (node (lf 16107577516) (lf 828743699994705940) (lf 16107577516) (lf 16107577516)) (lf 57731273252903) (lf 8486457122796149047324) (lf 1080983765792981082))) (node (node (node (lf 385055) (lf 1103469879971020826) (lf 385055) (lf 385055)) (node (lf 15235326147) (lf 91265773912102) (lf 15235326147) (lf 15235326147)) (lf 16712130743) (lf 14630764634)) (node (node (lf 981886983818403986) (lf 138000118562858) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8043744303020015894674) (lf 127550731649118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326231) (lf 1035927978309894198)) (node (node (lf 10847144907794593103878) (lf 7231979435594699227144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15101305045) (lf 3514795) (lf 1117010363385823304)) (node (node (lf 1387139475112755220) (lf 882809985133166614) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 136904835916005) (lf 123156845821996) (lf 1103473177297993736)))) (node (node (node (node (lf 1597587) (lf 1103489670241091596) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 8560118000500578123808) (lf 1515577) (lf 1515577)) (lf 15906676909) (lf 126456051843126)) (node (node (lf 10182981046450943836164) (lf 1130500274231050272) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12027736542807803314182) (lf 855785088968278072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1941693) (lf 981883680853590068)) (node (node (lf 2214846487) (lf 138001460740158) (lf 2214846487) (lf 2214846487)) (lf 48934106488855) (lf 3244337) (lf 1053944575842664506)) (node (node (lf 26941055131661) (lf 7231817308207136849932) (lf 26941055131661) (lf 26941055131661)) (lf 1859683) (lf 3187075) (lf 9150548947436481200212))) (node (node (node (lf 10000375941) (lf 1103483073708097556) (lf 10000375941) (lf 10000375941)) (node (lf 9224227824150619963546) (lf 90166262284324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1666396739890462770) (lf 16107044928)) (node (node (lf 10256777044238822162438) (lf 1103489671851704356) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12175328511995280900106) (lf 1044936276002537528) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 794689) (lf 1116991672091082804)) (node (node (lf 1335331) (lf 16845094986) (lf 1335331) (lf 1335331)) (lf 66526426882121) (lf 3195205) (lf 1035945568885194816)) (node (node (lf 7449468971) (lf 7969876222341210996748) (lf 7449468971) (lf 7449468971)) (lf 128108474425541) (lf 8264952078723155656732) (lf 8634085150467459645526))) (node (node (node (lf 221195) (lf 134701985955862) (lf 221195) (lf 221195)) (node (lf 1564854) (lf 8560118003799113007142) (lf 1564854) (lf 1564854)) (lf 2040053) (lf 125358553464916)) (node (node (lf 118759605141640) (lf 137999849963558) (lf 118759605141640) (lf 118759605141640)) (node (lf 6107603027) (lf 107759522070596) (lf 6107603027) (lf 6107603027)) (lf 3162383) (lf 100064014434358)) (node (node (lf 125906229436579) (lf 738665113061720072) (lf 125906229436579) (lf 125906229436579)) (lf 1117015867454570708) (lf 3539285) (lf 131949851967552)) (node (node (lf 3959873587) (lf 828753594659684374) (lf 3959873587) (lf 3959873587)) (lf 135255501365474) (lf 9150593952646429409308) (lf 1035951068054077536))) (node (node (node (lf 3288473613) (lf 1103475377529241626) (lf 3288473613) (lf 3288473613)) (node (lf 55530505183301) (lf 91266847850534) (lf 55530505183301) (lf 55530505183301)) (lf 136905775456473) (lf 15033417824)) (node (node (lf 18143888236557) (lf 1103489672657010736) (lf 18143888236557) (lf 18143888236557)) (lf 48933972254741) (lf 3440925) (lf 963872580610555962)) (node (node (lf 15436406946) (lf 855758703373565960) (lf 15436406946) (lf 15436406946)) (lf 14832738461) (lf 3506533) (lf 1053965465221333064)) (node (node (lf 9002839869819446395028) (lf 1044939574134423574) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136355549880548) (lf 100067638165556) (lf 134699301781512))))) (node (node (node (node (node (lf 155659) (lf 1103463281961631756) (lf 155659) (lf 155659)) (node (lf 34638441930775) (lf 720660607472500762) (lf 34638441930775) (lf 34638441930775)) (lf 137454793089250) (lf 117659824472116)) (node (node (lf 1543675923) (lf 1130507970409906202) (lf 1543675923) (lf 1543675923)) (node (lf 125907840311491) (lf 828759095841849392) (lf 125907840311491) (lf 125907840311491)) (lf 1121531563521802424) (lf 15436071014)) (node (node (lf 88521223397525) (lf 138000521347120) (lf 88521223397525) (lf 88521223397525)) (lf 119311307415701) (lf 3277089) (lf 102263037689914)) (node (node (lf 90068884478223274941366282) (lf 6272559594774731063308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 69825364451359) (lf 3457387) (lf 8486457149184428113996))) (node (node (node (lf 1409359877) (lf 134699570413580) (lf 1409359877) (lf 1409359877)) (node (lf 16711622839) (lf 972865486348402720) (lf 16711622839) (lf 16711622839)) (lf 69826438324327) (lf 123157785346106)) (node (node (lf 117108525670547) (lf 137999447310368) (lf 117108525670547) (lf 117108525670547)) (node (lf 40136939708425) (lf 7969876246530466807864) (lf 40136939708425) (lf 40136939708425)) (lf 8523604031) (lf 8486421107193269551156)) (node (node (lf 6375596059) (lf 134703328510020) (lf 6375596059) (lf 6375596059)) (lf 14497276114) (lf 3506485) (lf 136347495497792)) (node (node (lf 130303739125925) (lf 720652910891106316) (lf 130303739125925) (lf 130303739125925)) (lf 15772459235) (lf 1032203) (lf 8634112170965712289876))) (node (node (node (lf 73735) (lf 134700107120660) (lf 73735) (lf 73735)) (node (lf 12685107357) (lf 8560262117887677497380) (lf 12685107357) (lf 12685107357)) (lf 2056439) (lf 15033172040)) (node (node (lf 12416360585) (lf 134701181026340) (lf 12416360585) (lf 12416360585)) (node (lf 14832738501) (lf 972881979022819390) (lf 14832738501) (lf 14832738501)) (lf 3318163) (lf 8043618185729653817398)) (node (node (lf 11476967587) (lf 138004279394398) (lf 11476967587) (lf 11476967587)) (lf 12691900407449987498068) (lf 3293511) (lf 1035951066443415616)) (node (node (lf 62126769446957) (lf 693635711173345300) (lf 62126769446957) (lf 62126769446957)) (lf 9003074085041039229092) (lf 837755301054070812) (lf 1117010363788755030))) (node (node (node (lf 81000833945388945089052676) (lf 16442245142) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362592305) (lf 855775194974240806) (lf 4362592305) (lf 4362592305)) (lf 8523800679) (lf 123159664394326)) (node (node (lf 85232590957989897477251082) (lf 1130500274902138922) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295916739) (lf 118753564753990) (lf 14295916739) (lf 14295916739)) (lf 3178773) (lf 8265105215404137693238)) (node (node (lf 810742502000967812) (lf 7010591485112017682440) (lf 810742502000967812) (lf 810742502000967812)) (lf 137453719216338) (lf 3440987) (lf 1035944469373550664)) (node (node (lf 12282388643) (lf 96761721258006) (lf 12282388643) (lf 12282388643)) (lf 1908841) (lf 1035913684658733084) (lf 1117019159881777254)))) (node (node (node (node (lf 548883) (lf 1103472078054785036) (lf 548883) (lf 548883)) (node (lf 93696104730989123407855638) (lf 7969849208440028119066) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906726117) (lf 136351522422836)) (node (node (lf 5570224147) (lf 1103500666297057306) (lf 5570224147) (lf 5570224147)) (node (lf 125908377182341) (lf 7969849220534656024624) (lf 125908377182341) (lf 125908377182341)) (lf 2056379) (lf 1116987273641459756)) (node (node (lf 88521223348365) (lf 1103500668310323256) (lf 88521223348365) (lf 88521223348365)) (lf 9002984002601856041108) (lf 3309863) (lf 8634058113476532584506)) (node (node (lf 102266125508770) (lf 666609715362562060) (lf 102266125508770) (lf 102266125508770)) (lf 1843297) (lf 3482023) (lf 8486529206778466173004))) (node (node (node (lf 2483134469) (lf 137998105427980) (lf 2483134469) (lf 2483134469)) (node (lf 34638576050203) (lf 828752498772082724) (lf 34638576050203) (lf 34638576050203)) (lf 1974385) (lf 14227767360)) (node (node (lf 14295408773) (lf 137999447605280) (lf 14295408773) (lf 14295408773)) (node (lf 57730333745221) (lf 101161378562104) (lf 57730333745221) (lf 57730333745221)) (lf 1040481) (lf 963869284760207412)) (node (node (lf 1318945) (lf 16844931142) (lf 1318945) (lf 1318945)) (lf 16510542034) (lf 3522871) (lf 1026932871938015296)) (node (node (lf 8707709976289488437388) (lf 828739301948194828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15772442787) (lf 112160655638556) (lf 1053958869493825620))) (node (node (node (lf 1122313) (lf 134700509380630) (lf 1122313) (lf 1122313)) (node (lf 1564735) (lf 7231916401692590342182) (lf 1564735) (lf 1564735)) (lf 2056419) (lf 1032264)) (node (node (lf 14563942537) (lf 1130496976098770982) (lf 14563942537) (lf 14563942537)) (node (lf 1062970472097415308) (lf 972881979022852158) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3227913) (lf 100060390490166)) (node (node (lf 8338730055520019054755) (lf 7010429355525432049672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136904298930391) (lf 3195211) (lf 123153758814272)) (node (node (lf 1450156) (lf 720657308937617428) (lf 1450156) (lf 1450156)) (lf 1892455) (lf 85770363207708) (lf 8855473103149164445786))) (node (node (node (lf 112161729912964) (lf 16845094934) (lf 112161729912964) (lf 112161729912964)) (node (lf 5033730115) (lf 882796792738512934) (lf 5033730115) (lf 5033730115)) (lf 7986667575) (lf 136353804124246)) (node (node (lf 102265051635858) (lf 138000118366250) (lf 102265051635858) (lf 102265051635858)) (node (lf 14430134419) (lf 7382745158) (lf 14430134419) (lf 14430134419)) (lf 3227927) (lf 8486511180285328752694)) (node (node (lf 1026919682631049348) (lf 828737104535552008) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14832853205) (lf 3162463) (lf 981902372551442504)) (node (node (lf 1482805) (lf 972878680487821334) (lf 1482805) (lf 1482805)) (lf 66527500738633) (lf 11543248940) (lf 134699301388296)))) (node (node (node (node (lf 1335429) (lf 1103483073171226636) (lf 1335429) (lf 1335429)) (node (lf 1107989974287311026) (lf 7231952427191074488352) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 16175177933) (lf 116560447045686)) (node (node (lf 14161240211) (lf 1103472079396962336) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276964839556) (lf 972874282441424944) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2007261) (lf 8264979113515059462196)) (node (node (lf 8117414157133615939724) (lf 138001460543550) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 48934106587159) (lf 3260715) (lf 1026922978078392378)) (node (node (lf 128655344099490) (lf 8559955859918876213260) (lf 128655344099490) (lf 128655344099490)) (lf 15101304993) (lf 3506547) (lf 8265105231896812109908))) (node (node (node (lf 10000343173) (lf 1103472078591655956) (lf 10000343173) (lf 10000343173)) (node (lf 105015911211163) (lf 882795691884707876) (lf 105015911211163) (lf 105015911211163)) (lf 132506990739632) (lf 15301640256)) (node (node (lf 7822230220957683957892) (lf 1103478676735262756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 50032947060803) (lf 8560262128882793775160) (lf 50032947060803) (lf 50032947060803)) (lf 991297) (lf 8855446060660679245876)) (node (node (lf 10625756950164884652048) (lf 134705744511046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 66526426882133) (lf 3522875) (lf 1117009263874179136)) (node (node (lf 7449485359) (lf 7969849200743446724620) (lf 7449485359) (lf 7449485359)) (lf 1603338648727339044) (lf 136349911810076) (lf 8634058128869695373398))) (node (node (node (lf 1188989884648439812) (lf 134701314785302) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 69823216705591) (lf 828753595867791398) (lf 69823216705591) (lf 69823216705591)) (lf 1859763) (lf 13691240524)) (node (node (lf 118757994430600) (lf 1130507971215212582) (lf 118757994430600) (lf 118757994430600)) (node (lf 16107962572) (lf 1044939574134685758) (lf 16107962572) (lf 16107962572)) (lf 3178765) (lf 1026920777310011446)) (node (node (lf 10773348923200854310916) (lf 6789122469836043321352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15101272277) (lf 3424597) (lf 126452293746752)) (node (node (lf 1466419) (lf 8560117993903508357140) (lf 1466419) (lf 1466419)) (lf 61029808136231) (lf 954848891365916700) (lf 1117012562812010586))) (node (node (node (lf 9961448981879765155846) (lf 1103472078994309146) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 124258908405955) (lf 1044926379994988582) (lf 124258908405955) (lf 124258908405955)) (lf 16577781943) (lf 125359358771296)) (node (node (lf 119859250946194) (lf 134701583810602) (lf 119859250946194) (lf 119859250946194)) (lf 1744981) (lf 3195163) (lf 1053942376819408950)) (node (node (lf 10847144912193109417990) (lf 855758700689211400) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15101304989) (lf 3375461) (lf 117656200593480)) (node (node (lf 103915996995733) (lf 104458302767126) (lf 103915996995733) (lf 103915996995733)) (lf 136905372803303) (lf 126455380754476) (lf 1103483072902791176)))) (node (node (node (node (lf 1597603) (lf 134699570216972) (lf 1597603) (lf 1597603)) (node (lf 35737953558581) (lf 7231979448788838760480) (lf 35737953558581) (lf 35737953558581)) (lf 15906480301) (lf 136351656640566)) (node (node (lf 10537312403) (lf 1103483074513403936) (lf 10537312403) (lf 10537312403)) (node (lf 12027736550504451858438) (lf 7969849224932702535736) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1810621) (lf 1008905279020466228)) (node (node (lf 4228128799) (lf 1130531062570352702) (lf 4228128799) (lf 4228128799)) (lf 52232641470487) (lf 3375413) (lf 116553870278720)) (node (node (lf 26941055082509) (lf 693631313126834188) (lf 26941055082509) (lf 26941055082509)) (lf 6913040483) (lf 3219847) (lf 8634085149367948017748))) (node (node (node (lf 13221601413) (lf 1130504671472320532) (lf 13221601413) (lf 13221601413)) (node (lf 9224218816401005428890) (lf 1044925280483328036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2023669) (lf 16643981376)) (node (node (lf 10256777044239291965446) (lf 134701180829732) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12175328519691862294538) (lf 882809985267433534) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3162371) (lf 837769590544482358)) (node (node (lf 2617548835) (lf 134705744511050) (lf 2617548835) (lf 2617548835)) (lf 53332287332425) (lf 3162439) (lf 117656200593472)) (node (node (lf 4228243495) (lf 972854491232124940) (lf 4228243495) (lf 4228243495)) (lf 130307766132933) (lf 6863008536317934354460) (lf 8855446079352376918102))) (node (node (node (lf 352267) (lf 134702522892310) (lf 352267) (lf 352267)) (node (lf 12819316918) (lf 828753598283710502) (lf 12819316918) (lf 12819316918)) (lf 2007269) (lf 126458065109076)) (node (node (lf 1269787) (lf 1103500667102363686) (lf 1269787) (lf 1269787)) (node (lf 5704933443) (lf 1044942872669569092) (lf 5704933443) (lf 5704933443)) (lf 3211535) (lf 7896125297933001785398)) (node (node (lf 99517413499013) (lf 6789149491433807593480) (lf 99517413499013) (lf 99517413499013)) (lf 52232909840411) (lf 3408215) (lf 136347898544192)) (node (node (lf 12550840499) (lf 882796790993436694) (lf 12550840499) (lf 12550840499)) (lf 127558852821158) (lf 1008892086894460956) (lf 1053965466563592288))) (node (node (node (lf 2214731785) (lf 1130496975293464602) (lf 2214731785) (lf 2214731785)) (node (lf 55531042054213) (lf 7231952435987167510576) (lf 55531042054213) (lf 55531042054213)) (lf 136905775456441) (lf 126459138850916)) (node (node (lf 15944730714125) (lf 138000521019440) (lf 15944730714125) (lf 15944730714125)) (lf 1531272257522516036) (lf 3490077) (lf 1008908577555349562)) (node (node (lf 126456052375714) (lf 666609712141336588) (lf 126456052375714) (lf 126456052375714)) (lf 53332690034775) (lf 3539301) (lf 1117015860944044104)) (node (node (lf 9002857884217955877012) (lf 127550328717334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925227) (lf 12080119860) (lf 1103500665089097736))))) (node (node (node (node (node (lf 286731) (lf 134699569823756) (lf 286731) (lf 286731)) (node (lf 31339772698647) (lf 7969714100451206758426) (lf 31339772698647) (lf 31339772698647)) (lf 137454793089194) (lf 123157382692916)) (node (node (lf 1812111379) (lf 1103489671180615706) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182403) (lf 7231979457584931782704) (lf 125908377182403) (lf 125908377182403)) (lf 1121530463204868280) (lf 15704506474)) (node (node (lf 88521223397517) (lf 1103486374658949176) (lf 88521223397517) (lf 88521223397517)) (lf 121510330671253) (lf 3195173) (lf 954865384040333370)) (node (node (lf 90068884532267569981440010) (lf 6493920523659648335884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12913288357932669026334) (lf 3162479) (lf 9150539935839179931724))) (node (node (node (lf 2483101701) (lf 137998105296908) (lf 2483101701) (lf 2483101701)) (node (lf 16711622837) (lf 6789149506826970382372) (lf 16711622837) (lf 16711622837)) (lf 61030076833839) (lf 12483280954)) (node (node (lf 12147990677) (lf 1103500666699710496) (lf 12147990677) (lf 12147990677)) (node (lf 57730333745223) (lf 882806688343162936) (lf 57730333745223) (lf 57730333745223)) (lf 69826438225983) (lf 8265096207105371308084)) (node (node (lf 4228112407) (lf 1103509465208782916) (lf 4228112407) (lf 4228112407)) (lf 135254427492562) (lf 3522869) (lf 8456306752)) (node (node (lf 97318390243469) (lf 7969714092754625363980) (lf 97318390243469) (lf 97318390243469)) (lf 15369789635) (lf 94568469331996) (lf 8855473099850629562452))) (node (node (node (lf 188423) (lf 1103500665894404116) (lf 188423) (lf 188423)) (node (lf 12685058221) (lf 972867686848200740) (lf 12685058221) (lf 12685058221)) (lf 2023651) (lf 15301640264)) (node (node (lf 14563844233) (lf 1103509463061299236) (lf 14563844233) (lf 14563844233)) (node (lf 15906480325) (lf 104459913445438) (lf 15906480325) (lf 15906480325)) (lf 3547567) (lf 8264979114614571089974)) (node (node (lf 12013838499) (lf 16442572894) (lf 12013838499) (lf 12013838499)) (lf 12691900407449987498056) (lf 3342663) (lf 1053965465221333056)) (node (node (lf 11215908654132681342992) (lf 7969687075554907602964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9003056068993060733092) (lf 85766739329052) (lf 9150593986731289870426))) (node (node (node (lf 81000834017446539126980612) (lf 16844931094) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362592289) (lf 8560145025396877279270) (lf 4362592289) (lf 4362592289)) (lf 8523800631) (lf 125358687682646)) (node (node (lf 85232590957989897410068490) (lf 1103483075184492586) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295916691) (lf 1044953867785797702) (lf 14295916691) (lf 14295916691)) (lf 3195157) (lf 963870384271835190)) (node (node (lf 1026919682631049378) (lf 7231952413996934955016) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 137453719216282) (lf 3473755) (lf 1053958868151468104)) (node (node (lf 12282388627) (lf 96763331870742) (lf 12282388627) (lf 12282388627)) (lf 57731273498697) (lf 1116978477951549468) (lf 1117024657439916144)))) (node (node (node (node (lf 548899) (lf 1103473177566429196) (lf 548899) (lf 548899)) (node (lf 93696104703966975552176150) (lf 6789149504627947126816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15906726093) (lf 12080627764)) (node (node (lf 10403094675) (lf 137999044821018) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276964839618) (lf 855780692532379696) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2056429) (lf 94566456229932)) (node (node (lf 103914654638221) (lf 134702523203640) (lf 103914654638221) (lf 103914654638221)) (lf 9003002017000365523092) (lf 3162411) (lf 981886981804605498)) (node (node (lf 128654404575394) (lf 666609715630997516) (lf 128654404575394) (lf 128654404575394)) (lf 53332690018337) (lf 3359091) (lf 9150611993433217990732))) (node (node (node (lf 4630618117) (lf 134700106694676) (lf 4630618117) (lf 4630618117)) (node (lf 1414164371814629418) (lf 7231979450987862016036) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7584210993) (lf 14362001472)) (node (node (lf 14295670933) (lf 1103473179177041956) (lf 14295670933) (lf 14295670933)) (node (lf 48933166948361) (lf 1044936275599605816) (lf 48933166948361) (lf 48933166948361)) (lf 1040449) (lf 8265123228703135580212)) (node (node (lf 35736342749213) (lf 134704670638150) (lf 35736342749213) (lf 35736342749213)) (lf 1777753) (lf 3359035) (lf 1117004865827602496)) (node (node (lf 3288719403) (lf 8560117989505461846028) (lf 3288719403) (lf 3288719403)) (lf 1876069) (lf 117658213859356) (lf 1080980467258097748))) (node (node (node (lf 1188959098322862084) (lf 137999044263958) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35738356244535) (lf 7010591501604692099110) (lf 35738356244535) (lf 35738356244535)) (lf 2056403) (lf 116561923440716)) (node (node (lf 14564139169) (lf 1130500274633703462) (lf 14564139169) (lf 14564139169)) (node (lf 1974477) (lf 972881979425620030) (lf 1974477) (lf 1974477)) (lf 3260681) (lf 954863182198341686)) (node (node (lf 1351717) (lf 747672307484508168) (lf 1351717) (lf 1351717)) (lf 15101272279) (lf 3457357) (lf 1035953265466703936)) (node (node (lf 16107577516) (lf 7969714097152671875092) (lf 16107577516) (lf 16107577516)) (lf 61029942616135) (lf 954848888547246108) (lf 1035947769519194202))) (node (node (node (lf 253969) (lf 134705744510998) (lf 253969) (lf 253969)) (node (lf 5033746499) (lf 91264431734822) (lf 5033746499) (lf 5033746499)) (lf 16712130791) (lf 14362329174)) (node (node (lf 119857237680274) (lf 138000118399018) (lf 119857237680274) (lf 119857237680274)) (node (lf 14698569923) (lf 127550731649094) (lf 14698569923) (lf 14698569923)) (lf 3277079) (lf 1008906380545622070)) (node (node (lf 56628540137507) (lf 8560117987306438590472) (lf 56628540137507) (lf 56628540137507)) (lf 14832853197) (lf 3277151) (lf 1035945568885194824)) (node (node (lf 1387139475112869924) (lf 101161378447382) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 13282196222757368004680) (lf 116559775957036) (lf 1103469878763061256)))) (node (node (node (node (lf 1597573) (lf 1103486371706159116) (lf 1597573) (lf 1597573)) (node (lf 1107986675685277862) (lf 828750297064472608) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16175177901) (lf 117659958689846)) (node (node (lf 1220629) (lf 1103473178908606496) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 96763332050992) (lf 56630687899719) (lf 56630687899719)) (lf 2007229) (lf 98960878862388)) (node (node (lf 8117414157133615890572) (lf 138001460576318) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 52232775721031) (lf 3178801) (lf 8634112156672061128762)) (node (node (lf 1417261) (lf 666609718046916620) (lf 1417261) (lf 1417261)) (lf 15101272225) (lf 3252619) (lf 8634040113371674230868))) (node (node (node (lf 11074084997) (lf 1103473178103300116) (lf 11074084997) (lf 11074084997)) (node (lf 9224227824150620029098) (lf 7969876235535350530084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811091) (lf 15435874368)) (node (node (lf 10256632915856606773254) (lf 1103483074781839396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 58829979623499) (lf 972878681964478520) (lf 58829979623499) (lf 58829979623499)) (lf 925793) (lf 1008905281033994292)) (node (node (lf 15100813469) (lf 16442572870) (lf 15100813469) (lf 15100813469)) (lf 53332287348809) (lf 3350935) (lf 116556688949312)) (node (node (lf 3154468903) (lf 882782497476739084) (lf 3154468903) (lf 3154468903)) (lf 13134550210374361710628) (lf 10470015004) (lf 9150566962934502342742))) (node (node (node (lf 1122436) (lf 134701583253526) (lf 1122436) (lf 1122436)) (node (lf 12819316918) (lf 7969822193439333613606) (lf 12819316918) (lf 12819316918)) (lf 1728691) (lf 117661971955796)) (node (node (lf 118759605141652) (lf 134701315047462) (lf 118759605141652) (lf 118759605141652)) (node (lf 1728595) (lf 1044939574537420862) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 1035927976698970166)) (node (node (lf 99517413499043) (lf 738665111987978248) (lf 99517413499043) (lf 99517413499043)) (lf 16711885013) (lf 3473749) (lf 128651317035072)) (node (node (lf 3691421747) (lf 855765297758978068) (lf 3691421747) (lf 3691421747)) (lf 108203214782563847118798886) (lf 8265105201110486532124) (lf 8486529217773582450784))) (node (node (node (lf 1140957193) (lf 1103473178505953306) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 91266847686694) (lf 1613893) (lf 1613893)) (lf 16577650871) (lf 126458870415456)) (node (node (lf 1286173) (lf 138000118693930) (lf 1286173) (lf 1286173)) (lf 48933972369429) (lf 3244315) (lf 102259413745722)) (node (node (lf 88859811120685952352403462) (lf 7969849198544423469064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14832804045) (lf 3391845) (lf 1035947767908483144)) (node (node (lf 9002857885867424759972) (lf 972881979022753814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 136905372803301) (lf 136350985551916) (lf 1130504670667014152)))) (node (node (node (node (lf 106663500726404) (lf 134699570249740) (lf 106663500726404) (lf 106663500726404)) (node (lf 66524279136309) (lf 855771894828744736) (lf 66524279136309) (lf 66524279136309)) (lf 62129856929895) (lf 12214845494)) (node (node (lf 12147925139) (lf 1103486373048336416) (lf 12147925139) (lf 12147925139)) (node (lf 12027736550504384708614) (lf 855785090578890808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1126034063100707004) (lf 1080962874132135988)) (node (node (lf 6375612447) (lf 138001460871230) (lf 6375612447) (lf 6375612447)) (lf 52232641372183) (lf 3391797) (lf 117653516124224)) (node (node (lf 97318390292645) (lf 7969687071156861091852) (lf 97318390292645) (lf 97318390292645)) (lf 7181475939) (lf 3416479) (lf 9150593983432754987092))) (node (node (node (lf 11074183301) (lf 1103486372243030036) (lf 11074183301) (lf 11074183301)) (node (lf 9224227823600260169882) (lf 90167336026148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2007267) (lf 1032256)) (node (node (lf 10805747849) (lf 134701180862500) (lf 10805747849) (lf 10805747849)) (node (lf 1679437) (lf 7969876249829001691198) (lf 1679437) (lf 1679437)) (lf 3187075) (lf 837769591081353270)) (node (node (lf 2885984291) (lf 16845226058) (lf 2885984291) (lf 2885984291)) (lf 66526963769429) (lf 3211591) (lf 1008926169741606976)) (node (node (lf 7449468967) (lf 76972122750988) (lf 7449468967) (lf 7449468967)) (lf 130307766132901) (lf 819740898383806492) (lf 9150593984532266614870))) (node (node (node (lf 614411) (lf 134702925594646) (lf 614411) (lf 614411)) (node (lf 35738356228145) (lf 7231979452087373643814) (lf 35738356228145) (lf 35738356228145)) (lf 2007253) (lf 136353669906516)) (node (node (lf 50029725442067) (lf 137999850127398) (lf 50029725442067) (lf 50029725442067)) (node (lf 6107619411) (lf 1044942873072304196) (lf 6107619411) (lf 6107619411)) (lf 3244303) (lf 8412634131997808754742)) (node (node (lf 125906229502117) (lf 7010510420318724866056) (lf 125906229502117) (lf 125906229502117)) (lf 1558297154224275530) (lf 3178841) (lf 1035940071326974024)) (node (node (lf 12148170915) (lf 91264163037206) (lf 12148170915) (lf 12148170915)) (lf 1108013067185963174) (lf 8486529180390187106332) (lf 1080987064327864416))) (node (node (node (lf 3288473609) (lf 1130500273828397082) (lf 3288473609) (lf 3288473609)) (node (lf 55531042086981) (lf 828759093157494832) (lf 55531042086981) (lf 55531042086981)) (lf 136904835801273) (lf 136354743648356)) (node (node (lf 18143888187405) (lf 138000521052208) (lf 18143888187405) (lf 18143888187405)) (lf 1531272257522515988) (lf 3522845) (lf 1026922976333267002)) (node (node (lf 15436529831) (lf 5903624713299868942348) (lf 15436529831) (lf 15436529831)) (lf 69825498701915) (lf 3408231) (lf 123153758814280)) (node (node (lf 9002857885867424645268) (lf 7382548502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 61030076604459) (lf 12080185396) (lf 134699301978120))))))
set_option maxRecDepth 524288 in
private def p15456 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f3a252c48b09121f4c3e884250f990e2e47c84a51209061e595848d04b2061c1c58b2301be15064768939122a24cc252c48b091a08b4253870e830f2c6c1c58b2300b601140c38b5900ea13742ce854d07162c8c3bc418787162c8c06f805b008a2d6403a84dd0b3a15340c388e9070f23042a08916830f016c022807501be122c24684a509c216242b780df09160e1c0c3477981be016c4a488f31276150613782bc824b048c092891a8717123412c838a82eb05d403a41b7836e2c521c5c38b123604941c588d501be016c022848b089a11142448917122a0f8c59b88c104de0f5403a87cb0f9e137c21085970f9a1504219829b055624721c5cb370e36048c02d804500ea13842c4856f01be122c226844507c6206446f88e3094e0e2c3e782970ef12066091805b008a01d426f85970a16037c2458489091a20641ea870b0f9e08b412a84a711e62cfc0bb48198246016c022807501be122c2468949030e129611684a50e1d20462ce854c8717129c1c5471b81be122c49989390e2f129c33944c1919a2da440844bf90322da4474442f80ea2cbc05c42b591ee2da441641cb89b6166c2648045091212340ca8145116105060228140830f136c2cd84c9165a2c620a0c3d502d9037e25f8949089a1114244848d1276037c03f80771206209c58d891b16d223cc1ff822d12662d6c1ed8945079e1c5a06fc4bf1276037c58d891a81bf12fc4a480df16461c6c47940df897e252402d8123008a070403a84dd0b3a144446f80df11e60ffc1168141030d037e25f894900b6048c02281c100ea037c481842f038201d426d859b0395037e26e859d0982136c2cd84d5097e016c0228489091a2da40c88195104e065c09d80230a2e018c15a80df0021230658d891e9027011449c8b671255145e0118066897f0d7425f88ef091a2dec496822d16e112fe1ae84bf00fe01dc47f8b69104112fe1ae893f024a016c0228489091a2c8c0ca88db028a06fc4608075004e12fa0e5c5170395099603f80771025014e0298074839709940e54b7b84b2245a029c4df099a014a3dac949063e21c2227c44f088a0cb424584891236218448f831f16ee1ed23dcc44f088a0cb424588e910b223cc47b831f094e1ee25b8c93f1276129c5b84387894e0e1c5bcc4bb0e811c6e1168489091a1c6a5acc4d116b12dde1ff891696b323a40dd891e96530c7c05c45479652122c24685470e1e039c0448b588a8f151c116885911e6129c18f838a96eb011405c4b7388660f6a5b8c44f088a0cb4245848d0e1e1c241ae831f10cd2dbe343887d11252db6410882d06ba0af61ff82bc89a306e42684b6780520a94028471b87fe128c38d46eb89b601d20d9c6eb036623a25a8c31f04d218ba59bcb37037e070446a4b3791c606f448f459f891623a447784a706ba1f3a0b6c16d02e516462cf85910875184612886108d8b122c24686c5049e094c3874b2d808a2cb2458c8b1165b009c027400380fa06c40014b1991ee2d9c46546eb837206bc47c450d808a2d42268c1c111ed000e02284d10ae214340b8800b00062c62268c04509a213c459b4175965a05d2362c48b091a1bac12886c496d710cc4a244bf897e136a27bcb3109ed151e2a3889296cf05145b34547845a23da29bc5370a8d2da6244848d034206425b3c489091a067c0c94b65969604ca592c14316492d8e022807700c601445b0c4cd09b12d7e116818296bb01740c14b238912123459145158b1214525adc43303a12d6643684a710e11f7625d87dc8d0f122434384af0c71154e2cf855296af07640f84b5583b208c25a9c1d903dd2d46158802900a521f643e83ff1115143e2cd850e969f165c2854b4d816e21625a5c503099b165c2664b4980922c7a297c5a10a5d135e2ce84d696232c440e444e38876138c2ba4b478b3a1442596cb2d0a152d1603d819d03912d0e26f80749683165c2a04b3f8276065259ec14102e52cee137831f053d2ce600c8194913703c444d4b37809e000405b4037806e015a28cc4d70b3a146259ac047016d2cce59780749663165c2764b2f89da2cb62cb84de96570484092886c9653016c02e887c961b043458644e98b3613a2593c047004e01f4587c04f00ea2c3c2644b25842205e2591c1490329142601980568a0314042844b21824202da078c10701e12c7e012804e963b166c284453d8b3614f2078c48d091603c225fc4bf0992013a58dc48d04b12c6605b804f162f13a4280c59b0991139e280859d09cd073e21981ce89c716842c744c5898a14320b6c50d00ea1314271416782ce00540b64b15828205c2589c1c7162301d428b8b0f8b36136a586c03b00d114b601c8056898f131c2964b0b88be0d242424b0981c2040228fc59f0a3d2c1e12280a70b2514a62d085288b27116c0ee822703f10bfe16d82fe8ad3164c21d45558b321552299c5690ae614ca582c5510ac716842b1452188b60fd424044fb89f616642904b0385b20bf2549c01300360a424ddc9bb033a2a4a0a3c147028a2bf2580cafd15ff05140c7423d891a090c11e4afd891a08f2381c54309df1624277468d848207740fb456d8b3615b2243c68d04861c0a195c45b090d0c9604f8157003d058e19584490649056e0b1815b003d2bee1bd849e8aef167c2bb4af9856e0d8a57bc09501dd2bd617282e7003d) (q (ReplayFast.packedGroup 6 0x42218c431093d13fe22d849e82cb0bec04d4147828e0592165c2cb00d913f61e0816683930b2403641c7839212e40e3410f821e044424f427384e609c422c44f98b3e13d658b83c482db01240b644ed82362c9a192c0ab0649138602e8b5e857b017c15e44df80b22d8a05bc11b016d137608d8b748007046c00140e380b2145a02ac04500a90146022805080b7016c0714171809205c2033c05900cd061602e81848537012c14d406380b2018a15dc05f05750a660258298853f012c14f429d80960a720bbc04902ed05ce02481728173011c05c40bb808e02ea05ec04701790ae602f82b880cb016403244db8b3215a2268c5970b05130e2cd86ea878f166c1e344c18b36161a25fc59b0a9512f629c8534894b14e429344858a7213fa241c5730ab112062b984fc88a316342c2444f8b1a153a222c58d0af10f262d083c8887715c42c544098b121582203c5890a0910162ce853a87c7167428343cb8b2a10ea1e4c58f087500462618010878f12f4008404f80fa011402741b7809206da1e2c089008e2c821e1c47116150e2e1208592870f11741e241fb88c207ea0fec46103f908e6246823886d3116c240430b88be0c2a1b3c48908110d9624583668623122c1b4430f89160d92186c45d07850c2622e83ca856b11741e3426588ba0f2211fc45f062108ee22f830c846f117c184421988be0c3a0ffc489080d07e6244840483ef11840fc41cb88c207fa0d9c46103ed066e22d84828333116c2424193891a08fa0c8c48d0475061e2468236830711bc290417588c21a32034c0690fed013e5b2804e8283145427c40b7810a02da095c489091a0652078c7c9095e1cfa073c4ad0b9901d6270807481cb005402b40df8b7a094c2e140699636037c48b80df0d0e01a446a8b2311d20ffc460406981be21840348129123501a607280df11f201a4442848b091a03d4047884101e22d24264859b09b606c402f804500e9037e34380df1646066c0a0892d01be2c8c095848b091a03d404780e501e213440a0804500be01d43438b2301ce0ffc47640e789b6166c2648045163e212a06fc0df166e03940738069112604ac43f888b10f2017c0ba8127109d05d603f80690d0e0114244848d00ea137c2cb850b109e08240ba8171083e04ec0c9414181ca1a1c0a08b23025603c40cd84d10256122c24680f501061a1c022818300be01d426f859709da061c0c883ff0f6a02e20c8c045165223ca0c3c19910e1060e02288ef10ce24ec02e831f085d050606f80e5166e0504073c48b091a03d4041801901e21224246819501cd0506222844d07c601a4449887907aa01a444784a70d0903c603e807f11360992072c68701e223045bb80e501e303c4591812b0916123407a801902f611342228b5b07b504ae0348b6e81e301a4343848b091212340788939111203d400c819511da0ffc49640f181be2cdc343848b08a21114244848d028203d410c801901060654073807d00ee04ac0c383ff114a03c4410412b888a11341f188f3030604aa0a0c0690d0e1224246889310f2222c43e805f16d20654404813b00ee0502073c687008a039c02e807509be165c27681b307fe236c0c8886683670114438819111c5039e02280e7119a216402f820900ea2cbc5a6419b824e21c4433819987fe21620c8c209016d061e45680f11059060e47b83d5119904ae47b88cd10b2129c10486f2824b14f426440e580d2122c244848d110a039447440e780d2122c244848d111623bc072cb3901e9037e093812b10d901a658d80df00d20394227891481cb01a411680df091a122c311406981be01a403f848b01ca23e448287171205039606f806900ee12fc0728b230f721502072c06900ee130415a80df09161134222848907c61c6c1ea87cb0f9e039421084a705562dac25240e589161dda034cb1b01be064459185410396049402d80450716061c0c88b23036601d426e859d0a9a037c1c381cb024a016c022838b030e064459181b300ea13742ce854d0a2213d406f822d01ce0394006800b010e03dc0c1819703360664246848b01be08b4387805b0ef22db42538069109600fc46541cb83222c8c06f854103222c8c474812500b601141c58187036601d427085890ade13742ce84f501be03742a34191824a016c0228b3700ea136c26e859b0b3a132427a81cb03222454092805b01be08b407386c58002167e022804e8323072c48a81cb11b2049459b8191039623b20c8c38b091212340c841cb824a016c0228b3700ea137c2cb850b09ba167428884f509b6166c264838b0396167c11688d511820f5459e459f888a11341f180df00b6122c244848d0e1a1c3c07380e50e16002c04380f7084a060c4258813032e066c02080691059072e222844d07c62cdc092838b01be016c022848b091212340e588d511d223041ea87cb02da1f3c09d84210327064c0cb8b108397049402d8045166e01d42cf81cb1199167e222844d07c6049402d8045166e01d426e859d0a9a0e2c244848d0b3e06460ca86c50321167e47b877907aa167a362c13b032e1b121c5cb1b030e23f40c388f90246016c0228905038201d426e859d0a9a037c3e68b2311ca0e2c3bc46c580b6011403a84df0b2e142c06f8b1302e2080436247d18b2215fa3e6c445089a0f8c24588f9119e241448184a707aa) (ReplayFast.packedGroup 6 0x4d24cec45d048a12341bc849f0826106416a494586f225124a4c41309fd240e18689030611151e1708349046d106622e84190a8d25161ab80a9047d15be20b856e880312bc20087448be705442f9493f87060dfc3df493b831e2bf249cc455030d176e111863e8a2b12ec2ed43f188260e8c1f8830c83e707cc28a493388b612340f1847308b124b60a885ec925712d419a8738923f2de43e44547891a151a48ec783095a1df23acc0430525149e1118634832303bc29381908bcf1d64181457b8bce15ea48dc3590305245e00a8178922b17f4257860e920b075c23583c883df075c0f741f38ef207ca481c45516011c5e1a8847106d1164e11285928bbb11c438b40e78bba039c2e445dd895e12ec2ee47e787ea066a3ecc22503350ee60a8839d03ae08743f383b88d730dac27f44018742109420046b38d7212b435945cb8132172c25a87d891ff1e4c34588fd895e18f23c9c4b5095218fa2f3c4830605172e2f384af0b951cbe39784af0f25149e07785268adf12342b748ed8c8a12ec31448df91be12bc47648df8e6e12d43d846bb8d761d7625984b509521d3235dc6bb095e12ec3f046bb8eba12b43a546a18d4212d446f46a18d7612bc350414b829605141c347ab87e60e8c47e47a58f4a1eaa47ec46f07b51e9621187a48f4f087430f4421884210943d3476186720d0c3b042ed85da1162474c2db06c62c1417e47d989521732258c45b09611d0e3a184af09761f623a1c751095a1d0a471c8e30fbf23a425786b68f53107c3d4475b8eb612bc25d87a08eb71ccc25687368e931d2425c84bb0fbd1d263ad84ad09561d223adc75b096e1d3247cc73d095a1ce247bc8e90d6e12bc34e46b5897212ec35a469f8d3a12dc34f47578eae1f7625787dc8eaf1d5c3a348f3867a0cc43b84757895a1d5a477c713095e1bf23efc7df095e1d222cec0470b391b163628302826304c40804797866e1e5a476c4a90e6923a625d84ad0d451dce19e833f06621dca472c45d093d238e35088df89521a8a283c07d0a0d018e04080628a9b124c2a6488580fa04d2016c02d1109165609b859480b7022402d454f8056153a270c1b909c1160e0258b3a89bf008c26f40eb86e203aa2b9c3710ae502de02380b682d707740b5440d881a160a46dc391026903ae0758364809f12ec02748d988920da20b5c241030d006600c801302d5224e01f80b48e1b224c3868a0691ab0dcc185464184fe09f432048cf828a05a2466c149031d16a603e859e8b4f169c2d981510b51140608e850080c703fc03148cb888210f419648c1820e01aa458c2db05f922b6196835a914b0e4c24f489b80b2017c4d542f385e61162449c0ff01f2267a447c129063e02e2031c19d00c5222e13e833315b1222610480028a0f141c2cf4885833a019a362c55b094a07ca1f0c07f0362130c21784c90d8900162a18b4109de2d0c00280b887bb0f8422383dc90ff008c587487d90fa281407e89a490fb03fc07c899c837b08240de859c90f3104c1864871873a0eca436c41b093d219e2418b0290c311cc0cc485990b229e453983cf14f5216642c8aeb07a22bb242cc3d307aa2bca427c241093d212e0cf81cc90831c6c5ab482d88360c22413c3a307bd153624b854c9043090c11c481984d60a8414c4813827a06fc0b94547848a2bea1b7c36f0a8d163e085858e9013257452882a514a51fde5248a5507fe29723f3c5770af91f4e20d815f03551f461ab81988f9f2a7c4fc820714c91f361a6870e8f970d640cc47b98796120c17e47b59392270407d89888ef31114291477783ae07c21afc2b706bd100e15b84028eb307c438dc4a50ab51c5e1fb83688a9b15340d540e3804601445b080e28e1f11c40cc470d81fa269a385c47106a20662375c14902f51a3615883b10c8d14362868b171669193e32d864f04f6190a0a1c14302f501b6036824b00d50f1e024813d078d0a761ea829c8d0f02ac0e54623846a03b20c6c19f028a0632258c4b10c4612ac25787588c471f9c25c875c896312c425484b50eb515ce17485728a2b0e7c1dc44f78086145215cc9fd13fe0f444ef416586ba0ae2018c03102c910a61ff8428885f011c217405b8242016c27b80b88b7b010c00f45a188ea116214dc3cf05350396072817a8b3b046c59980bc8b37089c0fb459986b20caa2cbca57040a27821dac39d076916561ac83750731164e23983f70335163e04780ec8b1b0b8c11b42958816127a147c28f002e0a522c5c369088e0e1a2bbc4a503dd154e2a98577076610dc17e458988ee0cb22c3c2e104751616170830a8b070e940fc457986e215ce07583108ae30ea41d3801e8adf090c24f41038132040a1b3c18906cd0d8e16d836284bb08d412e4007809215145a084c51686001c0b9456980be130a1ebc7d107ad158601e806a8ab300ac02380790a9e02dc27484d48a9f03fc031454d88c211740b543ab875607e22a5c03300d5151e174830e883b1074166454185d20dac187453b811e0414076450b881a142a29cc02301f60192165c379093d06a60d482ca8a0309840274171827a2cb42808170881f103c1b3452184b2096c12285208a6b00d402b4123845a048c02d452784b614860f18afc8a2f09ac14c451584e60a4a288c44f0585142e1d283668a0f2d2c09a45058046167a008c0b909de))) (q (ReplayFast.packedGroup 6 0x1b9c127873c925b17f4496863492db12bc31a4939895e184a326c629095e1932386c70d12d921f643e8938933726041d8898a925703ec09a48df882e13fa0b4c1750f0600fc0b4485b95b62bbc1568ae88d43086c28480d2867f0cfc22d86ba8cb710cc42d45cb886622d219fc33f08b6117c46f433f8cb60cfc09b845b0b95196e230845b0d410cfe1978097067e035228dc45d08be0a3a19fc33f0a360bec32d852d124d196e28d82fb12560bec04b849508ba125c22d849308c2142401b83fb022e14b421988bb0cb6206a2d3c0ff0b4d24ae29688a08a37146c19783408cb703fc0d685a68c1b117c32c4125824a1f22271c4e3076505ce0d881728bff0b2414745b5859215821f6c39d12090d0621e844106450cfe19783ed0b6a0d0419f860d07da11842d5c5ff013216aa306c0970cb619122dac45b065e0fb4230860d013216d404b864b067a19e432dc137092a125c08b850901a90fb622e845b08be196c32f83ed0c85146e22f865682d306240c581688597117c12582ca85db106c1c341af85da007a03ac04500fe06bc03a409b810a046c04d422f86d60dd407741db84aa076c117435f85be0d7a07ec99b125603f450041c7833a01ec5a7851b038d08661bc8218933703fc495475595360f4c52747018eaa1c0412a86d69333266453a8ae107aa2bc24ccc99914de0f3c53b499987a60f4457140f9933203f407c89a29333266c07f8a02927324e44c6496d9322271c07d89ce927f270c07d89ca9273273407d89c49257268407c8998923f004c02b45738cfe15cc3064903804e014247ec04b098523e604480b891d3008c028423183b608c2472c8e514a6082454d48e5840e0814530488988360c32442c509059a0b520a4c14902f105b6004800f02d9122e04c877683ef079c00f809f03ed0dc6245837109fd14ce29983608fcf0f541e88aae80a7011402947d982520c643be47c984de0a623dfc38f023e22123dbc20915391ece102820313c51ec652987a7863e29621e4c1d907911e864ae83d512d10d9e03181891271018e2088366805700ac03140a78492029a054c379015100b603d802c8a9f01e42a74195883606523c1c2410f0516361b6858c837b11cc11287ca809301240de4005808e00123cdc11b0ef91ba604c8b5688b3091c24f435586aa2352176c1e505d9084e109845885cf0e9c143830c85230c241c383a7052103d617182e701e906561d48159070d052e0a5819486f7092c209837b11c911de49f86e90f8d07ae00f80e903d50bae23b82ea8bb70d541cc44a98bb623f425485da8f2b010c186478383ba07da3bec08501711d8e1aa823e8d171a2c25a863e8e830cbc0b1833a8e7311d40f284588d7f094435f47358c52088c2ff472f8c3e189c127863e8c231cbc30886128e4b1c9431746ad8d5a180a176c47705d9028e051801e83cf077c0f0801e83cb07940f341c9807a07220f3c1e7003d1cbe12982550c410f8602483e08e4b088c30246e987021eda110c2210c0d0bf617e88b105b21eca358c9ef14b22a044b68a9f111228622edc60f0bb61a2a354c4ad0c650d0e35886a90685029e05381ca8d9f16241ad46c384a2094c361463d8c7a1c9439a833d0e9518f631e8341067e1c82358c7830f620cf43f046a986820cfc3bf468f8df20954367466386ea13fa048c0910126116230ec4730fb117de30787a70c7d17ce0ec81d70d8d08863548632843f087c30e860c843f087c110457382a217da2b3c2d90cc5151e13f872e8a2326ec51b44db895e18b2236c4af0c61119e0eb846709b5037606e86ba8833158c3b043cb897e13521e1c46f0fcd0b0e38d830083e711b40eb83ca81d705442fc40dd81ba1d0c06e82c308322c1c07585730eae03c447b85f307860de40f943c38ee61d5c3ad828f04fe0adc0b38a3481d72c1c20c82c301ba03ac3ab877301e223dc15b816707861006257867a87871ce43a6892d07062902161c0dd095a12ec1618379080203ac3a087310eae1a3c15b8b070d46054428881f38786086c0f94511895a12ec34786a302a21d0447c837d02ce2902200c2c306f209142468400858712ec25684190eb603ac1614419848a12341bd840188021d2220ac6e904a61f220f9c3490a8e161413b809703e502a605483570615100620a84fe87e309f42888760828f05440f740dd8d761d8c20c899d048a12343ab87490eb625241b880f105b61dcc15b814701ba2be42b3845107e223a4197877c87e31d2413b85fb07e210020a3cb070e920fdc20982450d62051a3bec183080219ea3b9c72b095e1e2a3b5c21d0c651d8e4ce875b083203ac25d84ad05871d5c48f873105861c9a2b2c46905b21ee22aac29715cd0bae17584588a2315942aa88b08473096c11c41479206051c1c3444f8a22159a15ac3a30569051e021814685870b6c15b833d04f20bf4161844f0aad1d8616d83608e3b005400e82908b4311741d185a08bf71e2c13c877e844317ec11085fc86871e841a1876a8d6311541d4893a8c7b1ccc1a1871c8c3b187410e863c843f088c10f86128d5b088c31646a9844619e219dc33b0ee61d8435441e983d2061a19dc33b12561ab219dc7950f3e0cec3b146ad8efa0ccc3df46a98f360cdc3b444e789ce1ac41be86ac89cf0e041bf86a883d708e40f4c1e903d6007a04dc09b09ce) (q (ReplayFast.packedGroup 6 0x4fc00e804d08c2016c06a845f003208ac0848027032e01cc42684e10a26133402889c7056101ce08e801d009a118402d80d508be006411580f7001e009c283811d001e118422d804f04520804013838d066a24dc05e405b85a2013c230845b019e03041148201003a06840398847107220bc19a813901ee041c41883c500b613c411684c5107e08440db8836810713ac5a384e080e7013c230845b019e08a4100801d0342003c19c88f110d204fc0428073166a13ac5a38139034223c42218197020e08f444684e104b22462027c019003a013c0d0808308c2116c10f8495087a110c24b8441042a021c12c830f0321021e08385208107118422f8019003a013c04181a1001e065c473813f1076038c07b81071102021c290890709c2050409140e388c2117c00c801d009e020c41d809d88660ac404e4083821a08aa027c00f009e1cd422e845f08660b4c488828f0d1a2422027c04f113a01f4007801d0342239c09f8027032e167c26583e302aa020c28d80e28107020c164890881c72424041c3b108662442027c01d0032117c230804f04561a82027c46108b6087c1008221001e0074013804d01ee034c084804f10e6214447083c4809f009c041884d0232013a041c11b009d01c643d8857113201f427c401d91ae105c24b800f029e06ac00c845f08c2065c00e8083022a02d4020818500ee038c26f88e9099201c43118433038203ec45581bb1141070644381bb112101c603b8045086601c4160893d03771174346407180b2244c49480711141061622e881b08661a344144115804e125424b845b08c203dc08a84df101601f402884c9099e13a42038185102e04742808135102a0e3411480c90402208c40383350179061611a82588107116c22f80c3135603dc09b84df10460d0419d401d91ae105c24b800f029e06ac0228019032e0074402807709be23a442480f70992020c4d58832810703dc02c80fb1062188c41f8071823a0704261401d91ae125c24a81970c9600740388117013901c6219843f087a125c20b80cf07b626ec27a886f128624d418d833e803b205426f80f70139003e0388083033e105c00e88d700e2020c007843f086620a421e83db028613d2007c19700ee038c038800f103610cc01488291056207c1368051099214f414d881c801f020c0cf8019032e10b421582c111d624a41ff81bb0046016402280510992143c25f84c1098606142148925001e0e1415e442b88be118426f80f711260274422408380e2065c406807711ae038c04188bb058222fa115c03b0169027622f84610a9901c603881a7034222cc0e181970b96020c15888c903760272038c1a7034222cc0e1819700e2172c15885ff013b22ec46488c7087e10f421688bd07b609ac14d83cf013a14fc2a2817b168e10ec09d8b5d0856231411584a704b222e22ffc45d08be17fa286c041016913d63678648813b231c46488af07a21922041c45d08be0a3c21982b1082e065c15f82c9003a067c071880c8033117422d84610386004c04180190c861d6404789270452030404e820109ea214c43a889502420f1403e84ef099e172c15888c711d2143440688bb059201aa27ac01b0026117422f82930c86009c230845b124e08a410087590182023c22e8019138213d44e149c180fa10cc4e044f588c2116c493822904021d640478643138a13d24e3c1c30cb5271622e868d138913d6230845b124e08a410087590192023c321888d11ae21a427a8902938b0abc48184c909d210cc43783c51121270e44384f910c51cd621982b10c97118439a864a9383117444a88ab0d1a2282493c7590c862704026892701b5270604e89ab85a204e24d3c07d126f13bc21984cf056201423acc9270eb1192e22d864a924f10f422d845f08820b4445647598eb2190c026846108ba006404188c3004e1fc410080d910d201cc48fcb3511c313bc26788dd80aa235e21982b080e70804039806f024e05c448c821111b91fc622d84610452087c4864759887a1104197860d864e116c22f82d106750ce619f833588b60ce430683350cf10ce622d845f06620ce432f4643923e190a391c31b062e21aa367c6cf07a20f4c49b46cf91c20f3c46b464388660ac4219880108c2117400c87f10026006c22d845f05261fe41d88723096a1e022d5c45b08c208a410f87f48a9b16ac32142b18562153421f843d0886125c20b83db0d9e249c49082a70556248c3fc80d10a1226ec10b46cf8562153422e845f051e14b4169845b08be110436789ab134d007622e849708be06ac00e875893771bac0a181aa935710f422d845f08820ca419d892f05561ff24d3c801126a0aa44a149a588b6117c22086ce8a9b116c2308229043e15344858909055614b43fa42b1934a0a941588934934b10fc21e8443092e105c4d288010a9a00dc28483db035624d437582a11286034410b49a588b6118415189a50452087c48549a5855a0a8c21f843d0886125c20b87fb125e034401b850907b6085c37581aa8a9b116c2308229043e244200ec01d002e1532282c0770a0910a60dd84289347003414c47b384361ecc3e749a18d0a267e25786368d8f094412986c6933b12bc354473d8cf612ec31f44db89b6198239bc7070e1312ec256863e8e0f100431946bf84a61afa371c6e30e0e093c39b46e78e12) (ReplayFast.packedGroup 6 0xb428c8b4486071afc38242e9853a091c47142cb8a5a221215ec0970b861a4c04c80550df1040607086e909f60402118c0e105b614cc11842b58d7a122c34940df837e037a14ec34f02c506fe0df829d0b990ac6549850c853b09542df400b8a82002c35d406780f2019a14dc24f046106fe128824f0b81002e00580d588e20ba41a683268017090c123824b06de0614238875b0e9223dc07380d5013223b4005870b04362d5c2918525088a120c14d81bf06020cbc19e843706d217743b983e501761d0a14dc8ed04f20a542568730801712bc25d878b0bf6002c0c4c21b0e15002e04c874908e2002c5ab832f0a460da42ee8183088a0f943a181890fb50a5639582790e4109b62e3833d0b91061623881848447088c300404d84361c3a013c027009909661288b54842b11dc3ea40ad814202b400f40d38272034a03ac1190429017602e8074846b102c0fc422d80ee23a2115c317103101ae086806a825b0414096421f88160eaa10bc3730ec507ae12281ea842b01e44954211824223e20c2c3490309070e20b82ca8383092c46f41bf81320c0a080c0990201016602c804500ee21fa0ddc24506e106e61bb8236836f0fdc0d3c413070d064e1de83f8832306cc225819883130e7405d418585c20ca20bbc2250e1505c638b822882db046c09a4143828619440aac64f028609e432341438c82193a0a0c0990d8904fe12782550e4d04b604780ee80d700ec03541278d861b42091c4770fc104762088189048606aa072c489052902ee13f83b2813b1de41db408388ba21b2038c2b7089e0d7a02ac34b0b09002e04c8841060500262308458800f106c13240058102002a000c98d000202744be4001932e0004002898312fa06c40728055000d00164c7898d132600044cb8127036a017c0728005129601145a18b410012160c4be4009836a0394002894b008a15a426483cd017500064c3800116b62652000c0050002252a002c997000a265400483cf1319002e0da8b42801300144ca898d0a5a262c151852d000a265401b899b0c8e0ad432440058246020c072899712fa002c4bf89930236263402b831f002a00e4002898b00e209ac4c1829f079a04740044127825225f202ac31f132500064c9897d131a049c15585430a6e13bc269888f00020152093c997131a049c137898e824f0aac14d400787aa001c0b6829e82472d6c4c3411d840205f208ac821119a064a05dc143017503f60cf81ce81cb020403f897f0016252a071c07f1659035631284bb0c410026002859d00ba00244c2829f079a1baa05dcb2d1301002e4c6800b132d02de13985bc810706d44cb400b92fa020c296898b019a264440c85430a8a13bc26280cb131202dc4c181bf07aa081c0bb800b017502de05b820100e502de05e809d8252264a043c07107aa15142628812810725f418d80cd132101ce48b805680e30f54135829e80b7069c0e4405381fa1ed2027c7010e32093c379404d8de21d441278714804f009c36a82550dfd009e12982510d910076380825304a21b2a00cc6d304aa1bf2007c01d001e006402787fc8033007400780190fde16ac1cb89a4803b006422d8461003a08a410f889d004e03343f8402788c2116c00e821f0452217429a883b004e0cfa00ec5350032007406580d11066229c428833f0636228a013c31b1215007621f843d0886085c5b980e48033003c00c82010b5614d400c820108c2116c10f8229025a125424b883b003a045c04e401d80320804007801c803310cc1588019001e10fc21e844107b605ec00a832d00ae200440187ed0ff61ffc1e7831f0edd0066007819700321fcc01380c5106e21542ac8509101d009e21e844308b611844688217043d00660cb8019009a009c02980d100e21564063805a80e310f4221845b08c2085c10f885c80b710f4221845b08c2034410b821f1075014e21e844308b611840688217043e2052013c04d0032065c027843d08861fc401380c5042d013e21e84410c19013600c800f087a110c0cb85ab0fda1fec3f48217023615643f580c90ffa0c6c05e84f30a6e10cc158829d1005009e41188690ab2211a00ec5090b55006621982b1001e142421e843f07be13d4400400f8866009c03e804f08c2116c114804d0422080400e81a1001e00641588903099213a458e805302e206fc0db88f480a7117c2308855016e0f1441b8877021208aa013c04f08c2116c114804d0422016c100801d0342003c0138899112e06dc58e84c911b9013602d846108b6013c1148201001e009c02680c900a6227c4198851024e021448f4053838601cc32d807100e6217c0dc811d00fa003c02e80270562014a039c00f00e20174027804d019201cc41f81b909d901ce03e800f08c2116c02782290402009c49b80b680e3118422d804f04520134064805b040200740d0800f004e215c41c8899134e02da026c05b08c2116c0278229040200740d0800f004e013400c845f01aa08ac0848071003a0134230845b009e016c007822901aa117c00c822b021208040cb813f010601f40394083913e2144041887280e70074026846108b6013c02d800f0452035422f801904560424100802700e6217c27c888280e7003c09f801d009a118422d804f00b6035422f8019045604241148201032e01cc434888d0107020c1e24073801e)))) (q (q (ReplayFast.packedGroup 6 0xc6c092c1250459018652b8a510b1a04b452c8a0913b60c64030822a84d70afc1828a51018e257417a80c3141e2024135440594a60a8421d831b13b509ae03e802900a2132c202826b14a5120605f8a0e88ef03ec50444198832276a051c0a3036d116610e8602889f0f04147422183ba0e12017c02f04410f2e18b82a10456150c204834682cb01e446d4065804601dc0b283cb00c9110e5168a85033a26c221fc46f07f110ee3ba84af0e3d10ae25584af0db110a61fb88fe82b305840ac801e838f29c418c89de82e712b4337413d827a071c0b9442195ba2b042538ade87df0aac1f7441989d214f418f89a3111d0a563c886df04a61cb20dfc1bf13ce0c5c4f2402f805e0a5220ac6110e5d07162f8862f038a19aa0a4c1490709006e009801a88230f7c31a43ff91b208ea077c0ef12750bbe177867e85e31c9433641af8d5a197a000c0010e1a0a8443e40a585e20292021c30d070e010c0d743fb91fe06f439b43f18d1212bc31d43e3895e1f021efc62d04fa18a21edc37f0cdd0f3e1998564876f0ebc080827f076d0ec61d8892e878b2b241ea8a66876f09ec3b242198432194a1d8c2a512450ea629680c5047d088e00a817c8433088c31540a588a6029410c42c381320b0c245413f824e04fc14b801c849312740d640a3849211541d383a901450eae256867487470d2c2c342f3813e02ac00f423185b6159a07cc37d046102c613c80b0800303e449f8000849f09cc1794019849e1b1c00c4391882a1cfa1c4caff070b096c0c3437988c2123412088a4854f2af41538abe86ef12bc3a2421586f20ddc10a4379957a25cc1548abe86ef0abc150897486e32b441518ac486df287c544826915350d9e56b8acb055625ea1b1c36308421e9213ac3d1079e298212ac449088e09d2127c7130e9a093c37741278dce049c12a86c30df50d8e3d787a90f590d863a984af0fc909e61b082790f450946371868f04a2094c360427984f209f43c7436184f609f43c3435f8f121b7412987288527082437a421592ee0a94562412388ee048c10a837d0f89006e00d8292869b0d341e883d315610d3652983cf14b90d26020829286830b9433b4335866a0d043db89ec8683081c10189f6866b165c53143318f661f3c4f7820914b10c0e0cf8afe86032ac452e83d315750bfe17f87710ece0cc43bd42ff85fe23cc19987ba85ff1e5c3ce41e78ba2174c14b85ce8167079c0d940a5816602942b8412b8922123c09581aa838f06c40e341fd808a2c3a0aac2bf02a9039618a820c809f1234072401d803a013a051c0a303f9092e04c85e68107092c041428b850e0a2a098c131061d0a2e1d1828d051503661ad80d885e30a342b842ef8a4e1822172c4bb0c6d035e06b853501b50a2e22f8af50e710a0e24d8434815b0ddc145830b046e0a0c056428b86ee0b9457a80ad051608fa175c49908690ba60a78b528387090c1b3413f83861b340e1813f0ded070e181824f0d7e1b6a072c1c308be0de412280e4859b2bd418542bd85b211a41ce87b8856b247425a84b30e410a061ae876c81631da42a38780814702c4051426b84d60a0214ecaab14ae0f5455b40e581ca037214dcad714d20f4c5654295831227e2136c3fb07f211bc0cc42679452289c1ea8a2c8013105c004425991ca27d410189de844306244fb421385c62bda0ecc41307ee0d5c2c541a783b2147c5a98591029e0e6c0d340eb89ce03ac35741e58486061a0d7c2eb035d06fe18d8319152d06260c4831f06322b120c4cac706362b3a0bbc0ad047504c617882ef003d04be14b83331589040e11284730fa104063af878504fa1e3206fc0df037e1712075c6b707061aaa070c0eb0c1d02ee55d87e714b5019e0f2821280c31c0c1084055804a16a2026c27f0af602ea017c317063227d2005c24b053a0cd4026802f0a2a0a7419a800b005e013414d8247048601843888221093a019c070809700a903863e380e116ae1474292852f09022d541338b0880cf1f1c07080990dd21474292852f090204c2030c4bb009900be02684bb00160a741258243009a0a6c0cb8671030a18942d8865901c20c4c16d809903120404374812f0a3a14942b1852f0902120c1b1836104b2040c18082c1005e019c1c4856d09a9013614d8335053a002c1258243093a126c02686fd0e7e17243a580e1030a1ccc03081890dd1018604c82db0a4a120424181030602018413b82cd052901360058631069a01340c2829d0eb5013614d8335053a092c1238243032e05dc073849d01320bfc2a8855b0ac61214136804d090d09b60708b0907221d820bbc29b053a092c121832f067a05dc387821b04da1bdc07081010dd20e3c20c851c82ef0bd414e863c809b05dc1a8804d0b860af415a871b05fd0a6e14e824705361a7c123829b053a1ad214dc29d0016091c125824305360ba41a084bb0b750d06123824b0486002c14d82e9053a0d0425d86948683091c125824300160a6c174829d01c20d02174c69b0b720384349429b853a002c123829b0c0e1f7c1a4869a85370ba414e800b048e090c1af81850d660dbc34e869505361aba1b7c4bb0d361a5c34c833d07e10d7e1fb871685371a9c16d83610ad612f414d81770d210d3614e86ba8263096409887e080ab01543cf434986fe1a8a1a0c4bb0d5d0cd614e875c805b) (q (ReplayFast.packedGroup 6 0x2f637687db04a61d1202ec019048609dc126841b029e058405c81e503d2075422582870eb601740a080bd0aee156a05ec01911622c0c1c881bb0bad00960ca817d08361d7433c819b0896111c0db825b004a006405dc1e50173067c21a4025804a02d61bb87da80c70e9403140a787ee024e3c9867881170fec30c876b0c0d022610d8258810b089c053407992c211fc4b14077844e1f4203ac35911fd01b63ca838680d70dcc2ed404b891a012a032c3fb082901861a680ba80bf010430f405d865e0da43a0405b925a12bc070868080a3086c0cd84a8809711844274041895a186201ec2411096088201dc60b0c6e087430d40338bd217ac10e85ec80631e844b8401b80361f9c18040258eaa2a82011c9d9144603fc4dc400d801a006e4ed8a5314b2008c507801b13a2033452b80550a5a2942006c03b003627444ae8025001a276c0428a5514a609bc025805f14ba2964094888f002213ac279813b102214dc15d829f07fa1fdc213842f00fe01dc52589a90342063a006c01b13a2276c0428a5514a60afc01e8a51058226a4006880900b62962006c01b13a202140118a0f0066152c46080cd01ee282452b812105420c6c018800d09c900f64ed82bf14a600f44d4805d14aa01040968a56808301dc00d89d1010a29540118a0f00be0e5c16a87b114b2049409482ab085e018452d403d93b60afc5298023141e006c4e888d111a616d40e4810702222824090803d149614b44ae802500fe010452b839705aa070447f404185520c6c028800d099100f62da803d0352043a011c0230077294c1708a588047276c00d89d10f36008c4ae803b0081008e27784cf00450186219806080b7223c18f84f30a6e145a02ac7d90e0608aa020c509135100ee08d801b13a203fc3cd8b310a06059452c4023803601544e8401f810a223a00dca5313b6007c52b802314a20a8400d838d0636145c2a184090f260d1a011c02314a6007c52b89db063601b2011ca53003e295c154805c803f294c00d801f018e25741cb8393141e296401d8a51008216d418289a9069e0d644ed831f0876008c155828f15260ac438e8a5b077a04c41bc879301e611dc2ec403b80360e5c5078a59018e257403e8a53054a00a402884190991007e01d8a51003e26a40868a0f0212282408c801b01ee0e3402d895d005201f409a8503099a2024028405b818e295c01d8a51003e26a40848a0900360dd452982a114aa29641b28163062e0a0201dc01f13520434507810914120464089803b01ee006c02d805d8a5a257202dca53071a2344469807d026a140c20384cd00b6289c48180e30552292c52b81a91149016e0e4805b0346292c02e8a48803f01d4504810b00d6283c032895d00ee007c528801b01ee0e3446888d300f2295c18288a514b20b1c08f828f026a294c1d783bd0a06296c3c984d1069a0fba03cc0f714a60aa411684cf080e03ea03ac06b141e006c1c680750a062cc452c89db14a60224447406b826e006a032c01f01262942030ca5d036a292a00fc01f00ee01e4240895c803f006c00f8a5713b6031c13b80f7071a25741cb8a0f02da0194281401f93b6007c18d8a52803f007c2a1881914a5007e07b801b071a13bc203821102da28240828a0e801b14f42748299001a02e200dc01f018e006c030835113b6294c404834a80cb1334404822c80c30ad400f80c70036202200fc01b14a2295c29a895d055e0ad452c870f08f2295c00d8a5100c2007c5074061817e25744ed82af063210ea00fc01b14a20e3c1e58a5280370104529806b0036295c52c831704d5006e0458065050a0b1c162806100d6276c063895d06b60cbc00d8a53008209dc04b88d111a6296418f843b0556296c1e083f307ee11ec1dd849f081a007c52e8363016a093c0a683650466163a05ac45703aa077c18785e701d50196529808b14aa09bc16489a9058e0b1415f806100d6276c063895d06b6006c02088d111a60d2452c831f08760aac52d847b093e09cc0fa80b501ee042c0328a088117031c4ae806100d6276c1ad8a53051e0b541fb840480d701ac1a888fe8047257416489a914aa0494155826f00ee226c15f8023053e141408d84c911fa13a425f84dd017a0aec045808d08d60e8421383d68047257403b80230a6e134c2cf406b8626294c52b809312ba01ac16489a9090a2952035ca530552295424287c91352150c0358561080e283c07b80fb8f7e2962049c04100ad006e52980610126023c54989db1412048400d831304222cc42778503060e295c1948471068606e44ae80bf141e0b244d480fb00f212bc09941b9899e0aa411681b8860f276c0478a0900360c4c10884eb09ae018454982bf0186031c507895d00fa0b2429c89a88037018400d89db14a6010446888d3060e295c1ad80c712ba121c04883bb0335121e23d840594b60aac1a5c7a708750c1e18d826b88760aa413541b9859226a2030c06114a2294c52c81b9018e20241a5843b05c30c7c4ed41b994b2294c52b82a1062e01b60b1843a80c30184529830514ae0c1c02088d111a60b5452c8a55062e06e4218806d13521214135c05712b906e652d832b07ba0d343c9836080c3294c1358a5700c229440dc82e108091216154812480c30184135852d01b501861358a5700c20b244d48a55017e25744ed812d8552) (ReplayFast.packedGroup 6 0x34406580291186208c05188a68163116c23084a90926003c24b81ad000a125422e8461121a22dc0878815019a2274051c1170b4d00a600280d10051025601b800480ff1e4c22e845b08c215ca02cc1b1005900a60628846800b12c424a845d087a117c22080b10c9a00a4002832300b20a3c169830f012901661d882af05522482022c8c3067220d2002c45f08ba0014220843d08b612c414782d3115900160518029016212c4002804505a6117422d864d08be02e2022c45b08be110421e88ac800b033c450811f001e23ec0228921125200145988863063e03243be88428053028c05884b110d6193422e843d08b6117c220802912820c9c15780d3067500a606788a90236003c4808947036a01fc02c8925005204ea02cc00f120206d422e845f051e0b2402c8824814b0ccc19f40a3919602c425880a3014a2504498845d08b6117c326835b054a034e169828f124902e63c98278814b028c48789310e4602e2051c0b1014a028c43280bb8552193205bc2af0c99028e052885d016212c422e845b08be21a4051864d06b60a94169828f10c5029625880a506320c7c485892f0147116c22f835b08ba117c169828f01462482052c4b108b6117c052833b016d02e622d846105e102de25880a508b61184178845b08be0d6c48640a588ba117c169828f08b6118417880a5121102c624a843d08b6117c23084410ffe1fb405887fd064e0c6419f87eb06760e6406082f10fe902c6465845f0962116c1ad82d308ba0a3c3fc80a58f2602c2051c45d08b6117c23082ef035e09fc10c409588b603aa048c27d0c99003e258800f0399023e22d84610951014e06380cd0a12014a00fc0d1003d01b6199855480570b4435d8019805600640e640678e1218ca031c02f0106053414d404386de044412f8261142500ae1fb841308690066384842905a2106c0218019070e057c0334019808610a420d83a500560064123815f014604cc2da87d2803310a4223819b05a2010c1128018808710a40318447074a066c113804280c710a420d838702be018c02140678b260062027c7090115010e214819508ba106c03381e3009e123402184530b11019e027842900ce0bb422984470659019e214841b0172013c121838508ae112c196404f88520294048804f104e014623788fe809f02940488429111209dc20d838704860b440338793011e01b417380950172061c225836900a226841688793012a053c02780e6812b12a4114835b06760d840068113156901b6121841b085201b41c380b903d1023e12d80678852029444480b700ce09c449988fe80cf078c20d842900da0e1c24682d108ba056405d823d01d20254047806701a502ee214841b01720e1a05bc1e30852106c05280bb070d0246214819502f610a40ca81790852106c1c38037111212340ca82d108ba078c23a85a1051602dc0488095022a2c941e180d8814b1c240528455024607941218447091a10a4168841b01e21e4c33c894906d202e41ab8309058a0a42078c42905a21e4c07883690cf103c6168841b08520584184828d0eb609dc045835b0b260cbc16888f70b62092c0eb8156814b115409181e5030220841d384470736114c2468429032a0dec2bc81eb01d2058405288ff06d20b44197841b08520c2413b87090eb60bf42ab84510c6603c43b984030fb9048e12d84290c3a23fa075c7930245039e197814b024a050407340d3806e034a041c0eb0f85013e041827708260fdc0a4816505a21054027824503760e1428581d508960da438b832f0296055c118846b0f720e843ab408388260fdc0a48165061a113422a8083093a061c20a416587ee05fc168864d06ce0d040a6c2750789020e1fb8413010605320aecad5071e28820abc2d100bd039e16880e6829b073421a414b85a21d6a0a4c0370a5a0c22094c35706d100460948010800b04a4002413b825207f2024c129009104de09483e0826b04a41e3413382be0c22059c133048e02cc0ab81f68267091c0ae8686807b00f412b40e3858a113a057c17501c605aa03bc35700ee02bc224844b061612742cd405586fe0e0c372402b8826052a00fc509135e015c01b852d006a28ac55489d515722abc00f84d900aa2ad40668a1b0056153c54181970399015602a89f082630a84326401f9662007c4f8412d834a233a094c5a3095e1692012c2270049049616888f6824307740a4411987aa04f2089c3d31555044653f8a9b04c6285a087c83b107a127a01cc23f00720b32086c1730cc9042e1e084f6821312dc3eb4107920a041616b832881f70b1c16a40f78cde03ce257862e81d712bc39d40e3831a05a418140e18b3210fc3e540d7824e085421d40bf89720fc205ac3750105029e1fd85f680bb03441d4402586b2035a00cc08b0f5602d405388f7004a08a438b80190c6602fc3ad805d08d211ac372405d91de191420d87170be6186412b80e1073610dc0db830d034e053c13b852b16a60174292832f10ce1992070c66505b20f3c1e482770a3a0ba441640bf91ee17cc4778019014e0094114871706ae07641b4814f04ae118c5a9851d0a52017425786ee80bb08340c486648033029c20d805d105a21e40b083a7049a006405c824303d1017647b80a7004a08a413b871700ba06dc0ec839b0eb602f4319861903ae094c3bf83cf0f81))) (q (q (ReplayFast.packedGroup 6 0xc24683fb05aa00641c28089025a0bac27f400591fe021c147400391fe017c24681dd048211fc0d9878308f60014063800901860fec090800d065e0f9401e80a5016605ac07e86b10006254403c896912ca0c7c0408048807b0fec4f48967142a2a9c551811b063e01f409b804914fa00f454c4003801a00e44f58a7f11ca000a02fc8ff04820774113859b013e06cc02f815b078223fc12a819880bf23fc113819911fe09040ee859b044e06cc1fd8385028a0bcc055812d00ee012c0718254801323fc02f821b0f06077412081b3091a0fec04f80af001208bc27f83bf00fe09b2057c21b0f06077412081b3007e015c47f821b00be2c1c09c80da8113077412081b307f600f4057405f91fe11ec04488ff04361f2c02f408991fe0fec1208121091a077410d81b30f0611ec002808901860d4405889dd142229ac1028a5f007a29345a88a6c81630fec103820304b627ca044c21b0f06031c12083fb024202c41038205011200e412d895e81130fec120812104b60222058c24107f604840588039011202ce1fd825a81630fec4a7820304b6254a02fc3fb00bd02960528954800b0c1400240a591fe00e407540a3800223fa049c8ff1476290c05d800112ad023e04783730e79023e1b9899c810f006416a407b92d62a9401c8aaa8023004403d406181b2018203dc0ed002d01ce0c288fe80e325444f680bb13d501b606480910579013e1f288ff009e018e237812880c3004406a404f80c21a2c2568061009e024a030c023009e016602c80e70681016600c874280470fc4216804f00f6008c16a82890211014e06c80110615013e16889a1008f01ec1f840438566193201cc2a50c9900b619b864c80530cf4326402387d6193200bc311005100461b68028801f0dac014400b808e0042004c2410471000629683fb0012003c005843300ae00dc3268509002a005c01a8023005a085c4a2823f02ee0e8c09c849d08ae084c12d82390002037c01785ae805b14b41fd8009001e002c219803700ae005401a802302fa142400c802d0c9a10b401c829700860ccc2f7875b05a6050c052404394722b645388a95137a055402c40398cfa17d432e827d06661442016c52d07f60024007800b086600dc02b8015006a008c0b180f68047142423f80cd06ae0d441ac817d0c9a00642168023001a00e41a0864d04ce0a5c53f89ad15462ac40da8155005900e604185f10cae199c221827d07aa2a8a011c64d0032013c1c58257082a008c01c862f0cae028c3334039852e0d02011c04308222af2005c00b0436066c195844b018e0d6401b81fb009d007614b864c80372b4418d89fa80170fec00789a100360cac1b484490196111c22580090016073417583988027198430f80b10c1d002e02b8013002a1934296825b001610540e6823505060bac18780dd01dd006e06880570446006a007c18301a20f0a005c00f15a22b241508ac08013002438b801d04861234004841707f6008c06380d1011e0e2c1e1817f0016022c0308340801714b41fd8009004603441e1841702fe00741218019091a023c063838b059e096c029835700c6018401c800a80c719340538143070210841a083e70ccd014e42c83310c35008e1678009065603142968369089208ec10d83fb082e060c0bf801d0486123400c8227019600dc284811d0356008c12d8063021a19340c1817f0072216414b82b910b6071c18c83d115cd00e617280bc8047193435c8663005200e4000825d00c6014c16f8023052a01c442c83e7070601b4330407182021b843c282c30d49008e32680710d060adc01183b701a501c64cc8859052e0adc1c182b90526071a029c35f0106266415b8668807316b42d7864d00720e0c2ea85e10bca02e4036403990b2178c2ef83b700e1007e5458a0b06ba2a3a00ec00907f614b400c8057002e00d4039801f06b2034400e80b3009d007e1ff8038803b0f7412b801f01a2002c1a6801c807301cc1ee871704ae009c1ee8062801f0a9c15683708017193400f80d115360a8c54c4009882e0fec296801907ea10cc02b80370c9a142400a8035013606b40bd812b012a0704004800b04ae014c01c8027001e0b4c043875b066604bc51889b5151a04f4531408784ae021c0858656810f2b4c55f8a3114c6021c562410b867a1992007c52d004e095c00740278c9a049c09f82511116009a007c5090286003c5618a2f14be2af408c89b280a7015c009835908fe0d5c027805281ff12b404540f18c2e087430240538a5a03c4076805281e3095c32680df0b662a6c54c827d03cd03ae50b847f1449039629480e4814b029454840e98f260d12073c3e70c990366171802881ab0c3c01440d38e9e12bc3f140a384fa028a064c3330c9902e61f38684816307b405385b705860b6c16c802901aa19ba052ca33033a26da051ca99150e09a450e409b89320922002c00502150256002856e811f0014452407f800a10c203dc3e90c99011613d864c805311b43394021875a062c207400f851e050c5434005811e001406280950c9a00a4197800f00ae142401080cb00fe22d4406804510a620d444a807b071a029407f809a80ff125c002800f0926142404a81ad00fd023e047864d0052001448582a10a5a2422014c005006e0014007849508ba125c24984610a12015c0d680350162) (ReplayFast.packedGroup 6 0x2ec56389f50fb2275a00dc97912a61f644a6401580d60046039800f07c618ba007c25700020094047807f089208dc02780148003003c003808f04ae000400b80d900a602240508010802f00f44bc8acf01762b1a007c257001d005600d8ac8801f01640174003801e007c0018065010a029c10f8037065e009400a84af0c5e18b404882d91606120c2fe81f3073e12b43a34015802a000e001899e802b029c1d5400f8856000c00780a70081003e25786d680170fec49c4003895e000c1fd86128007007c25785fd095e000c02383af079a0fe4023839d0016119c29880170402109431c85ed0092102c31081db030207fa005c003000e011c0eb82d7001e18b4047830b046e025c13b800b0afa1294010400f8006008c0038047073a0b6431781070aea0074005c3e510e1000e00783d507a2000c10489fc800712bc00783d507a2011c0eb8465006a14ac2a48015001618bc001831d15d5000e2578047001e0f441ea80350a9211940eb852b002a002c317855d073a0fb428e8003012e138c13b84a106420cbc17d809f0c59002e1ce81d708ca01dc039862d003a002c02187b8801701cc316807702de0e740eb803b02a6002c01c8043865e01fa01dc09d007500d6257800f07a2011c23281d7073a164416b851f0006025c01a862d06aa1aa201ac51f03ae11941ce859100060be417b8552803b01cc1ef400b811a0b6416e82f7026a002c264806f165a010a007c4af008e075c100800f0c5a01b431781ed006d003e02380e7073a075c23280730c5e00741ec857f0b021644263800f062a00945734017808e075c232803502a2148c28e84450a520ed41e884a3002d012612d81c2808f108c257863500560fc2000c05d0001000e00187768077000c0f740398006179a01bc171000100d600181468067032c0004029819e0002011c07d0001008600181f0802f000c105401580060832007c003041d001e0318000800b030400040038436000639b807501620004001801d1341000e00c808701e500060018081039e00140438001000e29fc0e2802b02ce00e45144007800a2ab4555831913d5001605880870132000c00c8001009200ec00e80070102029422481cf000a012400780c9002a023c185823700d62c340df8017137e067427e8a3a802f0e0c06a400f95ca003c1c1839501a9001e024803b003a022c016838115c9000e04c8003008a0b44003400d811e0c2a003c019000203fa001c0b10006028c01b852d00be0204223800707f1000e0438081001a10cc1688002801b07440588087001a008c034808107f202d42da83c1032606b41218257082a005a00ac0210c590036055807a800b0fec0194003800a0b540028003015e14b4006850902622a9c53e8037062e071404d841c801b000c29680af1546015c00a8035015a274c05482fb0cad00160518003815e00a4042805f089201e4055804702fe0014006825b011e005c06a80710006082405d801900aa2ab2023c2cf005302c4011c0af05aa02ac07d82c9004602a40148083008e02cc1fc83bb03f20bfc20f8ab1017625c2059cab3135e2abc242896e804702ac144802307f22abc05d896e805302a43cc80290f7902be05780b180a2017a057c05f00f205fc14e825b066a186a007c383001e0e62055c0ab12d202dc55140ab826202ec4b340a981921d6a024c0490c5d029e48d88fe814b1f2c47f409f87fe23fa04cc86111fd022605488fe810f1c3c47f4085830623fa040c32b11fd01fe1b488fe80fb11f447f407988e623fa03bc47111fd01961fa88fe80c711fc47f405f833223fa02cc35311fd0136257801880971c5c47f404987f603c2010c3fb004101161f884ab003100e6302866702a217c2018c06311fd009e5228959017628f2012c35711fd006639e801391fe006434080250caa007c30785950025006647f80190c7d009631f82d3017d004e47f85b703da029c01380250cc209fc1ac80990026092c239843906d20f94026402791fe07b4013866104fe06f4009402791fe0dcc1a980730cde18fc25c83f1008a060c34281bd08d20e7431f81ed014e187c0eb83b90bf2025420a80e70766138c0728574804b23fc1b9835300e619bc31f81030c3e12e41f8804503061a141dc85f9012a095c20a801d1589008622c8614803f23fc11380008033006405f400980b223fa000c709000218cc0008400800725444b480310636020a000c02111fe0fec00483590b32000c0008257004a0f0400f802712ea02dc5624027826200e44bb402591fe00041ac83fb0006095c03b80e105a60a3c0a1801f957e25cc05d8abc802f259454e80bb1535002647f83590322091c3e687cb08de127424d8447089205d400480250a7601dc1fd82570002009c00b8049003210540e9802f038a007a024c8ff051e0b4c070402784ae099406b8027005d00fe01e83db0cc900f61be83830cf500860018064801323fc042807700060fec0e581fb093a115c22581e10e161f2c0768017082a0fec0018707095a19842db861f0cde03e4313400191fe0024000803700ae00d40e581fb0936127422587cb0595002611388fe800723fc1138003007a066c12a88ff03ba090411381b30f0600fc00483fb03ee0c940108388807b002416382c50095002647f8003044e166447f81dd0482089c0d98783007e)) (q (ReplayFast.packedGroup 3 0x94004805b02ce009a002c00f011e00a4002830a801f000c224802500fd000e008808f002a00040398045012a000c030801f02ce001c02d803f0125000e0008007011e011404a801f002a0fec0098167000612bc496800e802b00ac0224011804a023c29a852d047d00061fd8000801f256c51f80bb148d000620a8001001e0e3412b8073004a00cc0028053002e05ca000c025000201fc028808f089208dc007825700e6013c0088127027e00b4573401182ba2b42000c00f082a01cc0008172801f105412b800f002a004417a8059000a014c46a80f5003a00cc00d401d959a2b3c1ae8a0c803703a42af84e90036) (ReplayFast.packedGroup 2 0xf804d00ce011405386370002011400c802b12d900060008019001624540018019000a012c079400581ce024400c846b03ae0e74257862f09c6008c0038104800724540eb806c8003136c0018031000200140354001801e0004012853500190006022801f00060004015808f012a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15456 : (runProg 6 (evenMask 217) (s15456,get4 s15456 0) p15456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15456 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6022,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,Z7297,Z1341,Z1341⟩,(R (R Z2740 u54 54) u61 61),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R u7 Z342 7),Z6254,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1734,(R Z7694 u111 111),Z1734,Z1734⟩,(R Z3118 u128 128),(R (R (R Z5182 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6522 u111 111),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z2161 u46 46) u58 58),Z3470,(R Z5516 u96 96)⟩,⟨⟨Z1023,Z6887,Z1023,Z1023⟩,Z2407,Z3792,(R Z5696 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z6080 u101 101),Z35,Z35⟩,⟨Z1401,Z7459,Z1401,Z1401⟩,Z2827,(R (R (R Z5102 u20 20) u84 84) u96 96)⟩,⟨⟨(R u76 Z470 76),Z6318,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1820,Z7739,Z1820,Z1820⟩,(R u64 Z3219 64),(R Z5350 u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z6602 u99 99),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2210,Z3566,(R (R Z5591 u96 96) u100 100)⟩,⟨⟨Z1105,Z6936,Z1105,Z1105⟩,(R u57 Z2518 57),Z3881,(R Z5773 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6136,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1533 126),(R (R Z7554 u101 101) u111 111),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2952 121),(R (R (R Z5127 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z584 76),(R Z6380 u101 101),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1931,Z7774,Z1931,Z1931⟩,Z3319,Z5421⟩,⟨⟨(R u1 Z823 1),(R Z6690 u111 111),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2256,Z3645,(R (R Z5631 u96 96) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z7058,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2602,(R Z4965 u127 127),(R Z5801 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z6200 u75 75),Z247,Z247⟩,⟨Z1612,(R Z7598 u99 99),Z1612,Z1612⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z5156 u20 20) u84 84) u127 127)⟩,⟨⟨Z609,(R Z6446 u119 119),Z609,Z609⟩,⟨(R u121 Z2112 121),(R (R Z7821 u99 99) u101 101),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3386,Z5459⟩,⟨⟨Z909,Z6829,Z909,Z909⟩,(R (R Z2318 u46 46) u61 61),Z3729,(R Z5663 u100 100)⟩,⟨⟨(R u121 Z1271 121),(R Z7223 u75 75),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2664 u99 99) u119 119),(R Z5046 u127 127),(R Z5852 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6040,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1358,Z7322,Z1358,Z1358⟩,(R Z2770 u101 101),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z6268 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1755,(R Z7698 u99 99),Z1755,Z1755⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z5191 u20 20) u84 84) u127 127)⟩,⟨⟨Z683,Z6538,Z683,Z683⟩,Z2183,Z3498,(R Z5558 u127 127)⟩,⟨⟨Z1058,Z6891,Z1058,Z1058⟩,(R Z2426 u39 39),Z3823,(R Z5724 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6094,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z7524 u99 99),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R Z2849 u39 39),(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100)⟩,⟨⟨(R u76 Z479 76),(R Z6338 u111 111),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1827,Z7746,Z1827,Z1827⟩,(R u64 (R u62 Z3265 62) 64),Z5382⟩,⟨⟨(R u7 Z723 7),(R Z6626 u119 119),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2239 u75 75) u99 99),Z3572,(R Z5599 u96 96)⟩,⟨⟨Z1118,Z6961,Z1118,Z1118⟩,(R u121 Z2542 121),(R (R Z4905 u20 20) u84 84),(R Z5782 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6166 u119 119),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1545 126),Z7568,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2956 121),(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z588 76),(R Z6398 u119 119),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u104 Z1963 104),(R Z7780 u99 99),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3351,Z5425⟩,⟨⟨(R u65 Z849 65),(R (R Z6708 u111 111) u119 119),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2271,Z3653,(R Z5635 u96 96)⟩,⟨⟨(R Z1205 u20 20),Z7072,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2611,(R Z4984 u96 96),(R Z5822 u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6218 u75 75),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1623,(R Z7604 u119 119),Z1623,Z1623⟩,(R u57 Z3032 57),(R (R Z5161 u20 20) u84 84)⟩,⟨⟨Z631,Z6460,Z631,Z631⟩,⟨(R u121 Z2121 121),(R (R Z7829 u99 99) u119 119),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422,Z5481⟩,⟨⟨(R Z913 u84 84),(R Z6841 u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2346 u101 101),Z3739,(R Z5670 u100 100)⟩,⟨⟨(R u121 Z1279 121),(R Z7249 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2672,(R (R Z5057 u20 20) u84 84),Z5954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6052,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1372,Z7415,Z1372,Z1372⟩,(R u126 Z2807 126),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),Z6286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1760 u100 100),(R Z7705 u99 99),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z3199 126),Z5320⟩,⟨⟨Z693,Z6562,Z693,Z693⟩,Z2188,Z3519,Z5570⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6897,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u64 Z2464 64),Z3835,(R Z5742 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6106,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7535,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u104 Z2916 104),(R (R (R Z5119 u20 20) u84 84) u96 96)⟩,⟨⟨Z483,Z6352,Z483,Z483⟩,⟨Z1834,(R (R Z7753 u99 99) u119 119),Z1834,Z1834⟩,(R u64 (R u62 Z3275 62) 64),(R Z5396 u127 127)⟩,⟨⟨Z774,(R (R Z6642 u99 99) u111 111),Z774,Z774⟩,Z2243,Z3593,(R (R Z5607 u96 96) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7000 u119 119),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2576,(R (R Z4914 u20 20) u84 84),(R Z5788 u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6174 u75 75),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1557,Z7589,Z1557,Z1557⟩,(R u121 Z2960 121),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u76 Z592 76),Z6410,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z7792,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3357,(R Z5434 u96 96)⟩,⟨⟨Z882,(R Z6754 u75 75),Z882,Z882⟩,(R u76 Z2278 76),Z3707,(R (R Z5642 u96 96) u127 127)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z7097,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,Z2620,Z5012,Z5832⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z6232 u75 75) u119 119),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1694 65),(R Z7614 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z3047 121),(R (R Z5165 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6478,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u121 Z2128 121),(R (R Z7842 u101 101) u119 119),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428,(R Z5498 u127 127)⟩,⟨⟨(R Z938 u20 20),(R Z6847 u119 119),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u126 Z2384 126),Z3756,(R Z5676 u100 100)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z7255 u75 75),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2693,(R (R Z5064 u20 20) u84 84),Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6068,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1393 u75 75),(R Z7450 u111 111),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u126 Z2815 126),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z459,Z6302,Z459,Z459⟩,⟨(R Z1787 u39 39),Z7733,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 Z3207 126),(R Z5342 u96 96)⟩,⟨⟨(R u7 Z707 7),Z6586,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2196,Z3546,(R Z5580 u127 127)⟩,⟨⟨Z1077,Z6922,Z1077,Z1077⟩,(R (R Z2503 u111 111) u128 128),Z3861,Z5758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6122,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1496,(R Z7548 u99 99),Z1496,Z1496⟩,(R u57 Z2946 57),(R (R (R Z5123 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z515 u12 12),Z6366,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1893 u39 39),(R Z7766 u111 111),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u64 (R u62 Z3279 62) 64),(R Z5407 u127 127)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z6652 u99 99) u119 119),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,Z2248,Z3620,(R Z5618 u96 96)⟩,⟨⟨(R u7 Z1143 7),(R Z7010 u101 101),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2585 u54 54) u58 58),(R Z4939 u96 96),(R Z5795 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6188 u75 75),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z7594 u111 111),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,(R u121 Z2964 121),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z6424 u99 99),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u57 Z2086 57),(R Z7799 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375,(R Z5440 u96 96)⟩,⟨⟨Z897,Z6804,Z897,Z897⟩,(R u76 Z2287 76),Z3713,(R Z5650 u96 96)⟩,⟨⟨(R u57 Z1242 57),(R Z7146 u101 101),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2637,Z5027,(R Z5842 u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6244,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1723,(R Z7630 u111 111),Z1723,Z1723⟩,Z3071,(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z653,Z6500,Z653,Z653⟩,Z2145,Z3446,(R Z5511 u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6853 u111 111),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u126 Z2393 126),Z3780,(R (R Z5686 u100 100) u127 127)⟩,⟨⟨Z1337,(R (R Z7262 u75 75) u111 111),Z1337,Z1337⟩,(R (R Z2715 u84 84) u100 100),(R (R (R Z5072 u20 20) u84 84) u127 127),Z5998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6026 u119 119),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1346,Z7299,Z1346,Z1346⟩,(R (R Z2744 u54 54) u61 61),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨Z387,Z6258,Z387,Z387⟩,⟨Z1743,Z7695,Z1743,Z1743⟩,(R Z3119 u128 128),(R (R Z5183 u20 20) u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6524 u111 111),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z2162 u46 46) u58 58),Z3471,(R Z5519 u96 96)⟩,⟨⟨Z1044,Z6888,Z1044,Z1044⟩,Z2413,Z3795,(R (R Z5707 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1407,(R Z7462 u101 101),Z1407,Z1407⟩,Z2830,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨Z472,(R Z6322 u99 99),Z472,Z472⟩,⟨Z1821,(R Z7741 u99 99),Z1821,Z1821⟩,(R u64 Z3220 64),(R (R Z5351 u96 96) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6614,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2236 u99 99) u111 111),Z3568,(R (R Z5592 u96 96) u100 100)⟩,⟨⟨Z1108,Z6938,Z1108,Z1108⟩,(R u121 Z2535 121),(R (R (R Z4139 u20 20) u84 84) u96 96),Z5777⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6138,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1535 126),(R Z7561 u111 111),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2953 121),(R (R (R Z5128 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z585 76),Z6386,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7775 u119 119),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3323,Z5422⟩,⟨⟨(R u65 Z840 65),Z6694,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2259,Z3647,(R Z5632 u96 96)⟩,⟨⟨Z1182,Z7060,Z1182,Z1182⟩,Z2607,(R Z4966 u96 96),(R Z5810 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z6202 u75 75),Z268,Z268⟩,⟨Z1614,Z7601,Z1614,Z1614⟩,Z3018,(R (R Z5157 u20 20) u84 84)⟩,⟨⟨Z620,(R Z6448 u119 119),Z620,Z620⟩,⟨(R u121 Z2115 121),(R (R (R Z7822 u99 99) u101 101) u119 119),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388,(R Z5472 u127 127)⟩,⟨⟨Z910,Z6837,Z910,Z910⟩,(R (R Z2320 u46 46) u61 61),Z3733,(R Z5665 u100 100)⟩,⟨⟨(R u121 Z1274 121),(R (R Z7224 u75 75) u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2665 u99 99) u119 119),Z5047,(R Z5856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6042,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1363,Z7344,Z1363,Z1363⟩,(R u126 Z2800 126),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u1 Z401 1),(R Z6272 u101 101),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1756,(R Z7699 u101 101),Z1756,Z1756⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5192 u20 20) u84 84) u127 127)⟩,⟨⟨Z684,(R Z6542 u99 99),Z684,Z684⟩,Z2185,Z3501,Z5561⟩,⟨⟨Z1067,Z6893,Z1067,Z1067⟩,(R Z2427 u39 39),Z3824,(R Z5737 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6098 u119 119),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,Z7529,Z1447,Z1447⟩,(R Z2850 u39 39),(R (R (R Z5116 u20 20) u84 84) u96 96)⟩,⟨⟨(R u76 Z480 76),Z6342,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1828,(R Z7750 u99 99),Z1828,Z1828⟩,(R u64 (R u62 Z3266 62) 64),Z5383⟩,⟨⟨(R u7 Z725 7),(R Z6628 u119 119),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z2240 u75 75) u99 99) u111 111),Z3574,(R Z5601 u96 96)⟩,⟨⟨Z1127,(R Z6965 u101 101),Z1127,Z1127⟩,(R u121 Z2544 121),(R (R (R Z4909 u20 20) u84 84) u100 100),Z5783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6168 u119 119),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1546 126),Z7578,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2957 121),(R (R (R Z5136 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z589 76),(R Z6400 u119 119),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u104 Z1966 104),(R (R Z7781 u99 99) u119 119),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3352,Z5426⟩,⟨⟨(R u65 Z856 65),Z6713,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u76 Z2272 76),Z3661,(R Z5636 u96 96)⟩,⟨⟨(R Z1207 u20 20),Z7074,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2612,(R Z4989 u96 96),Z5828⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z6222 u75 75) u111 111),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u1 Z1663 1),(R Z7605 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3033 57),(R (R Z5162 u20 20) u84 84)⟩,⟨⟨Z635,Z6462,Z635,Z635⟩,⟨(R u121 Z2123 121),(R (R Z7830 u99 99) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3424,(R Z5487 u127 127)⟩,⟨⟨(R Z914 u84 84),Z6844,(R Z914 u84 84),(R Z914 u84 84)⟩,(R u126 Z2377 126),Z3741,(R (R Z5671 u100 100) u127 127)⟩,⟨⟨(R u121 Z1280 121),(R (R Z7250 u75 75) u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2678,(R (R Z5058 u20 20) u84 84),Z5958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6060,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1374,(R Z7437 u99 99),Z1374,Z1374⟩,(R u126 Z2809 126),(R (R (R Z5089 u20 20) u84 84) u96 96)⟩,⟨⟨(R u65 Z422 65),(R Z6292 u119 119),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1762 u100 100),Z7708,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z3204 126),(R Z5327 u96 96)⟩,⟨⟨Z695,Z6570,Z695,Z695⟩,Z2189,Z3521,(R Z5571 u127 127)⟩,⟨⟨(R Z1074 u69 69),(R Z6898 u111 111),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u104 Z2491 104),Z3837,(R Z5752 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6110,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1481,(R Z7539 u99 99),Z1481,Z1481⟩,(R u104 Z2923 104),(R (R (R Z5120 u20 20) u84 84) u96 96)⟩,⟨⟨Z484,Z6354,Z484,Z484⟩,⟨Z1842,(R Z7757 u101 101),Z1842,Z1842⟩,(R u64 (R u62 Z3276 62) 64),Z5397⟩,⟨⟨(R Z779 u12 12),(R (R Z6644 u99 99) u111 111),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2244,Z3595,(R Z5610 u96 96)⟩,⟨⟨(R u7 Z1137 7),Z7001,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4915 u20 20) u84 84),Z5789⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6178 u75 75),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1560,(R Z7590 u99 99),Z1560,Z1560⟩,(R u121 Z2961 121),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z6412,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u104 Z2070 104),(R Z7793 u119 119),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3359,(R Z5436 u96 96)⟩,⟨⟨Z884,(R Z6755 u75 75),Z884,Z884⟩,Z2280,Z3708,(R Z5645 u96 96)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z7130 u99 99),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,Z2623,Z5016,(R Z5836 u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6234,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1695 65),(R (R Z7615 u99 99) u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z3048 121),(R (R (R Z5171 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z6484 u111 111),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z2131,(R (R Z7852 u111 111) u119 119),Z2131,Z2131⟩,Z3430,(R Z5502 u127 127)⟩,⟨⟨(R Z940 u20 20),Z6848,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u126 Z2386 126),Z3763,(R Z5678 u100 100)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z7257 u75 75),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2694,(R (R Z5066 u20 20) u84 84),Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6070,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,Z7451,Z1394,Z1394⟩,(R u126 Z2816 126),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R Z462 u12 12),Z6308,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1788 u39 39),(R Z7734 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u126 Z3208 126),(R Z5344 u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6592 u111 111),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2198,Z3547,(R Z5583 u127 127)⟩,⟨⟨Z1079,Z6924,Z1079,Z1079⟩,Z2507,Z3866,Z5759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6130,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1497,(R (R Z7549 u99 99) u111 111),Z1497,Z1497⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5124 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z517 u12 12),Z6370,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1894 u39 39),(R Z7768 u119 119),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u64 (R u62 Z3280 62) 64),(R Z5417 u127 127)⟩,⟨⟨Z811,(R (R Z6664 u101 101) u111 111),Z811,Z811⟩,Z2250,Z3633,(R Z5620 u96 96)⟩,⟨⟨(R u7 Z1145 7),Z7012,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2589,Z4945,Z5798⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6190 u75 75),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z7595,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z6428 u101 101),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R u57 Z2089 57),(R (R Z7802 u99 99) u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382,(R (R Z5453 u100 100) u127 127)⟩,⟨⟨Z899,(R Z6805 u119 119),Z899,Z899⟩,(R Z2289 u100 100),Z3715,(R (R Z5651 u96 96) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z7217 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2660 u99 99) u119 119),Z5040,(R Z5846 u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6246,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1724,(R (R Z7631 u111 111) u119 119),Z1724,Z1724⟩,Z3105,(R (R (R Z5177 u20 20) u84 84) u127 127)⟩,⟨⟨Z654,Z6502,Z654,Z654⟩,Z2151,Z3454,(R Z5512 u96 96)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6855 u119 119),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u126 Z2394 126),Z3782,(R Z5689 u100 100)⟩,⟨⟨Z1338,(R Z7263 u75 75),Z1338,Z1338⟩,(R (R Z2718 u84 84) u100 100),(R (R Z5073 u20 20) u84 84),(R Z6002 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6030,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1347,(R Z7300 u99 99),Z1347,Z1347⟩,(R (R Z2766 u101 101) u119 119),(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R u1 Z389 1),Z6260,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1744,(R Z7696 u119 119),Z1744,Z1744⟩,(R Z3120 u128 128),(R (R (R Z5186 u20 20) u84 84) u127 127)⟩,⟨⟨Z679,(R Z6532 u119 119),Z679,Z679⟩,Z2177,Z3472,(R (R Z5531 u100 100) u127 127)⟩,⟨⟨Z1046,Z6889,Z1046,Z1046⟩,Z2417,Z3806,Z5712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6090 u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z1430 76),(R Z7470 u99 99),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2836,(R (R Z5108 u20 20) u84 84)⟩,⟨⟨Z473,(R Z6328 u101 101),Z473,Z473⟩,⟨Z1822,Z7744,Z1822,Z1822⟩,(R u64 Z3221 64),Z5368⟩,⟨⟨(R u7 Z720 7),(R Z6618 u111 111),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z2237 u75 75) u99 99) u111 111),Z3569,(R (R Z5596 u96 96) u100 100)⟩,⟨⟨Z1109,(R Z6939 u99 99),Z1109,Z1109⟩,(R u121 Z2538 121),(R (R (R Z4187 u20 20) u84 84) u127 127),Z5779⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6146 u101 101),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1536 126),Z7562,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2954 121),(R (R (R Z5131 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z586 76),(R Z6390 u111 111),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u104 Z1961 104),(R Z7778 u99 99),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3326,Z5423⟩,⟨⟨(R u65 Z843 65),(R Z6704 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2265 u12 12),Z3649,(R Z5633 u96 96)⟩,⟨⟨Z1197,(R Z7061 u99 99),Z1197,Z1197⟩,Z2608,(R Z4978 u127 127),(R Z5816 u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z6206 u75 75) u99 99),Z269,Z269⟩,⟨(R u64 Z1615 64),(R Z7602 u111 111),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u57 Z3029 57),(R (R Z5158 u20 20) u84 84)⟩,⟨⟨Z623,Z6452,Z623,Z623⟩,⟨(R u121 Z2117 121),(R (R Z7827 u99 99) u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3412,Z5474⟩,⟨⟨(R Z911 u84 84),Z6839,(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z2342 u101 101) u111 111),Z3737,(R Z5667 u100 100)⟩,⟨⟨(R u121 Z1276 121),(R (R Z7241 u75 75) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2666,(R Z5050 u127 127),(R Z5868 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6046,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1364,Z7366,Z1364,Z1364⟩,(R u126 Z2803 126),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R u1 Z402 1),Z6278,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1758,Z7701,Z1758,Z1758⟩,(R u126 (R u121 Z3157 121) 126),(R Z5245 u96 96)⟩,⟨⟨Z689,Z6554,Z689,Z689⟩,Z2186,Z3505,Z5562⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6894 u99 99),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2454,Z3830,Z5738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6100 u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1461,(R Z7530 u119 119),Z1461,Z1461⟩,Z2878,(R (R (R Z5117 u20 20) u84 84) u96 96)⟩,⟨⟨(R u76 Z481 76),(R Z6348 u119 119),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1832,(R (R Z7751 u99 99) u111 111),Z1832,Z1832⟩,(R u64 (R u62 Z3267 62) 64),(R Z5389 u127 127)⟩,⟨⟨Z758,(R (R Z6632 u99 99) u101 101),Z758,Z758⟩,(R (R (R Z2241 u75 75) u99 99) u111 111),Z3579,(R Z5602 u96 96)⟩,⟨⟨Z1128,(R Z6994 u99 99),Z1128,Z1128⟩,(R u121 Z2551 121),(R (R Z4910 u20 20) u84 84),(R Z5785 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z6170 u75 75),Z141,Z141⟩,⟨Z1553,Z7580,Z1553,Z1553⟩,(R u121 Z2958 121),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127)⟩,⟨⟨(R u76 Z590 76),Z6404,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1975 u101 101),(R Z7783 u101 101),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3353,(R (R Z5431 u96 96) u100 100)⟩,⟨⟨Z859,Z6739,Z859,Z859⟩,Z2274,Z3663,(R (R Z5637 u96 96) u127 127)⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z7075 u99 99),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,Z2613,(R (R Z4990 u96 96) u127 127),Z5829⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z6224 u75 75) u111 111),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u1 Z1666 1),(R Z7609 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3034 57),(R (R Z5163 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z6468 u99 99),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u121 Z2125 121),(R (R (R Z7831 u99 99) u111 111) u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3425,Z5489⟩,⟨⟨(R Z916 u84 84),(R Z6845 u111 111),(R Z916 u84 84),(R Z916 u84 84)⟩,(R u126 Z2380 126),Z3750,(R Z5672 u100 100)⟩,⟨⟨Z1288,(R Z7253 u75 75),Z1288,Z1288⟩,Z2680,(R (R (R Z5060 u20 20) u84 84) u96 96),(R Z5962 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1390 u75 75),Z7445,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u126 Z2812 126),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u65 Z431 65),Z6294,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1764 u100 100),(R Z7714 u99 99),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z3205 126),Z5333⟩,⟨⟨Z702,(R Z6576 u99 99),Z702,Z702⟩,Z2193,Z3522,(R Z5576 u127 127)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6899,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u104 Z2495 104),Z3840,Z5754⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6114,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1487,(R Z7540 u101 101),Z1487,Z1487⟩,(R (R Z2926 u119 119) u128 128),(R (R (R Z5121 u20 20) u84 84) u96 96)⟩,⟨⟨Z491,Z6358,Z491,Z491⟩,⟨Z1876,Z7764,Z1876,Z1876⟩,(R u64 (R u62 Z3277 62) 64),Z5400⟩,⟨⟨(R Z780 u12 12),(R Z6646 u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2245,Z3596,(R Z5615 u96 96)⟩,⟨⟨(R u7 Z1139 7),Z7005,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4919 u20 20) u84 84),Z5792⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6182 u75 75),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1566,(R Z7591 u101 101),Z1566,Z1566⟩,(R u121 Z2962 121),(R (R (R Z5147 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z6416,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z7794 u111 111),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3372,(R Z5437 u96 96)⟩,⟨⟨(R Z887 u20 20),Z6783,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u76 Z2281 76),Z3710,(R (R Z5646 u96 96) u127 127)⟩,⟨⟨Z1235,Z7135,Z1235,Z1235⟩,Z2632,(R Z5020 u127 127),(R Z5837 u127 127)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z6238,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z7621 u101 101),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R u121 Z3059 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z6490 u119 119),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2136,Z3443,(R Z5505 u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z6849 u99 99),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u126 Z2390 126),Z3775,(R (R Z5679 u100 100) u127 127)⟩,⟨⟨Z1320,(R (R Z7258 u75 75) u99 99),Z1320,Z1320⟩,Z2697,(R (R Z5068 u20 20) u84 84),Z5990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6074 u99 99),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1395,Z7453,Z1395,Z1395⟩,(R u126 Z2818 126),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u76 Z467 76),Z6310,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1790 u39 39),Z7737,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u126 Z3209 126),(R Z5345 u96 96)⟩,⟨⟨(R u7 Z713 7),Z6596,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2202,Z3563,(R (R Z5588 u96 96) u100 100)⟩,⟨⟨Z1088,(R Z6925 u99 99),Z1088,Z1088⟩,(R u57 Z2509 57),Z3868,Z5770⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1498,(R Z7550 u99 99),Z1498,Z1498⟩,(R u121 Z2949 121),(R (R (R Z5125 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z518 u12 12),(R Z6374 u99 99),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1897 u39 39),(R Z7769 u99 99),(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3317,(R Z5418 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z6666 u101 101),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2253,Z3642,(R (R Z5624 u96 96) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z7018 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2598,Z4952,Z5799⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6194 u75 75),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z7596 u119 119),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z599,Z6434,Z599,Z599⟩,⟨(R u57 Z2091 57),(R Z7815 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3384,Z5455⟩,⟨⟨Z907,Z6808,Z907,Z907⟩,Z2310,Z3718,(R (R Z5652 u96 96) u127 127)⟩,⟨⟨(R u121 Z1268 121),(R Z7219 u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2662 u99 99) u119 119),(R Z5041 u127 127),(R Z5849 u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6248,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1726,Z7689,Z1726,Z1726⟩,Z3106,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨Z657,(R Z6508 u99 99),Z657,Z657⟩,(R (R Z2157 u46 46) u58 58),Z3456,(R Z5514 u96 96)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6884 u75 75),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2402,Z3783,(R Z5691 u100 100)⟩,⟨⟨Z1339,(R (R Z7276 u75 75) u99 99),Z1339,Z1339⟩,Z2719,(R (R (R Z5075 u20 20) u84 84) u96 96),Z6014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6034 u75 75),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1349,Z7303,Z1349,Z1349⟩,(R (R Z2769 u101 101) u119 119),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R u1 Z392 1),Z6262,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1746,Z7697,Z1746,Z1746⟩,(R Z3123 u128 128),(R (R (R Z5189 u20 20) u84 84) u127 127)⟩,⟨⟨Z680,Z6534,Z680,Z680⟩,Z2180,Z3489,(R Z5550 u127 127)⟩,⟨⟨Z1049,Z6890,Z1049,Z1049⟩,(R Z2425 u39 39),Z3818,Z5715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6092 u111 111),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z1436 76),Z7491,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2838,(R (R (R Z5114 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z478 76),Z6334,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1826,(R Z7745 u111 111),Z1826,Z1826⟩,Z3231,Z5375⟩,⟨⟨(R u7 Z722 7),Z6622,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z2238 u75 75) u111 111),Z3570,(R (R (R Z5597 u96 96) u100 100) u127 127)⟩,⟨⟨Z1114,Z6942,Z1114,Z1114⟩,(R u121 Z2541 121),(R (R Z4904 u20 20) u84 84),Z5780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1544 126),(R Z7563 u119 119),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2955 121),(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z587 76),Z6394,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u104 Z1962 104),(R (R Z7779 u99 99) u111 111),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3339,Z5424⟩,⟨⟨(R u65 Z845 65),(R (R Z6706 u111 111) u119 119),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2267 u12 12),Z3651,(R Z5634 u96 96)⟩,⟨⟨(R Z1203 u20 20),Z7064,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2610,(R (R Z4979 u96 96) u100 100),Z5821⟩⟩,⟨⟨⟨Z270,(R (R Z6212 u75 75) u101 101),Z270,Z270⟩,⟨(R u64 Z1616 64),Z7603,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u57 Z3031 57),(R (R Z5159 u20 20) u84 84)⟩,⟨⟨Z625,Z6454,Z625,Z625⟩,⟨(R u121 Z2119 121),(R Z7828 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413,(R Z5480 u127 127)⟩,⟨⟨(R Z912 u84 84),Z6840,(R Z912 u84 84),(R Z912 u84 84)⟩,(R (R Z2345 u101 101) u111 111),Z3738,(R Z5668 u100 100)⟩,⟨⟨(R u121 Z1277 121),(R (R Z7245 u75 75) u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2669,(R Z5056 u127 127),(R Z5872 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6050,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1365,Z7413,Z1365,Z1365⟩,(R u126 Z2806 126),(R (R (R Z5087 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z6284 u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1759 u100 100),(R Z7702 u111 111),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 Z3197 126),(R (R Z5246 u96 96) u127 127)⟩,⟨⟨Z692,(R Z6558 u111 111),Z692,Z692⟩,Z2187,Z3517,(R Z5565 u127 127)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6895 u101 101),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2461,Z3833,Z5741⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6102 u75 75),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7531,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u64 Z2887 64),(R (R (R Z5118 u20 20) u84 84) u96 96)⟩,⟨⟨(R u76 Z482 76),Z6350,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1833,(R Z7752 u99 99),Z1833,Z1833⟩,(R u64 (R u62 Z3268 62) 64),Z5390⟩,⟨⟨Z761,(R Z6638 u99 99),Z761,Z761⟩,Z2242,Z3589,(R Z5606 u96 96)⟩,⟨⟨(R u7 Z1132 7),Z6999,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2560,(R (R Z4912 u20 20) u84 84),(R Z5787 u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6172 u75 75),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1554,Z7588,Z1554,Z1554⟩,(R u121 Z2959 121),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R u76 Z591 76),Z6408,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z7791 u111 111),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3355,(R Z5433 u96 96)⟩,⟨⟨Z864,(R Z6751 u75 75),Z864,Z864⟩,(R u76 Z2275 76),Z3675,(R Z5638 u96 96)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z7078,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,Z2619,(R Z4992 u100 100),(R Z5831 u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6226 u75 75),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1672 1),(R (R Z7612 u99 99) u101 101),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3046 121),(R (R (R Z5164 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z6472 u101 101),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u121 Z2126 121),(R (R Z7832 u99 99) u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427,(R Z5493 u127 127)⟩,⟨⟨Z932,Z6846,Z932,Z932⟩,(R u126 Z2382 126),Z3754,(R Z5675 u100 100)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R (R Z7254 u75 75) u111 111),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2690 u20 20),(R (R Z5063 u20 20) u84 84),Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6066,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1391 u75 75),(R Z7446 u99 99),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u126 Z2813 126),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨Z440,Z6298,Z440,Z440⟩,⟨Z1773,(R (R Z7715 u99 99) u111 111),Z1773,Z1773⟩,(R u126 Z3206 126),(R (R Z5340 u96 96) u100 100)⟩,⟨⟨Z704,(R Z6580 u101 101),Z704,Z704⟩,Z2194,Z3545,Z5577⟩,⟨⟨Z1076,(R Z6900 u119 119),Z1076,Z1076⟩,(R u104 Z2498 104),Z3854,Z5757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6118,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1495,Z7542,Z1495,Z1495⟩,(R u57 Z2945 57),(R (R (R Z5122 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z514 u12 12),Z6362,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1879,(R Z7765 u119 119),Z1879,Z1879⟩,(R u64 (R u62 Z3278 62) 64),(R Z5402 u127 127)⟩,⟨⟨(R u76 Z797 76),(R (R Z6650 u99 99) u119 119),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2247,Z3613,(R (R Z5616 u96 96) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R Z7009 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2584 u58 58),(R (R (R Z4920 u20 20) u84 84) u127 127),Z5794⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z6186 u75 75),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z7593,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u121 Z2963 121),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z6422 u99 99),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z2083,(R Z7796 u119 119),Z2083,Z2083⟩,Z3373,(R Z5438 u96 96)⟩,⟨⟨Z895,(R Z6803 u111 111),Z895,Z895⟩,(R u76 Z2284 76),Z3712,(R (R Z5649 u96 96) u127 127)⟩,⟨⟨(R u57 Z1239 57),(R Z7138 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2635,Z5022,Z5838⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6242,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,(R (R Z7622 u101 101) u119 119),Z1712,Z1712⟩,(R u121 Z3060 121),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨Z652,(R Z6492 u119 119),Z652,Z652⟩,Z2140,Z3445,(R (R Z5509 u96 96) u100 100)⟩,⟨⟨Z943,Z6852,Z943,Z943⟩,(R u126 Z2391 126),Z3776,(R Z5682 u100 100)⟩,⟨⟨Z1336,(R Z7261 u75 75),Z1336,Z1336⟩,Z2703,(R (R Z5071 u20 20) u84 84),Z5992⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6078 u101 101),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1398,(R Z7454 u99 99),Z1398,Z1398⟩,Z2826,(R (R (R Z5101 u20 20) u84 84) u127 127)⟩,⟨⟨(R u76 Z469 76),Z6314,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1791 u39 39),(R Z7738 u111 111),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R u126 Z3210 126) u128 128),(R Z5349 u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z6600 u119 119),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2207,Z3564,(R (R Z5589 u96 96) u100 100)⟩,⟨⟨Z1103,Z6928,Z1103,Z1103⟩,(R u57 Z2512 57),Z3875,Z5772⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6134,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1499,(R (R Z7551 u99 99) u119 119),Z1499,Z1499⟩,(R u121 Z2951 121),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127)⟩,⟨⟨(R u76 Z583 76),(R Z6378 u101 101),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1924,Z7772,Z1924,Z1924⟩,Z3318,(R Z5419 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z6672 u101 101) u119 119),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2254,Z3644,(R Z5625 u96 96)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7019 u99 99) u111 111),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2599,(R Z4953 u96 96),Z5800⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6198 u75 75),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1611,Z7597,Z1611,Z1611⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨Z606,(R Z6440 u111 111),Z606,Z606⟩,⟨(R u57 Z2095 57),(R Z7817 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385,Z5458⟩,⟨⟨Z908,Z6809,Z908,Z908⟩,(R (R Z2316 u46 46) u61 61),Z3725,(R Z5658 u100 100)⟩,⟨⟨(R u121 Z1270 121),(R (R Z7220 u75 75) u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2663 u99 99),Z5042,(R Z5851 u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6252,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1729,(R Z7690 u99 99),Z1729,Z1729⟩,Z3117,(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z663,(R Z6512 u101 101),Z663,Z663⟩,(R (R Z2159 u46 46) u58 58),Z3458,(R Z5515 u96 96)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6886,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2404,Z3786,(R (R Z5692 u100 100) u127 127)⟩,⟨⟨Z1340,(R (R (R Z7277 u75 75) u99 99) u119 119),Z1340,Z1340⟩,Z2735,(R (R (R Z5076 u20 20) u84 84) u100 100),(R Z6018 u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15456 ok15456)
