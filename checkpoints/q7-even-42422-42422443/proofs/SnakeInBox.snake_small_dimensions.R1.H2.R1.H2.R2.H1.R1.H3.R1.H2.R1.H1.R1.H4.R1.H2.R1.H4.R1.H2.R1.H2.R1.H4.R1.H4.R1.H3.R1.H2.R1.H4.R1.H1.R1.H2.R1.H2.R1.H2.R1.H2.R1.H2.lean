import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s15355 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 630578720528236552) (lf 155653) (lf 155653)) (lf 1053944579064422562) (lf 9224371956933029609626) (lf 100066497314856)) (node (node (lf 112710479126669) (lf 738671706776043540) (lf 112710479126669) (lf 112710479126669)) (lf 101716973625493) (lf 16175194347) (lf 1116976278524985368)) (node (node (lf 12282159239) (lf 91265371176998) (lf 12282159239) (lf 12282159239)) (lf 94905178124558541550665754) (lf 136905708437688) (lf 1116992771199516712)) (node (lf 1269911) (lf 729097) (lf 3309867) (lf 891817738707189768))) (node (node (node (lf 4630683653) (lf 747672308961034248) (lf 4630683653) (lf 4630683653)) (lf 8781505959233624260750) (lf 1585337443753328672) (lf 117658683621420)) (node (node (lf 7600842263877932630150) (lf 81370840268820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 101717107859607) (lf 16577896691) (lf 963882480644571160)) (node (node (lf 101715094446217) (lf 97862440943666) (lf 101715094446217) (lf 101715094446217)) (lf 35738221912093) (lf 2105565) (lf 112162266054700)) (node (lf 10805780625) (lf 13758980237) (lf 3244363) (lf 105013293056020))) (node (node (node (lf 11208417415) (lf 891787497708224520) (lf 11208417415) (lf 11208417415)) (lf 133602945179827) (lf 7047258181) (lf 16107815075)) (node (node (lf 12013756563) (lf 765702102512386084) (lf 12013756563) (lf 12013756563)) (lf 31339772715033) (lf 2040053) (lf 963856087935975452)) (node (node (lf 12550627475) (lf 1098979471933505592) (lf 12550627475) (lf 12550627475)) (lf 17248559289) (lf 9445859000902036996286) (lf 136353267253292)) (node (lf 98967120789636) (lf 14832787605) (lf 3342709) (lf 105014769811498))) (node (node (node (lf 9597722763) (lf 747674508521160716) (lf 9597722763) (lf 9597722763)) (lf 33538930286629) (lf 7181262891) (lf 13691387948)) (node (node (lf 12147957909) (lf 891802890871013412) (lf 12147957909) (lf 12147957909)) (lf 106115288719513) (lf 16577880247) (lf 102258474057768)) (node (lf 121506840682645) (lf 581701) (lf 3326221) (lf 131955087114304)) (node (lf 31338833174565) (lf 8120901719) (lf 13691543696) (lf 120959097602116)))) (node (node (node (node (lf 1204357) (lf 666607518621007880) (lf 1204357) (lf 1204357)) (lf 33538124898341) (lf 1810651) (lf 13691543592)) (node (node (lf 918820095555379338) (lf 9002749779680795328532) (lf 918820095555379338) (lf 918820095555379338)) (lf 828761849185206420) (lf 16040943823) (lf 112160386940952)) (node (node (lf 1253401) (lf 801734196187250730) (lf 1253401) (lf 1253401)) (lf 855786745484361882) (lf 8255135803) (lf 16107814952)) (node (lf 1237135) (lf 1486246156182241290) (lf 3359035) (lf 860268902083624972))) (node (node (node (lf 11074084997) (lf 765686710423339016) (lf 11074084997) (lf 11074084997)) (lf 16174817425) (lf 1892581) (lf 112161864310830)) (node (node (lf 10805715085) (lf 81370840498196) (lf 10805715085) (lf 10805715085)) (lf 7010591510958326464662) (lf 16577880275) (lf 1080981568514342936)) (node (node (lf 828750302635278484) (lf 97863514914866) (lf 828750302635278484) (lf 828750302635278484)) (lf 516151) (lf 2105595) (lf 1116992771199516716)) (node (lf 319523) (lf 999912930287337614) (lf 3359063) (lf 860288694903832612))) (node (node (node (lf 2751668233) (lf 891787499989942280) (lf 2751668233) (lf 2751668233)) (lf 8929061900174174208146) (lf 6778560549) (lf 810731505474502680)) (node (node (lf 1220629) (lf 801730899531415588) (lf 1220629) (lf 1220629)) (lf 35737953542169) (lf 2007269) (lf 7084360458003596869660)) (node (node (lf 14698373275) (lf 108858631045180) (lf 14698373275) (lf 14698373275)) (lf 680003) (lf 2105593) (lf 7084369478396991160372)) (node (lf 1026919682161262724) (lf 14765670548) (lf 3539321) (lf 1098983324385181746))) (node (node (node (lf 11476787339) (lf 765688909446594572) (lf 11476787339) (lf 11476787339)) (lf 64325255864357) (lf 1925291) (lf 112162669461562)) (node (node (lf 12147925125) (lf 891802893152731172) (lf 12147925125) (lf 12147925125)) (lf 136902151184565) (lf 9150697582724241866934) (lf 119852807585832)) (node (lf 8117288054694580748428) (lf 729159) (lf 3375385) (lf 131955758301270)) (node (lf 57728185999399) (lf 66526426882073) (lf 107212584583192) (lf 122608834773062)))) (node (node (node (node (lf 1204359) (lf 6789140484234552836104) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 14832738461) (lf 136352529055784)) (node (node (lf 9731956871) (lf 801722103438393364) (lf 9731956871) (lf 9731956871)) (lf 1098977826827436180) (lf 16040714415) (lf 7084360455804573614104)) (node (node (lf 84628054252196339615170568) (lf 93463052255274) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738222026805) (lf 2056379) (lf 136355548954664)) (node (lf 4362346525) (lf 129207314800843) (lf 3408193) (lf 860288693293219852))) (node (node (node (lf 738671712145571973) (lf 828737102253850632) (lf 738671712145571973) (lf 738671712145571973)) (lf 16107700368) (lf 1876131) (lf 112162669617210)) (node (node (lf 3422724115) (lf 6789149506826970382372) (lf 3422724115) (lf 3422724115)) (lf 9076653868811560468630) (lf 16309182643) (lf 810733698323644444)) (node (node (lf 1269787) (lf 101162049568824) (lf 1269787) (lf 1269787)) (lf 1564855) (lf 2056439) (lf 131954280759340)) (node (lf 1368227) (lf 12470512453668770955282) (lf 3318163) (lf 945860936114782244))) (node (node (node (lf 684626317392527492) (lf 6125057699778824273932) (lf 684626317392527492) (lf 684626317392527492)) (lf 31339638579237) (lf 7047274535) (lf 9664036904)) (node (node (lf 86321931657363) (lf 828752495953510436) (lf 86321931657363) (lf 86321931657363)) (lf 66524279119897) (lf 8121147479) (lf 9150422815860589019164)) (node (node (lf 51129237020685) (lf 134148203937852) (lf 51129237020685) (lf 51129237020685)) (lf 1459221259480481796) (lf 17249018049) (lf 1117004869854494772)) (node (lf 56628540203047) (lf 1761367) (lf 3383707) (lf 1098983324787834936))) (node (node (node (lf 13624500363) (lf 76970377838604) (lf 13624500363) (lf 13624500363)) (lf 64325524299797) (lf 16846250155) (lf 16107815056)) (node (node (lf 5838675991) (lf 765703200144965670) (lf 5838675991) (lf 5838675991)) (lf 1116998273120780468) (lf 66527500640313) (lf 864786790262095912)) (node (lf 990879889489035404) (lf 7047012361) (lf 3440927) (lf 131955758317654)) (node (lf 57727112224777) (lf 1794139) (lf 89620666974236) (lf 12818645080)))) (node (node (node (node (lf 7158066364012550996100) (lf 738665112659066888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11745452199) (lf 1827031) (lf 102265520603180)) (node (node (lf 13892706443) (lf 7305739396888977145876) (lf 13892706443) (lf 13892706443)) (lf 93696104730989123407757334) (lf 1990771) (lf 9150422813661565763608)) (node (node (lf 101715094462613) (lf 891806191687614506) (lf 101715094462613) (lf 101715094462613)) (lf 33539064504349) (lf 16846119099) (lf 864786790262095916)) (node (lf 532513) (lf 8634004080183119200394) (lf 3547567) (lf 105012756545548))) (node (node (node (lf 11208302727) (lf 9002839845076273135624) (lf 11208302727) (lf 11208302727)) (lf 92487031301390908245950482) (lf 1990891) (lf 113262583898176)) (node (node (lf 12013707411) (lf 747687705076613156) (lf 12013707411) (lf 12013707411)) (lf 66524279136309) (lf 16712114419) (lf 783712100156801052)) (node (node (lf 10537361555) (lf 101162049634360) (lf 10537361555) (lf 10537361555)) (lf 96718788228421268288241696) (lf 2023647) (lf 16107798572)) (node (lf 88253503491431971867082756) (lf 16309248211) (lf 3285391) (lf 1098983323445657636))) (node (node (node (lf 83572548509828) (lf 738667311682322444) (lf 83572548509828) (lf 83572548509828)) (lf 64325524299827) (lf 16577781927) (lf 16107307048)) (node (node (lf 12147925139) (lf 90164517371940) (lf 12147925139) (lf 12147925139)) (lf 66524279021593) (lf 16712130791) (lf 131955221037084)) (node (node (lf 86322065875085) (lf 6980042820) (lf 86322065875085) (lf 86322065875085)) (lf 963883583311200390) (lf 3293443) (lf 131955087032374)) (node (lf 1035927981531652258) (lf 999917328870719638) (lf 95668451541038) (lf 111063492804676))) (node (node (node (lf 112709673787531) (lf 990868890010189836) (lf 112709673787531) (lf 112709673787531)) (lf 134702591025331) (lf 1974501) (lf 819738698689347608)) (node (node (lf 12282175639) (lf 828753595465138214) (lf 12282175639) (lf 12282175639)) (lf 1531963) (lf 141303956283577) (lf 131953475354664)) (node (lf 1319067) (lf 7047159877) (lf 3260709) (lf 860277697908342792)) (node (lf 90068884532267570048622626) (lf 138003542139091) (lf 864780749122306076) (lf 6051162634893771505672))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 630578721601978376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1053937981793255562) (lf 1810525) (lf 102265520603176)) (node (node (lf 112710479093893) (lf 738671707312914452) (lf 112710479093893) (lf 112710479093893)) (lf 134702591025317) (lf 16175194343) (lf 810731499300421656)) (node (node (lf 14429642887) (lf 91266444918822) (lf 14429642887) (lf 14429642887)) (lf 94905178124558541550600218) (lf 140754200477880) (lf 131954280759336)) (node (lf 1269903) (lf 860169) (lf 3162419) (lf 122604674023432))) (node (node (node (lf 4630814725) (lf 747672310840082440) (lf 4630814725) (lf 4630814725)) (lf 12953444497) (lf 876645) (lf 119857706909740)) (node (node (lf 9731956877) (lf 1098959680723976212) (lf 9731956877) (lf 9731956877)) (lf 135802102669479) (lf 16846332147) (lf 131955086786584)) (node (node (lf 101715631349897) (lf 97863514685490) (lf 101715631349897) (lf 101715631349897)) (lf 33538661785629) (lf 2007261) (lf 131953475354668)) (node (lf 12953329817) (lf 14832738445) (lf 3293515) (lf 105013293121556))) (node (node (node (lf 13355901063) (lf 74772696825864) (lf 13355901063) (lf 13355901063)) (lf 6863008549520194945170) (lf 7047258149) (lf 16107815107)) (node (node (lf 14161240211) (lf 765702103586127908) (lf 14161240211) (lf 14161240211)) (lf 66524279136297) (lf 16712114357) (lf 131951864676380)) (node (node (lf 14698111123) (lf 108856349327420) (lf 14698111123) (lf 14698111123)) (lf 1153027620231119008) (lf 1056889) (lf 1117010363385823276)) (node (lf 125356406513826) (lf 16443400341) (lf 3252619) (lf 105015306387506))) (node (node (node (lf 10403029131) (lf 747674510937079820) (lf 10403029131) (lf 10403029131)) (lf 33538930286613) (lf 1958123) (lf 112161864155182)) (node (node (lf 99516339626117) (lf 90165859614756) (lf 99516339626117) (lf 99516339626117)) (lf 136902151184567) (lf 16577781975) (lf 105557411594280)) (node (lf 121506840682637) (lf 5973270597) (lf 3178773) (lf 131955221332032)) (node (lf 22542605918217) (lf 5973401625) (lf 13691805840) (lf 12818645060)))) (node (node (node (node (lf 1335429) (lf 6125057697579801018376) (lf 1335429) (lf 1335429)) (lf 24741897609229) (lf 14832853149) (lf 13825761320)) (node (node (lf 918820095354028164) (lf 747678906567671828) (lf 918820095354028164) (lf 918820095354028164)) (lf 1098979476296319140) (lf 16040943791) (lf 113259898568728)) (node (node (lf 31337759285257) (lf 828755794488393770) (lf 31337759285257) (lf 31337759285257)) (lf 1126004372998078634) (lf 2056435) (lf 131955757334568)) (node (lf 1564823) (lf 12175328519691862294538) (lf 3391803) (lf 860277698176778252))) (node (node (node (lf 10000375941) (lf 801715505026449416) (lf 10000375941) (lf 10000375941)) (lf 12886327440) (lf 1925349) (lf 131953073610798)) (node (node (lf 10805715081) (lf 1098959680724205588) (lf 10805715081) (lf 10805715081)) (lf 9076653869361651925158) (lf 16577880243) (lf 9150548914451132366872)) (node (node (lf 828746454143238280) (lf 1098976173398622258) (lf 828746454143238280) (lf 828746454143238280)) (lf 516143) (lf 2105591) (lf 131953878057004)) (node (lf 352291) (lf 1071978770998050958) (lf 3424599) (lf 105014366797860))) (node (node (node (lf 9740061028098481635332) (lf 74773770731528) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 8929061901273685835922) (lf 2007269) (lf 1116976280136253464)) (node (node (lf 29139004497941) (lf 801730900605157412) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023605) (lf 16443547829) (lf 6863008536317934354460)) (node (node (lf 8043618171440365453450) (lf 111057654333500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1630403) (lf 2105585) (lf 918834391621746740)) (node (lf 1368103) (lf 16376283284) (lf 3187075) (lf 105015709040696))) (node (node (node (lf 13624270987) (lf 828739301813977100) (lf 13624270987) (lf 13624270987)) (lf 64325255864341) (lf 16040943819) (lf 13826097296)) (node (node (lf 6641530511650192507012) (lf 90166933520420) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614280857) (lf 66528306077785) (lf 16106487848)) (node (lf 990879889489084564) (lf 860231) (lf 3424537) (lf 1117010369023246422)) (node (lf 57727112241161) (lf 991321) (lf 89620398571544) (lf 108864469794886)))) (node (node (node (node (lf 1335431) (lf 738665109706276872) (lf 1335431) (lf 1335431)) (lf 25841409253391) (lf 1810589) (lf 98966985670700)) (node (node (lf 11745239183) (lf 801722104512135188) (lf 11745239183) (lf 11745239183)) (lf 1098979476296204436) (lf 8855513644349823500462) (lf 7896017195049270280216)) (node (node (lf 84628054252200188107210760) (lf 93464394432554) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738222026797) (lf 16846315739) (lf 810743593928343596)) (node (lf 270365) (lf 120410416439435) (lf 3440961) (lf 105012756185100))) (node (node (node (lf 2617319431) (lf 828737102790721544) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 1925351) (lf 113262181244986)) (node (node (lf 5570207763) (lf 747687702123823140) (lf 5570207763) (lf 5570207763)) (lf 1515577) (lf 2007157) (lf 837755296490520604)) (node (node (lf 3959660571) (lf 1098979471933276216) (lf 3959660571) (lf 3959660571)) (lf 1564847) (lf 2056431) (lf 1116998268757737516)) (node (lf 1400995) (lf 14698602707) (lf 3490145) (lf 105014367027236))) (node (node (node (lf 79174032212100) (lf 6789140486433576091660) (lf 79174032212100) (lf 79174032212100)) (lf 64325255864371) (lf 16040911047) (lf 98965710602280)) (node (node (lf 10268876947) (lf 828752497295687716) (lf 10268876947) (lf 10268876947)) (lf 35737953443865) (lf 8121147447) (lf 1080969474154692636)) (node (node (lf 51131384569877) (lf 134148204068924) (lf 51131384569877) (lf 51131384569877)) (lf 1630279) (lf 17248952513) (lf 131955221233716)) (node (lf 100617059360903) (lf 12618104419557713690646) (lf 3441023) (lf 12818350140))) (node (node (node (lf 1155085) (lf 76971720015884) (lf 1155085) (lf 1155085)) (lf 64324987297813) (lf 15772246187) (lf 9150287705672744402968)) (node (node (lf 5838921751) (lf 765703203097755686) (lf 5838921751) (lf 5838921751)) (lf 1116994424628740248) (lf 113643749955258445950812216) (lf 819754091852234792)) (node (lf 270359) (lf 729157) (lf 3490079) (lf 136355549659256)) (node (lf 57728185999369) (lf 51133398278219) (lf 89620667007004) (lf 14966128728)))) (node (node (node (node (lf 1409392645) (lf 9002749773083725561864) (lf 1409392645) (lf 1409392645)) (lf 11745452175) (lf 1827023) (lf 105564055535660)) (node (node (lf 11745222791) (lf 828743702276407316) (lf 11745222791) (lf 11745222791)) (lf 101717107957927) (lf 7852679251) (lf 1080969473886257176)) (node (node (lf 101715094462601) (lf 828760191998033970) (lf 101715094462601) (lf 101715094462601)) (lf 33539064438813) (lf 2056437) (lf 819754091852234796)) (node (lf 10805813401) (lf 8634058123378647646346) (lf 3260741) (lf 1098983321835044876))) (node (node (node (lf 13355786375) (lf 74771354583048) (lf 13355786375) (lf 13355786375)) (lf 92487031319405306755432466) (lf 1925283) (lf 131954281570368)) (node (node (lf 14161191059) (lf 9002758795676143108132) (lf 14161191059) (lf 14161191059)) (lf 35737953558569) (lf 16712114419) (lf 810733698323677212)) (node (node (lf 10537361547) (lf 891813887195267128) (lf 10537361547) (lf 10537361547)) (lf 11806492703664705601568) (lf 2023615) (lf 136353133035564)) (node (lf 88255274378863047984037892) (lf 14698569875) (lf 3178869) (lf 105014501081126))) (node (node (node (lf 2885787659) (lf 6272640659568023879692) (lf 2885787659) (lf 2885787659)) (lf 29140480991253) (lf 15503777959) (lf 136349106503720)) (node (node (lf 99516339658901) (lf 90165859549220) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719541) (lf 16712130775) (lf 95660598984744)) (node (node (lf 121506572230805) (lf 134148204068932) (lf 121506572230805) (lf 121506572230805)) (lf 1035941177349128326) (lf 3318163) (lf 131955221250102)) (node (lf 1035923583015338118) (lf 1108007568553951382) (lf 98966986424372) (lf 115461539381316))) (node (node (node (lf 112710479093899) (lf 76972793987084) (lf 112710479093899) (lf 112710479093899)) (lf 99517816152213) (lf 1974477) (lf 864774695634141208)) (node (node (lf 14429659287) (lf 828753596807315494) (lf 14429659287) (lf 14429659287)) (lf 33539064487979) (lf 140754200477940) (lf 837769590141796392)) (node (lf 1319063) (lf 5973254153) (lf 3309861) (lf 860288693024784392)) (node (lf 90068884532266470469812234) (lf 120410684874907) (lf 131952335355932) (lf 6124949611188743929864))))) (node (node (node (node (node (lf 1106053) (lf 9002641686692668473352) (lf 1106053) (lf 1106053)) (lf 1053944578863022218) (lf 6241869853) (lf 105564055535656)) (node (node (lf 702640716170477700) (lf 738671708655091732) (lf 702640716170477700) (lf 702640716170477700)) (lf 134702591025301) (lf 16175194319) (lf 819738698689380376)) (node (node (lf 14429905047) (lf 91266444984358) (lf 14429905047) (lf 14429905047)) (lf 102816351084699) (lf 140754200461496) (lf 1116998268757737512)) (node (lf 1564827) (lf 7047159817) (lf 3227955) (lf 105012488110088))) (node (node (node (lf 9463472261) (lf 747672311913824264) (lf 9463472261) (lf 9463472261)) (lf 16174817455) (lf 942181) (lf 16107462700)) (node (node (lf 9731956873) (lf 81370840334356) (lf 9731956873) (lf 9731956873)) (lf 135802102669463) (lf 16443662547) (lf 1117004867975446552)) (node (node (lf 6789122479188201341064) (lf 1098976173398392882) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 532543) (lf 140754267570396) (lf 837769590141796396)) (node (lf 12953329809) (lf 120960038027404) (lf 3162451) (lf 1098983322371915796))) (node (node (node (lf 13356032135) (lf 74773770567688) (lf 13356032135) (lf 13356032135)) (lf 8929061901273753084066) (lf 7852564549) (lf 83572547715096)) (node (node (lf 14161436819) (lf 6789203550022498926628) (lf 14161436819) (lf 14161436819)) (lf 66524279136281) (lf 16712114405) (lf 1116978477548273692)) (node (node (lf 12550627467) (lf 6979878972) (lf 12550627467) (lf 12550627467)) (lf 565315) (lf 8658034753) (lf 136355548954668)) (node (lf 125355399856260) (lf 16443482261) (lf 3424633) (lf 105015306551346))) (node (node (node (lf 11476770955) (lf 765688907030675468) (lf 11476770955) (lf 11476770955)) (lf 64325524332597) (lf 2056427) (lf 112162266808372)) (node (node (lf 10537312389) (lf 90166933356580) (lf 10537312389) (lf 10537312389)) (lf 136901614297241) (lf 16577781943) (lf 13824786472)) (node (lf 121506572181645) (lf 7047012421) (lf 3277077) (lf 1117024661869101120)) (node (lf 57727112241189) (lf 8120901719) (lf 13825761424) (lf 14966128708)))) (node (node (node (node (lf 1597573) (lf 6272631650169745866760) (lf 1597573) (lf 1597573)) (lf 33538124898317) (lf 14832853149) (lf 119857706909736)) (node (node (lf 918820095555379332) (lf 765693304540315668) (lf 918820095555379332) (lf 918820095555379332)) (lf 1098979476296319124) (lf 16040911055) (lf 963853888912719896)) (node (node (lf 48932092846101) (lf 828755795830571050) (lf 48932092846101) (lf 48932092846101)) (lf 1126004372998078618) (lf 2056427) (lf 1117010363385823272)) (node (lf 1564815) (lf 120410416455883) (lf 3350935) (lf 860280996711710732))) (node (node (node (lf 11074117765) (lf 801715507442368520) (lf 11074117765) (lf 11074117765)) (lf 16107700398) (lf 1990885) (lf 837768497676632116)) (node (node (lf 720655664502898824) (lf 6272640672762163413028) (lf 720655664502898824) (lf 720655664502898824)) (lf 9076653869361651925142) (lf 16846315731) (lf 1117024659184746520)) (node (node (lf 828750302635278472) (lf 1098976173398753330) (lf 828750302635278472) (lf 828750302635278472)) (lf 1581247) (lf 2105583) (lf 1116994970222805036)) (node (lf 417827) (lf 1071978770998018190) (lf 3490135) (lf 105014366863396))) (node (node (node (lf 84122371432583) (lf 1098953083654569992) (lf 84122371432583) (lf 84122371432583)) (lf 1482805) (lf 1876133) (lf 85771571003420)) (node (node (lf 10182836929063844724740) (lf 9002812838871671652388) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 31339638497305) (lf 2007221) (lf 7084387479601361141788)) (node (node (lf 1286173) (lf 120952453791804) (lf 1286173) (lf 1286173)) (lf 1663171) (lf 2105537) (lf 7084387492795500675124)) (node (lf 30239724216359) (lf 134155184259220) (lf 3416479) (lf 105015709204536))) (node (node (node (lf 11476885643) (lf 828739303156154380) (lf 11476885643) (lf 11476885643)) (lf 33538661720085) (lf 16040943787) (lf 119860458815578)) (node (node (lf 1237015) (lf 1098968476817227812) (lf 1237015) (lf 1237015)) (lf 136902151184537) (lf 66528306077753) (lf 136347495268392)) (node (lf 990879889489084556) (lf 581641) (lf 3490073) (lf 131956026736730)) (node (lf 31338833158153) (lf 729113) (lf 878307490654584856) (lf 122608834904134)))) (node (node (node (node (lf 1204363) (lf 738665110243147784) (lf 1204363) (lf 1204363)) (lf 61026049810471) (lf 14832738461) (lf 98960543219756)) (node (node (lf 13892722831) (lf 9002812830075578630164) (lf 13892722831) (lf 13892722831)) (lf 31339772796967) (lf 1974511) (lf 7084369463003828371480)) (node (node (lf 84628054252200188107194376) (lf 93465468174378) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026781) (lf 16846315707) (lf 819750793317302316)) (node (lf 4362346521) (lf 8634058124478226456770) (lf 3506497) (lf 105012756250636))) (node (node (node (lf 9597689991) (lf 828737104132898824) (lf 9597689991) (lf 9597689991)) (lf 32439284441139) (lf 1990887) (lf 131953878917178)) (node (node (lf 10134659219) (lf 747687702660694052) (lf 10134659219) (lf 10134659219)) (lf 35737953558581) (lf 13724918087124272316468) (lf 864776894657396764)) (node (node (lf 6107144219) (lf 891813885987291192) (lf 6107144219) (lf 6107144219)) (lf 1581121) (lf 2056383) (lf 13826097196)) (node (lf 1466531) (lf 16309215443) (lf 3514795) (lf 990896932388569124))) (node (node (node (lf 83572078723204) (lf 738667309266403340) (lf 83572078723204) (lf 83572078723204)) (lf 33538661834789) (lf 16040911015) (lf 13691387944)) (node (node (lf 99516339626131) (lf 828752498369429540) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023593) (lf 7986667575) (lf 9150449837458353291292)) (node (node (lf 51131384569869) (lf 108857557303364) (lf 51131384569869) (lf 51131384569869)) (lf 127008023109831) (lf 3162371) (lf 1117024661063794740)) (node (lf 127005875364007) (lf 118211661586583) (lf 10939924520) (lf 108864469516356))) (node (node (node (lf 1206988890263601156) (lf 76972793757708) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 101716973740197) (lf 1974507) (lf 83565836828696)) (node (node (lf 10268893331) (lf 801731997163995174) (lf 10268893331) (lf 10268893331)) (lf 1116998273120780440) (lf 113643749955258445145505848) (lf 864790088797028392)) (node (lf 221207) (lf 860229) (lf 3178789) (lf 1117024663345496150)) (node (lf 32438747504683) (lf 12765696388745191309338) (lf 810737553593761820) (lf 134153237332056)))) (node (node (node (node (lf 2483134469) (lf 6272640657369000624136) (lf 2483134469) (lf 2483134469)) (lf 16040452267) (lf 761945) (lf 13691543596)) (node (node (lf 13892706439) (lf 9002839851673342902292) (lf 13892706439) (lf 13892706439)) (lf 101717107957911) (lf 7852679219) (lf 9150449835259330035736)) (node (node (lf 88520954912905) (lf 828760194950823986) (lf 88520954912905) (lf 88520954912905)) (lf 35738221977645) (lf 2056413) (lf 837768490630152236)) (node (lf 10805813393) (lf 8634058124478159274122) (lf 3293509) (lf 860277698713649172))) (node (node (node (lf 11208351879) (lf 74772696760328) (lf 11208351879) (lf 11208351879)) (lf 102816619602099) (lf 8929278100447367282850) (lf 1116999922857476160)) (node (node (lf 12013723795) (lf 765702100633337892) (lf 12013723795) (lf 12013723795)) (lf 35737953558553) (lf 2007283) (lf 819740897712635932)) (node (node (lf 12550643867) (lf 891813888269008952) (lf 12550643867) (lf 12550643867)) (lf 11806492703664705568800) (lf 1958111) (lf 117661569302572)) (node (lf 88255274414891845003001860) (lf 8929206034056095482002) (lf 3277173) (lf 105014501244966))) (node (node (node (lf 5033271307) (lf 6789149493632830849036) (lf 5033271307) (lf 5033271307)) (lf 64324987412517) (lf 1108016365720617126) (lf 98965710602284)) (node (node (lf 10537345173) (lf 90166933291044) (lf 10537345173) (lf 10537345173)) (lf 101717107974297) (lf 16712130743) (lf 98959536521256)) (node (node (lf 121506572230797) (lf 108858631192646) (lf 121506572230797) (lf 121506572230797)) (lf 1035945575395639430) (lf 3293449) (lf 1080969476167958586)) (node (lf 1035927981061849222) (lf 1108007568553853078) (lf 100066498052150) (lf 12818513988))) (node (node (node (lf 86321394720901) (lf 6567779561946705330196) (lf 86321394720901) (lf 86321394720901)) (lf 134702322573477) (lf 1876173) (lf 963853888912687128)) (node (node (lf 12282159251) (lf 828753597881057318) (lf 12282159251) (lf 12282159251)) (lf 67624059232299) (lf 1153058410315284664) (lf 864791188308672552)) (node (lf 1319055) (lf 7046995977) (lf 3326245) (lf 105012487815176)) (node (lf 102816082649227) (lf 9224371956933029675210) (lf 10939105320) (lf 6567671468958578475016))))) (node (node (node (node (node (lf 1138821) (lf 666607516205088776) (lf 1138821) (lf 1138821)) (lf 8633913991695749628042) (lf 14832853197) (lf 107215269134376)) (node (node (lf 918813498284261508) (lf 738671709728833556) (lf 918813498284261508) (lf 918813498284261508)) (lf 134702322458773) (lf 16175194287) (lf 864774695634173976)) (node (node (lf 7896026202252887867526) (lf 91266445148198) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 138001260109979) (lf 2056315) (lf 16107798568)) (node (lf 1826971) (lf 1663051) (lf 3424567) (lf 122604674154504))) (node (node (node (lf 10000343173) (lf 765686708007419912) (lf 10000343173) (lf 10000343173)) (lf 16174669969) (lf 106994141370981130044981282) (lf 136350381572140)) (node (node (lf 9731940489) (lf 990873288056700948) (lf 9731940489) (lf 9731940489)) (lf 135801968418983) (lf 16443662515) (lf 131955221004312)) (node (node (lf 720660063086346376) (lf 97863514751026) (lf 720660063086346376) (lf 720660063086346376)) (lf 516155) (lf 14093889000144529899582) (lf 864791188308672556)) (node (lf 303139) (lf 1071978770998051014) (lf 3227987) (lf 860280998322323492))) (node (node (node (lf 1122313) (lf 891787498916200456) (lf 1122313) (lf 1122313)) (lf 8929043885775664726162) (lf 7852564517) (lf 83572547747864)) (node (node (lf 7748434236364146507923) (lf 801730897652367396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953542185) (lf 16712114357) (lf 6862999529118679597084)) (node (node (lf 14698111115) (lf 108857557303356) (lf 14698111115) (lf 14698111115)) (lf 614467) (lf 1056833) (lf 918833291707449390)) (node (lf 1026919682161262724) (lf 16376365266) (lf 3449251) (lf 105015306682418))) (node (node (node (lf 13624254603) (lf 765688908372852748) (lf 13624254603) (lf 13624254603)) (lf 31339638464533) (lf 1925323) (lf 113261778436148)) (node (node (lf 12147990677) (lf 1098968476817063972) (lf 12147990677) (lf 12147990677)) (lf 106115288703129) (lf 16577650871) (lf 117653515894824)) (node (lf 720662262378037388) (lf 4765294601) (lf 3293461) (lf 16107815116)) (node (lf 31338833174537) (lf 5973401625) (lf 16107724944) (lf 134153237332036)))) (node (node (node (node (lf 1138823) (lf 6567779555349635563528) (lf 1138823) (lf 1138823)) (lf 33538124849165) (lf 1810637) (lf 16107462696)) (node (node (lf 9731956875) (lf 801722101559345172) (lf 9731956875) (lf 9731956875)) (lf 9002839869819446395028) (lf 16040911023) (lf 1116976278525018136)) (node (node (lf 84628054252200188107210772) (lf 828755796904312874) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1126004372998013082) (lf 2056411) (lf 131956025802792)) (node (lf 8191210140627507527822) (lf 113813212455051) (lf 3375425) (lf 860285394758287372))) (node (node (node (lf 11074183301) (lf 9002812823478508863496) (lf 11074183301) (lf 11074183301)) (lf 16107552912) (lf 1876163) (lf 864793393975787578)) (node (node (lf 1204243) (lf 6567788577942053109796) (lf 1204243) (lf 1204243)) (lf 9076653869361651826838) (lf 16846315699) (lf 85764860084252)) (node (node (lf 828750302635262088) (lf 101160975827000) (lf 828750302635262088) (lf 828750302635262088)) (lf 1564859) (lf 2105535) (lf 112163071459372)) (node (lf 1351843) (lf 8781650092016033906830) (lf 3490139) (lf 909832139095752740))) (node (node (node (lf 84122371432581) (lf 666609716570521612) (lf 84122371432581) (lf 84122371432581)) (lf 33538930286643) (lf 16443547813) (lf 112160656195612)) (node (node (lf 10182836931262867980292) (lf 828752495416639524) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 66524279119913) (lf 2023543) (lf 1080966175619760156)) (node (node (lf 33537050976269) (lf 6980042812) (lf 33537050976269) (lf 33537050976269)) (lf 1728707) (lf 17249018097) (lf 131955087015988)) (node (lf 30239724199943) (lf 16376365204) (lf 3359103) (lf 105015709335608))) (node (node (node (lf 13624369291) (lf 828739304229896204) (lf 13624369291) (lf 13624369291)) (lf 64325524299813) (lf 16846250187) (lf 16107798672)) (node (node (lf 3691192343) (lf 1098968476817358884) (lf 3691192343) (lf 3691192343)) (lf 864792845495992472) (lf 66528305946681) (lf 837765192095219752)) (node (lf 990878240020267148) (lf 7047159879) (lf 3490077) (lf 136355549642872)) (node (lf 57728185999397) (lf 8120901657) (lf 1116999920173121560) (lf 1098993770618060882)))) (node (node (node (node (lf 1335443) (lf 738665111585325064) (lf 1335443) (lf 1335443)) (lf 61026049810447) (lf 1827035) (lf 100066497314860)) (node (node (lf 11745222795) (lf 828743699323617300) (lf 11745222795) (lf 11745222795)) (lf 93696104730989123407855638) (lf 2105585) (lf 9150404799263056248856)) (node (node (lf 84122774184073) (lf 93465468239914) (lf 84122774184073) (lf 84122774184073)) (lf 33539064504365) (lf 16846250171) (lf 837765192095219756)) (node (lf 270361) (lf 8043708269824413548682) (lf 3522881) (lf 990896930777956364))) (node (node (node (lf 10134560903) (lf 828737105206640648) (lf 10134560903) (lf 10134560903)) (lf 32439284424723) (lf 1892515) (lf 112163072270400)) (node (node (lf 10403094675) (lf 747687704002871332) (lf 10403094675) (lf 10403094675)) (lf 31339772813353) (lf 1675403390463279156) (lf 131951864643612)) (node (node (lf 6107389979) (lf 101160975892536) (lf 6107389979) (lf 6107389979)) (lf 11806208975238779568160) (lf 2023663) (lf 117661435084844)) (node (lf 29140078370853) (lf 14430134419) (lf 3162467) (lf 105014367158308))) (node (node (node (lf 83572548509830) (lf 738667310608580620) (lf 83572548509830) (lf 83572548509830)) (lf 33538661834773) (lf 16577781959) (lf 13825605672)) (node (node (lf 10537312403) (lf 9002839860469435924516) (lf 10537312403) (lf 10537312403)) (lf 66524816023577) (lf 16712130803) (lf 131955086819356)) (node (node (lf 85835946946058649289785356) (lf 108858631045188) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1035945575865442498) (lf 3285391) (lf 9150449851752004452406)) (node (lf 819750800901554310) (lf 1108007568553951430) (lf 10939924524) (lf 122608834625604))) (node (node (node (lf 86321394720907) (lf 76972793823244) (lf 86321394720907) (lf 86321394720907)) (lf 101716973740181) (lf 1925325) (lf 810731499300388888)) (node (node (lf 10268893319) (lf 828753594928267302) (lf 10268893319) (lf 10268893319)) (lf 1116998273120764056) (lf 136905775554745) (lf 112162266054696)) (node (lf 10551816850932691550222) (lf 565257) (lf 3227941) (lf 860268901815189512)) (node (lf 58827831894059) (lf 121510733439179) (lf 837759151358033948) (lf 134153237332072)))) (node (node (node (node (lf 2483200005) (lf 6789149491433807593480) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 761889) (lf 13825761324)) (node (node (lf 13892968591) (lf 81369766526996) (lf 13892968591) (lf 13892968591)) (lf 135802102669491) (lf 7718199347) (lf 113263389114392)) (node (node (lf 101715631349909) (lf 9002839868166017318962) (lf 101715631349909) (lf 101715631349909)) (lf 35738221977629) (lf 2105589) (lf 864790088797028396)) (node (lf 12953329821) (lf 14832738507) (lf 3342661) (lf 860285395295158292))) (node (node (node (lf 13355835527) (lf 74773770502152) (lf 13355835527) (lf 13355835527)) (lf 100617462112403) (lf 7852597349) (lf 13826097347)) (node (node (lf 14161207443) (lf 765702101170208804) (lf 14161207443) (lf 14161207443)) (lf 66524816023607) (lf 16443662517) (lf 837755296490553372)) (node (node (lf 14698127515) (lf 101162049798200) (lf 14698127515) (lf 14698127515)) (lf 12953526433) (lf 1958079) (lf 16107814956)) (node (lf 88255274414894044026257412) (lf 16443482323) (lf 3309941) (lf 105014769516586))) (node (node (node (lf 5033517067) (lf 747674507984289804) (lf 5033517067) (lf 5033517067)) (lf 64324987412501) (lf 8121032745) (lf 102264245534764)) (node (node (lf 10268876933) (lf 1098968476816998436) (lf 10268876933) (lf 10268876933)) (lf 136901614297269) (lf 16577880279) (lf 100059182366760)) (node (lf 88521223348365) (lf 8486466157489704943750) (lf 3244301) (lf 9150449853951027707962)) (node (lf 8486322024707295297670) (lf 729175) (lf 102265521307706) (lf 14965997636))) (node (node (node (lf 112709673787525) (lf 6789140490831622602772) (lf 112709673787525) (lf 112709673787525)) (lf 134702322573461) (lf 131957100675276) (lf 131951596208152)) (node (node (lf 14429642899) (lf 91264028999718) (lf 14429642899) (lf 14429642899)) (lf 67623924949035) (lf 1153058410315284664) (lf 131953609588776)) (node (lf 1564833) (lf 860249) (lf 3244331) (lf 122604673859592)) (node (lf 837765199679471754) (lf 9224371956933029675162) (lf 98966985670696) (lf 630578719186059272))))))
set_option maxRecDepth 524288 in
private def p15355 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3f415745ef81f20ab22f6c17d0312049a2f4c0f9055d174e07881128ba304fc20045cf88b60d722e6c1830159172e2a3833a8ac70c9c2b180cc8b8f11ec3aa45c3812a247a2b6c56d0b2916f601b80528b7311340e145b780d201c42d34037806a00dc0c745b5890a0eb22d8c00f00a116be0cd87008b5700a42d145a9818a12c412441fd836a07f22d2c1b113510e661a683988b33105c303433d8a1a25e20fdc05f03f50ca62f485ee864b17b431e4299804216a20dcc4d909f5069e0d381b883f30c9419e41ab835607e211dc329053106f60d381bc837f069c0df41ad835a08ea19cc32506710cde19283368b2f16642cb41778b6a05da2b7c5b50add16362da85ae8adb16d42b6457d8b1a15f22b0c58d0ac1000e2d880028b17171c2d545898b9a162a2aac5d10aa915ce2e885888ae316e42de455f8b86157a213c5cb084d0c9e2e583268ab3172c2d245278ba6149a2aac5cf0a4d109e2db842682ef15cc0bb438b8ae205da001c55900050c9e2aa800286030c9c1804303864e0c0a1a3c34707150ec61a483b0843706cc10d469583321a52185c32f0615046620b811893430cb44d0499d8362269a1c4c4190711266e19789a2932b02044cd498d85ce26720e0c1af038125f62a3897c872f0d341cb4983896226324b7c34d130525ae1a2896a92bf0d344af4961881a25822c0c02f0b0108861998220838706bc0e141ff836607fa101c1b3040508060d9820087fb105c1fe439d869a0e721cac34d07290ae60da82b88753106c1d443a788360e9a1d6c41b07590aae19882aa855f0cc415742b186620ac2184c32f061107760d881dc83b306c40ec41df8362077a102c1b30409090e0da8242848f06d412343bd869e0ef20ebc1b103ad0d761a5835c87bb10641ee43db88320f6a156c3310559092e0da824a848b06d41224249836a0922103c1b3040d0d7e1a5835e86b70d2c1ad435786960d5a1acc34b06b10e6e1a6839a87af10641eb43d988320f621a1c32d0685247e242891e87ff105c1ff4401882e10020b0c34d02c1259e226897e8ebf06cc4ca41c7889e071a3abc41912cd05c60da81708e5b0cc44b7456b8b8e15aa380c0dd024d076e22d81da8b5b16d42d645878b8e161a10dc21b00d2080a37ec3f50b7d1b5623a847908791b460da85110a16092a04dc09b012e006234ac547084119e6287840d0a49181e0a3808f031d120e0cc8756824b0684092430b8a220c2a240c483090210f2154c33101f20aa22e2c5c70b8917b62f686070cf60afc33c460785ae0b1437e45ed85b20b0c16a86948bd317b42f482d70c0d17b616c82d50bd91b1641f8803029e202234cc6730d320c6c347463d8e0226aa308c72d0daa1b4418986c48bdf184431e82d30bdd1d5e2a3842113020cea396c75f0e660c54396430d865e0c32380c75705a60af438047578e0a0b043ab49ab8d2e1a0415d869c935326944d341fd849600640fe8145061d269e01c81dc934b116422a8540847306b411c475f86360c843af49a38a220c324bcc54b12f126862a683428abb11340e245398b6215720adc53b0a72056a4cfc1a10259267619681a30685266e0ce8415132d0c3e197830e93330cbc288830e932f04f40b6499588e601c41024993891e122c21e4991932225641b8895493230df41b3895c871303ec1ed41fb868e11841c481ab00be07ea2cec5b10b39159e0bc818102590fd62d88566838300b40e0428788b60fd20e3c1af050e071a1ccc22100d6027c1cc45838b96160a0e3c02f038d263e0d0812f812a02b2095c12b02f604ba4c6c0c507790a5e194829692fb0c944be41db8362011410f81da872f04fc09d83969317106407f80190272063a4c4c17f031a02b24c3c0fb02590236286850b087902260448007011926160d881da92bf019c1cc43f58362257a09ac13507e90eae20d809f0755260e033839a930316542d9c5b50b6525fe01681c492fb066419e497b81f2068c170812c8a2f0cbc28b8979890215024bbc02f079d05c625880c5048d05be0b7817902e116a612f80b1019d141628885408a03141429585008ad316a42e8856892eb07ac47d493792da24da4b9c025014e021a1a8c34506a125c61b289368aaf155c2de84b692df139c08282ac92db0dd449f411d823a045c0c7496b888a00841a849698166033a4b3c4e7020a0f6a2b2c0cf0af2047e2dc85648233143c1ff405980ca021202bc059000a015a05bc0b7023e03aa05bc0b5031e046407540b5816e02d40c743ab89220eaa1d7c41b09220eba462c1b504fe23124b2c0f905ba04922d3c41b0755168607d818e8b0306bc14081c08ab716842e185a687130e242ad85808b4706bc0e0455b8ab6168a0e2c1af038915fe2e1857e839306bc0e440ff81fe040c00c40fd820203f400c496381ee03d400c49618a1e04fc1ff495f808a077248fc417071a0eaa19dc32506750ae613b80b9048d0ad615c82cb056a0b1c38042b985721d5c15b870485730ae416786fc918b02e425382468ed705ec0c0816c8d4b1a941f1876a82c304ec09f839a82b7056c0b0818e908f05f40c1816c84a70d941be8379108d06ee0d381ba849f093c48f825311be0944492424f918a099412782611199094e1298269118d247e4af88c5923e096413788c4923f235c12a891e92bf233c48d825d1265) (q (ReplayFast.packedGroup 6 0x261208fc4730735043614d8246819f077c198832d03ca078c17781210f0903363c780cd04aa1e4a066c7930892008c0a680af8b3a06fa010c021000203340118449023e02bc3c787890f26053412d80b1037e15ec1fa8207019d02be08680af04aa096c3d0411f823e054c057c449004616740574153823e1124011878f0f2605343cd81bf093a27da08fc3450f3e09cc3e440cd804200040668794821307943f140cd8f86077c3d1811f052a1f2c058825b003e1f4c06680af084610944f587bf04120bec4f181ad039a16142bf81aa819b1f0c3d180b104b6007c2bd83f5019a0424198832d05de0bd42638290823f077c199832d023e078c4f7877c823f02c412d801f037a1f9c3e98153023e069a0a9c0b10aea15ec2c183f50472033c24f81530fb60efc3f041bd888e12740de82390b0615d21a2c25d04b61e92103c1530a461e5a0a6c20913da1e3208fc20913d61efa086c7c506f21f1a057c1df06660cb40de81e50a7208aa02fc5970b91008601087ac809715140fc402186e61eca000c32f0662012c08684b30f5a1e2c29780010f7209fc253824b001200540108085014e0ddc3bc402182fe0614291816a8003012c259878b000227ac3d34001809612cc3d6810d0f1614bc000832f0662092c05789f50f62126c02f804b096604343c5852f049a1eb400086a50f3a0cbc198824b001202bc00a80210b3625aa010c021023e033c0a6808a800327d43d8849b049a0d1421c82070f4e000402f84b70b7615641d883f112de1ebc230842680bf0e8c1d087b50f5e017c23083f30762156c1a3400193ea1ec424d824d00020d442ab859a884f077c0d4842708a21eda297c9f5065e0cc412189c7048a002400a84a70f721ec43d6879d004212643d582710a6a14bc29284b7074616fc04583f5029a25a2259c27d0966259c3cd427d865e0cc4253827d048912ce2e0896709661e440e4c27503911706197833104f6271a259c17f030a1e4c0b382b309660cbc297853b065a1e6427e84ed0c210436086843f088a1f8a086c04b021a11043fb8441065e0cc4253824504fa1eda086c2330f5a15dc13e87e6809708cc0ef804b0892111c3ca85770fce093413c827f13d61f2c3e987a30f7e078400f86a10412278c2bd83f5019a04343ee404b80961eea2bec009002a021a0fbc00f010d012e02581f70afa17043c4457d8afa012c0ef802303c2099c0de859d8af616741a846a1815e1a822bec04b03ee15f41b987cc8afb27d42be83ca8b83029c1bb87768afb0cbc19884a704f2091229cc1df03c6029c3c2404b83ee27d411981df0f2a1f6c3d1801f0afa1eec0258539037a078c2e04539893627da025c2330afa007c0ef85770fce09e43e581e1037a15ec29c804b0b83029c3be404b8066042c025457d849a09cc2bb41f78fb215f43f141d183a207dc213457d86620cbc4e38277049a077c199832d00461fac2e0857d037a07843bd89ef0f211fae198832f138e1a9446287f70932093425b4207865e0ccc103477b83be07840f1877a8fb30dd43ec47bd87421ef23ecc79507061df4199832d13dd1a86059832f066227d412584a70fdd017602d805d0f7e1a843ec47d5858a0b5c39341c5800a07121c5c58707151eee199832d0455077e0ef87ba8e0310a4219847e8d4b0cbc19880b904950d9e233895e83bf1c04352836703be0df43f546a583be1fc43ea86a48fe3279c3c247d586ca1c060ef87d50e021f8a3c0c331065a27a22bbc32f06621f9c2bb87c28e030dc4380420780ca081a03ac05b00e91c064f3877c8d4b279c3c046a1865e0ccc2398071040d0f461e887010d410f461e883e10d49000e001857a83bf0cc4199845b008a077a3e8c7d113f61fd427687f093f713c427787f68fa31f343e784eb0fa11ef6233896e8f771eec1b987bc93f300ec1ae49f78aae15e24fac32f066227ce06284b1049527c60d3855f00e927be053822a93d70cbc19989ea93db0cbc19989a28aef129c122455f8abe15da4f5c06503fd07261978331048a090c2168009039127a6178852f0a7613ea4f3c3310666279601c81d6895712bc25549e3803e069a4f0c4bd0992264a4efc0fb024d2776040819d02d9276e2a484c109fd272e04780910031135609d81390477013c026801881e71354079823a936f08cc2598290847f03f400c823f055919ce1f683eb0ce5213e0a98155109d1aae1f686aa832f065c0894979832e174a355c3eb07be1aaa380c3ef0d4902fe06180bf031d07f606081fc8b97104438089cb0031164607984d512f2164a2c4c203091226da284c491013e0eb2181c24d138e093a09bc19903ea0c4c28481370b960c0c2c4859093b301944ebc469040527560cc85ca93a704f44cd49d181a6037c00c49cf804a02124e6c3b307b5272e09c80d702d127260788176938f02e412149c5820a0f724e1c0fb07b9270609e816a937f050c0c744018802060c2d349bd87661d5a4ddc027006e00623a8c03700a1171e2e38750937315ac2c981f8936f11cc2d349b581f204a2227c44f038526ce23d8230931701f44c549b1827204ec00c49af8272035c0b549ad8cf20f0c0b549ab89be1502255c4ab0a8126a601781c8934f04640b8899a934711a410045a1883216824bcc58b07a51d5606e812a8e03020c07281688c7b0ce42b681128c0f) (ReplayFast.packedGroup 6 0x11b44c888b9133e22fc48986b513d1244e41a8383127d1ad635a8818900314dc4f186bb1002088c0d2846d025e10ac3fa48038d6e0c843754801856611b4299852d0a6e26440de88b9045a08741878491012602b40d082f5056209e413a8525080620043da807f0ec52006367879913d220041078802917f264411682af01260c940d080ac8d6b11343fa41998332064c35a47f5899a1fd21a2c19506891cc603f873090c722fc106885490b7083c104885a901b21cc46d820b1225200e24f86e283fb07f414847fb90b2078c43147f9834a26823e6c7cd0ff2083440647cd8ff6082c3e647fb8ff6079440148fd90b207ac42848b988aa271410f81a5045922c622288ee904b0b541618726903f0a4c14d8290903322c440f8819101607a4408481f903e07bc0f08824903f207c41b48b1916207cc0f381ed117122c647e88b103d6235247ec1f103c623f2414c45513092086248822c903f079440f47cd9052079440e47b58f6a20fc40981e510411ed63da88dd03d622ca3dac1e303e2240a3d8c7b10e211c361f5870c88db13343da86bb112211b424886fd0b9d11b6054849508c611fc21489c5099a259c236822d0f0a1f344f389e9122e24d41b9884493d30fac1f6868093cf1c1c48b89351095278e261857e938b087c11681d905b6268249ac45f0edd245e41d86cf00920e0c1bb868904122392479c8a506ee202241dc83b03d607c4456483b9186078c47948279076209c1ba882890770e0c48b46cf8d9e20fc1ba883a8d9f0e0c1bb894480b7016c10589f089a30dd41b5893480bf134402f407f80fe1b0c18986ce8d7714cc29686ba922f0ddc48b43a3874602b24dfc52d0a6e26a626184fe8e570fb4347407f86420c54395407980f201fc07e411584160452420c30b1082266a400c87b070620024c8c17b031202b24c6c0c50795157e2af824a9307039c0b74981869e1aaa48dc8971236096c467497181760f1a49dc93b12e224fa2afc53f0a7a02f42af47758a6614b420484508d531dd41f783e10d5125ae253824692d302541d4405f8a8a017a3f6c7790d5512c62298356885710a4215434f869e1fb2249c4a7096110ae215849292c3018c030818e8e1b0f7c38648e380da063a470c15901152246002800f011512c625883ca909303b415845ad8b5a16523dac5330a5a0e8c29240f3839a03ca38ec4350872124a35fc2c90b8d1aee26687b486230c4435d83150e390c4618f83110d7d21060a2820287fb060408c43b987720e341fe481581021046208816e8fef06c40da82aa88db11b42ac47f58a6614b4292840f0fe7118c23f4585891a161229cc2c9032a032c18f8538869f0d3c1a583d6896306d41a784b108791fc613888ec8e870fac1ef87428fdf117c37547ed81fe0f721dac3b507111fae0348202832f03bc0cb47e581e218f23f0c40d0ba11f7608282b08fb314b429b84fa8f9b14b429b82e909f91f261f1870c8f8f00ec1d447c586c223923dcc19d0b3915a62b481128f6b104c29243cd81920f323d9c23d13350f4e11e899b03020ac214bc0ef052d0d4626883d284a72644129402380460d42297c19501960c7c29781108abf03040c741bb820a0aba0b9c3ef0f35045600e80750abe06ea088c11502e604423bac6ad07c61dd23d8c703057e1bfa3d7c5450c791a6e16c869a8f5701040ee47a78cfe1c0c15e86fe8c7b065431e47a58b520ac23ccc79907020dcc40a4799902e0ddc47144f5808a261219cc0410f31017e19c805f09e9094e425825310851e86101879f800e003c02a449b800a126a3cec3e10d191e6e34783e30e851e6615081dc8f2f02e41234793816a03aa3c7c0bf07791e3607082928f1319d41f186e68f0f06740b345bf80760d6a1f2c00f0405065e1f68196819b0004066434587ca0d122d2c9e70b490e6619983988b1703042df42858326162a0dfc32f037d033e14280ce8b930a042e445b5812a16d23c2c54d13191e0620b89608ef70dac1ba88e0815f112405743f787ee0e6a3bcc4e713890a5e2698296858304fc1ff419780920b040cb477780860d6237ec45306b51a8601f818e8d2b1a54448825511091a56136825711911a4e0ce8091031d173e34986950b9e0dac42246958d2a1a4e1bb86928d2b173c420469387060db44ab45cf86ea0d8442445cd83be07940f087ce8b93071c3c040cd819a1e522dfc187030a16ee25582488b3b106c04a818e8b370654087459783620d2c22d808c8b1710142104585891210f2057c023015d160e03282048aff152427d457b8342166411d8417137d15b60ce8081025d15960cf83428ab7131c28044a5894a0ef20a9c0150012021200fc01f02a5156603282028aaf106420d834686df0f841f7869286cb0dbc1b287de8a73043c297c56d067114160908050896f11a410244b3805e157224fc1990a8e07e44c0869488c3119c1ce43638fca1fcc23083630fd9126e007808488c3106420d837b06b200ec3c34451899a1492213c6fd096d109601c80270847048402a43f5869e260a1f9c0290ab90fc622689a88763119c1ca434780760d621a2c4d101e2151416b81f90b2615ac2c585c502260f4c1b884f4847301142e742078a9e140a0dfc54b0a0906f60bc85cc82a7083c0a941ad887208120d5c46908fd054e136814f0aca06fa0a6c2030866))) (q (ReplayFast.packedGroup 6 0x9b4492427f9146095444a427d89ba1e92128c0ef07160a5a120c419135508de255824a846b0f3c1fb83ca8177009c05d41d989c20abc158824105ed07460ec81d708660f920e7c551127907260ff806911c506a618b81f51179069e26e8502822304440ca89b8821725141b58942819b03343c5410988c20e9206dc449088624e2067c441116102ce16a869a80bb1ab41698764806706cc3cd401b8ef20aac0dd40039362059a000c01b0f5a0cc4085803301b6000402e801d019e1e8c00187c30aee09cc059871a8007077c198825b0212000c38d40cf80361eb4000801d00ba00cc06d810b03be0cbc19889c70f860424001871b04ba09443f387cb019e1b7a001c1a9046e08d40e681cf0c2a000a084c33106661c4c11a87148003042c3ca800113d61f0c3df82fb0fa5036e06d87c30fa6158c08540db849a042c00d87ad03be06a4197833106660cb44f980010fb600741a481090f4609dc352827f0f961f4c24c84390fce07841008447034e1efc2ba85790ae2036c0e481d10e31072615f84b481b70934198832d0e4e0c5435e84b501b61f5434241098662093405986df00361eb408481de8167006c3d681df02120cc419789f30fb60d2400d87ad03be000400e805d016606a419981a70aea0c9c0e786da8217042c0ef832f066600cc38b81cd0dc1042e198832f0e4a00ce3e9801b0f5a082413e401b80361f0c0ef81c90f960a54085832f066200cc37d86df03ea09f20e4c96700361f0c2e487a30fa6042c0bf81850f2a059c0a781c90ac70bec13ec9ed0f7d07260ef832f06621acc0e686ca8037006c0e487ca8217042c0ef832f0666158c13e86ee8ac7077c199832d0fc607ac37886db06261f4a13ec1eb0fc500ce0ef81e90fc5006e0ef832f066227cc000827d0b821f6c02e87e70f460d24059801b04d600cc085c3f30ef900ce0d480330216158a4a4c0f9066215042f482b105ba0c1c2c544c587e602b225dc67f0d6e032c37c4147898a12ec21e4143828e050a49ec2e30ac914660a48519061924d62468355075922961a6844b1149050e0a180189203067409748ff88ce0e6a47dc4850b4d22e604a83ac805300ec01448a588ce10f2441c4950a812186108822e805300a402a482980c2019c2d340bb81760062410c04d133d16de24285b713ad200619884dd0a81047e038811e8feb011422d835a8fc30124324451389c60f72254c4ad09521502251c4a3094215021dcc51307711f4606b80e50135135e26c84d708791ec623485828973153c36a84d7097213f23d2c2e50bd1127626d84fa8373152426081b90afe135c36a44458b2625f21a8c0f107d20d4219ec2d712f9034623d819d012a11142da833d00760d2c24285a7083611d41f981610f0e009c24e80550a760cc4197812101a2036c103824302da148c12787d10b8d12760138055023a135421d8160888b029c19ec095090a169c2da841b033a02b42b6849d0836121419e87bd0a9611e4222449d8a76115c233816112de063c1ea8780867b152c19e85410a1e25ba222c78100e625fc01083c30cf10f561ea804306b9109e26d83dc8533111414c849d084d14be164852e81c7038c041816e8f3b115c2a0479b836208823bac75f044112961e784a5079100fe01f83588dfb014c01a803b07591aee10282208ce700ec029455f85ce159227ac1050ef21d5c15587a489a313042bf40038006069a247c1a101b613540b3446d89a224e41b0893c852f0b1414b442b8a1e1f821dac4df076906ee27381ba8557116c27a41fb899a0a4a02dc491090a08b2006c1fb137e11b41f987f90a6e029c24a822d100222e424784910b7e00342f489c300b60aac339870c855710843d8405b849a10ac02d400d892226fc00682ab08fa1d9a006c9bf05f21e7c248848f0b7e0fcc29b86bb001a2604147c93f11a6079447d400d891e118c0068027051e157c24989928d7727a449d46738ee60b543b1428f899a0a3a2afc4cb052514f62918292884310840f781e9116d108647581e1120d05ce3cd81730f390ca62a18420855714dc19283290fee0aac120899280b7234c47d886d127e243400e81e500b50046004801100a907ee24a81fa88570fac3b942f98016004c02a41fb83f611f43fa41fd80761bf20fdc46308da1fcc21684cb089a07f411181a50f0a0b6c215879f014e02944eb86bb08da1e7c414853713c609343ba839b12d200ec02a80270522157c17c81fb13d224d41b9894510aa19ca0fdc1fb0e0e24d4475886112b110be08d818e83fb20843f9844d099610bc216846d0a7e14cc29e842b0126220c0d0804f0242046c16e804d03fa063a441c5330a5a1fcc2658525080611b421485bf0a6e278c15982f50ef214dc4f186ab110521d646e887504162452445c94f1202079446d4883893e1d820fdc70710ee0dd446e8875122a252c10581fa90cb0d841ba8948905300e441443fb80de0fec0a5486190ca02ba42ac855029e2182428c851041a22b2432c20f0412216c0f2886890c7218c104820f10c921de47f88d903ca2512430c88311160794452485590c221540f2887688db1254236497584ea0ac248bc9751069115622a81d88f931f2434083e10cf91f261f787c8917f08f418548238dc619d416b86ec9003087411646b59096208c0f2881688db20043fc853713c6) (q (ReplayFast.packedGroup 6 0x3c0368051024610ba2aac0250ea1149e114832489af0aac3bc409d8132027419543e987d21f92021c0430d4113560a489a688a3153422844d385fa05a2267c8df04be231a206c19f0a9a04fc3c0840d135912e604e8018895b0b744da449380ee01f412843fd8766273420483fc8903018c470438b88a61e721a5c34b071502ee1a580ba828f0d2c0a341438696050a001c34b000510f61a587d088770d2c4c54431869626c2216c34b0971108e1a584d688430d2c30341b9869606e203cc34b00f10fe61a5858487730d2c2bd438d8696278211dc34b04750e1e1a584d486df0d2c4e5423f869608fa195c34b13a10c661a585ca85ff0d2c4c942fd869626ea154c34b0da909f61a58480811b0d2c04640fd869603f2128c34b12c503fe1a580fe80330d2c00c4217869610f210ac36f0b8d084e25683f9077907d61c681328327151c31e418783be1edc0f487a882ef21740f2886e826f125424b8135830a061a02fc42d00bd033e22480ce81ef03dc410410f880e0ee204dc34b042200cc04d405f886a124a00bc2d70f5d004e0198013026e04d40fa85f70c1211ec09b80130066189430781f50bed004e00b81b503660c2c087813500260c4c109401380be043c00b8013010218da02fc10f002e004c040805e8027043c00b8013001605dc20a89dd02de06f40c984230c8d084e31a80d10c65064e0bb81b503660c2c23d863a82ef04d40d98017021e06d4185862901a208a431c83130c6504d630e847b0c4904ce04a85a6821f1c9c08785e10a96005c0198013035e06c40d9800b0baa175c0fa83170bb6157c24780510bba073445684210be9043e0da81b30616177a02fc431087608a423f4017802e0aa402f85f3032606d40d9830b0c3204cc019832b035e0c6438d82fb05fa186c3c285e50bd6189c2a183ef026a0acc16d861709a6043c12882170a4d04d60da81af0b89017e15485f3032606d40d9830b0c3204cc00b805f0c4a06d40d9830b0c3206bc46382ff006606c44598213042a04d430b81770b86186a0bbc033065606d40d8854713aa16542c78177099e155209ac6130065017e15485f3032606d40d9830b0c3204cc00b81b10bf2017c47a82ff026a08a431241358be6186c4ea85950b1a187c04a862d07ee0e1c09a8623123e187209ac4050269017e01985f1036a06c41a486210c4a08a430d85fd13aa07840f2859504fa189c1f0805e8bf30aa42eb45f18c26185a2f0c86100650aa600b803303ea04de0da81b3061618c423d81b503660c2c31a4017826e005c15485c38452175a154c0170c4904de00b81b503660c2c01982110362186c2fe822b045a1c6c47881cd0c2e0d2432085b50c3d005e0da81b30616005c09b862f0e3606cc0da830b0bee180a09bc1b503660c2c2ef81b503660c2c1148634802f17c418d85e10066084400b822d0bee181409b860d0c16170c30440178be20c6c2f08229034a26842fc81b3035e22f40d888f10c5606cc0d788bd036a242400b800b0c020aa416d85ff01d6096c44645f983660c6c0d888f10066073430745f18bc217ec0da81b3061606bc0d882290bf21c6c47888bd0c5617c22f0c0330422178423d822e8e4f00cc108822a8c83004c21b835c899f133c424427d80660cac0da81b1039a084c30b834904fa18844e485ea8c5b00cc108822c8c2707342fe45f7835e06c40d988f10c5622f2154c1b503620aa22fac1af036206cc4058209103910860d781b10366082441d428f88420a3a2f2c1b5035e0ba439343198bca0c6430c83230bed0c6618b83190be51796309862d063617d22b2c4c10a0100ce2b28641044e00cc2f24727898e0a2a392c1a3134119062b280330c811c6e38d85f3062a186238dc313064217da31dc6250c760c4c31a4629886210ec23f4033813e124401945658c52159423d822c8c57079448a45d98aa60d0a2e2c4cd0515159631582290bb113ce1c684008917122c110448f85b6159214bc34b014e123a087c4d301de15ac2c385c5021e0a5c27980c9136d1c66298857e86130c3418484710ab11c5e0f581f1116d166e1f1859a8e2b08641164713847215d42f446fb89b21172378c22905e9190e2a8863f834a0d0a2f3c5330a49178e2988524869b216c428434b8696178c23d85e686970d2c1a689690c7e11ec32146ef8a860a122cdc0f10b351b6e16682d90b8d1b2e1bf8956830f061c2a046b389ba0a52352c13d06111a6e1b0837512b914a6137826d115513fe298852909fd0a562a489a884ff0a5413f468585460772341c8fd03e21fea328c3a508fd191e0cf89a082f706040bd816a8c2b12141d343af813e0eba2e4c26f1191035609c80d502d5095e12b826f04fd095e12b888904b221f212bc25704e223322e0c3ed0d0515e6290851d0a8115de11e82f68aeb115c27389f885530b84154439d80de0e722b8c45709b627e2232c48503f9118e23184650a8115a616886f48ac709a41308950846b119c11a84bd114912d628d851d079d08d611a839f079d03161a480c50ead126647584ed11d911ce38882d10df1025e199809700de063a1b3c3a106cd11864438257119511061f480f10ad20d421fbc09511f50f9626d83da85870b0c3a4438b828e1272024c6510092191a1a4c4e70fb90c9e038847304050a5612e826f04e6223a13fc27f04b6) (ReplayFast.packedGroup 6 0x52c05280ab092e125411380b50c6e21041828629023a07ea05ac3690026052c0278475009a056c00081850286060405380a50156125c24a85db0c5606fc28d8129016a0c0c1c382370bd617e20c2c0a5014e02ac24b84950452004c0c78999023a03d41c38237051217e412782b50a361a4a000c14b014a02ac11380010043013c4f684288003052c090800102960da40098121092a12d43154001800217fc010415b814e125c24a8227002611d423c84230afe06fc28d89a30a82033600085ff0199052e0ad80a50156125c24a82290026061415683310f3e004428182f708ea11e431a84e1086a157c0df851b0a1e052c124839b031e1cb412783f70eee1bdc348846c8a0700443cf82ad0662056c05280ab092e125400984dd0b96118c31a81bf0a36143c0a584fd0736063c1fb81050eee0a8437d44cf802606e2261c33101fa00640c780c105610ab6113879f13ae08a40c282ef014e130c29382ac8987004c23a85fc830b056c05280ab092a004c23a8479030a0cc427081bf0abe146c287879f0022052c0c782fd05260a741484387901a0e1c433820910ad0e1e106820f11810616113847908ea029c24b82290f3e275c0c2852705ea0ab6350852704520bd43798379125e21b4106890c830b004c261862c8287050c267415b814e02ac009815b009a013c06e800282b711e423a815b014e02ac24b84950452004c0c282f7070e009c209816d132e1dac2c58431055a00ec293846c870f029c209816e830b039c3c3816f030a148c29e857905220a7c17a415b814a029c0558497092a08a4009815b08ea11e4211838713b60bbc2e5851b09f50e1e009847908ea108c4f1415b802601340278387000605b4090811702b6140a18cc081033a26244c881bd015a171418c469b86aa16d20b4c081037a05a233bc0ef032517fe1ba8676806f00dc2ff407980f226421b4c3690d3625541b5895886d30dcc1b486ca8de7243c437820b11a91a7636d8691058e0b3c34e46918d22171a378c37312d91b5647c88d103ca24e2369c1e903de22d2348c2d905aa1a420bbc17710a50d7e24b8495030a04d41c582a909be0d7a350c90b10d6082c468469388da13ac315879104161ea2342c32f031d0b0e15a82c28d0325d4378467b8cf60e0c1bb89388cfb0abc158827505ed19ee4198375106d15de157857705611796101806d0b421e7a214c1b3009a046c0c781c900da17921bec1c30b4610a41be447188e20802314c32f060a18a233bc7b704161f021acc4e7020a0abc13a8348838b0d5c1ac84290389190601780e10b4518f61a487f50ef118ee35587ed0fea0d2231cc6770cf60b2c340436391d607cc40b42c386c6171c16a82c28c6f080421984710a8208040e4843901f613a2109c213079518d623a8479011a1872319c3eb0d390ab627082ac8bdf13842f74631831205f4094462f87be19f2240c02b09010c6604783188c2f0cbc2a085170c2d036606c8018811720a4045462d884613ea315c03b0c47152c3118540887701dc21d4629831e02f42fa46278ef61f14474405193ae11a43f580508c4b11f423b84e0820f003c083462387160d74310c4df0551187e1c785a6808301040eb4169833a05a230ec4e10a81186e26e82df052918662a485ca8c2f145410b46138482138c10b44e189ca138410b460f828e1f62237c46f0a81183627b84f90a81181e303886e8c1711a410b4107802a041a304c38b055113b6369831b0eb907fe0ff84ed12a613bc4a744ed89da13c44a8460786ea21aa085c865021513ae4858375121d0c2621184fc83ff24cc49884eb125d0216032830903fd018e03180848c0b11643424603830618060be816a82c7058c0ae818e8bff041c0c74273926609cc44b45cd8a3e128a091c12302361732135c26b11bd021e2e680868bfb081c280844b084502a605480a3031d00d601a87c6818f060c0c480c68bf7270c3a145f987d6171a2fbc27312a117d625582468be7143c2a045f18f7616f22f5c0e1051917960a08018899f01bc1cd44498b8a22421cbc33101f2063a13fc27f099e2202011c4490045026e04d82208083010401e818e82c3060c1cb816109120eb22f0c0270bad177e28885248bbb01b40c740c589ce041427a80c500320dbc0a2818e8bb714dc22b813306b50d8e15a86f30b8e0afc37a404386c6010a2aac3630aa90e2e1b1838a80a30d8c02844d386c6134a2afc3630abd175e1b18792812f0d8c04b446386c6118a2bcc3630af107261b181c8846f0d8c11b45d586c625222ddc3630b7517361b1896089530d8c25444a386c6128a2dec3630b79172e1b18800823b0d8c08e45c586c61a4a0dfc363037d12ae1b184aa817f0d8c05f42fd86c60bf201bc363006d170e1b189a48b4b0d8c2d2451786c6145a05bc363016d02d61b180b48a830d8c2a0418f86c6063a2abc36309521e3a20dc3ab0b1110661b181b10a36147c23b89a5042d0df6002898481d7009c075436584ee0a6c179436386c60d9420c837d06f2155c3c1441986ca106420d87df0fae0e141a3877e85330884117425f84be0a622abc5570fd107de053802503ee014a2c6c00f00a5161600281f68af70abc15882dd0491061e2e68186869b0d34478885f041622ca2afc4971105105e20b800d0a92143c2a0842f88ee11f42114051800e)))) (q (q (ReplayFast.packedGroup 6 0xb5c38842278896147c231847e8427084c13682551125084e491825b1141051e27b8463028d081e23e84188007004c001414386220c740a1405f8872017a0f9c54d0bbd077e23c84750026085a0e5c1cb03bd076636d8472838b139c27a41c38fee08fa0d7c26d04de22720c9c0070b61061e169882282ef01a4036811c82ab001c2c641378fee1082086c0c1031d040e34a889f11b6096c49040f3929e20f41b8894681a30fb431940cd879202fc25240c584260f3a045c4db13b501f6309854080431d0c2fd85310c25005e03b807d00310026081843a80030314000822900121b8c00b822701161abc18a831f0dc21b7423a8020818b0024000801704521b8c06286df0026022c3578315063e1b8436e832f0a2200340df80cd0dda0afc2a584cd0a4a11e423a84030c260f8424f40cd85d60332062c00900021b7c33a82290dc60af400b80130a96022c35783150dc20cbc288831f0dba003426681bf0a4a11d420184790c261e2424f4009801208a400080d0804308f44204009899e00240d080010026089c2a58021018a061c04584d712fa127c04a85b5090a164c155847908ea161c079839709c21752079c4790386089c2da82ab002e08a400082f11032064c05380f302aa05da062c4cd001203840d080c505ba25941f98292818b152c23a847b000208a42678021099a002407081a10576135c24f809507ee100c29285350a1e1ef421284c5052500862678009034200040098229044e1d0c07d83b50042031424b89df05e2034c06f83310626139c086857b06de16842888136818b002426780010e8600840d08013044e013402781af0ef20aac06241af899e002400087430042061c0d7822905e2064c1f5874080430ed407d81a10026089c00680e1099a12b44ef812913ca029c052804d098a00841548291096a0f2c271869b08ba27cc1af830e835f0024000874301f6037420985af014e05ba0c3c2c705aa171a016c0130635002601682290002061c169808b0012135c0c9c54b002e004c11484850d360aa423c850b09be185c120861108be1f3a004c001001216d426b4009805a0004114818705a6130c49f82270556002448b4187805a004c2a78295092613f4227818681e71b0435c80f30d7900b61148001005a034623d872e805b133c11482f5005a0cc417b80010026152c006847b0c6a1a6c39a408b800211ec0688734805b133c0d782b30326127c2018253099e06bc11482f50026089c15581a70b02071424281d9132201e40bd802d0115078e2a58634834f1ad438b890703c623aa0c9c1af0002011c00485b5032500261a98047000208a423d80088333067404080ac832725f42c9856b0d1625e439e4191898212720bac3df07da1a3200bc0170d9d03b641e8383129d005e000842302ea005c05282290dc6004c07686ed07d6151449782cb057e1b7436f8297066203e435783b903221ba419d85950b661bba0bac001084619d40c981750dd9064e00b8047000208a421186e305ae0fbc2a283e90cee1b9c36f8481037505d6000822908461b8c33a80170a9e081c0ba82c9057a1b7430d86de82eb011c33b81a70dbd005e05380ab000208a421186e30026005c090804d009e000c357819913aa16542d980ed0dda0fac194889f02a221ca076c001084611042b884d0802f011c0c98423000208a437182b30cea065419b858f090215cc37682f507de151400b833107d203b40ba86e709ce0d242bb82330dc20c04283855e8327108c00082290dc60acc33a8481014a02ac023854f0022042c1f6857108ca064c33b80ed0dbe0ac419882df0b960ad42dd41e983d207cc46e81ed107d07ce0f781f3102507a649888cf03e220c20f2c1e5119e22cc0f488dc83cb07940f781e11205130e000842c8847130c36741d984520bd419882f700261a040ec85310845031619880c48987130c2da800109af11ec39a44c387e6089c155888b06e621da0a0c1410475125e4c38742892714ec06644818002089c24042078002081c26d8788830f061c06643e187c21b9a240c2ab088316d4372406f872e01bc11d42bb904a1ccc15d872885a7110439982d30d1d110616a82d90d0d10b61f5872a852b10b426c82948863139c0df442580021cd421283f683bf077c2e14429811e02441954425834225bc1cd898f00de046c2ce44238a9618242da4359886610e42748516863716bc24989908627135c1a441af800205ca004c6890e5e1cdc39d819508810006000844d038615740178009000e00144b383f3092a06bc11384971322262423d85cf0556188c298851b0a1e23fc1fb81c506b21b44146849d0d0206844ef4309884a207a000c47b0001079647b81e512610ad6183818e855b004c0b6816f004e10c2144c92f11a6083c43640b586361b22000c0b500021254113801308ea11e427081bf1346052a0fdc07700fa130a0dcc7b5030b1f3441d820d0d0502d60008227030a02d40d08475000202b410d814a816b000411380b5030b27640a540b5816a00040098989019a149c33d415b89020a420a5c6cf0f320824413414386260c8436340cd88f211d424b84230612146c2af40b58452004c0dc82f48003125c24a8013015602940a5847508f2000405a8331072e13842f781bf0abe162c28d878c816b029c05a89ed019902d6000847502b6) (q (ReplayFast.packedGroup 6 0xcb415f840905b1047e08f82f483a30a1c0e84135853a0a7c1678135031d07ae16381f104b20b0445781eb1195026604c84b8863f0eb404c88fe860f26440d080ad0852049a175c52d0bcd0b6629585e285a3053c44342c78f6a07c4163428787020dcc1bf884483b70a1c0ed8228859f063c183830884df03f41584255819e111c221895a83e30954137882f03e224b2165c5ad06a10ae615c824701ea049a061c0c307f50b1e40d88ef03d622ea160c81b04b2203a01bc2e905d600da153c3cb02e2095a12ec25d054e09642e442a792560954476425d92a2248412e88da851b14c429b853b00f90a2616c824684fb142414380e884f70b7416d822a84a303a414383ae84931f642fa8256847b057c043406980d217720ffc08300f609420f3c399017506ee2e6851b0716077a0c5c0d702b2010c00c417f87760b02096c4bd0992085a095c77903cd03e63fa81ba81a702f4123401b8aca034c3aa801a81a7034c11e86ed02fe1b8c00d812b0d5e038436e831f05960fac49740d3803604ac070817f01a6267c07c82c301f608f4386891281a7004c00d812b01c20fc406980dd02fe04b411e818b03fe093c11880bb092a11d423c854b0bea18d427081d50bd1062e009801b025603840bf851f0a36112c25e818b058608c423a827d0451062e0bf8231003604ac11e817f031603841f880dd08f602243868288831703841f880d301ba0ed40c581ff049e08c424a82490862091a0ffc5c70d621bd419081fe83170ed41e1838909c6077c118417f8e4a006a096c17f031604b20e9c1d3017508f613d80bb047a087c009811100360a3407c81d5133e078c118428d847a0a1c1b4427b8222006c2b381a312f6176411e82870082088c2848670847b006c0958641103107b627082ae8037006c0e841bb83760d5c3bb8457055d07a64eb838683b306ac3f9822081d3124407441d183a2212c1ba884283a30e0c1bb895881d3027c110401b81d2006c00083ed07d6192a05cc3ed0c5d006e00d84cd003602e40e8828d03b206ec1e583cf08120fd20ecc1d903a2006c1e7828d01720a9c08887f9045e087c2bc41d98a02017416841d18172140400d81d104f60b1a0e8c50103b207a405c801b051608f416881d101ce0fb434c41d189de13c40f640b98a020b440ec801b064a02e440c81d1051a0f2c1e7840f13e60b3c22681aa83a3076405c84b3103102e61688501064a006c05c828d0d560cdc4f981d1059f26840bc8998817312cc1688501064a006c14580b90d560cdc1e082ce83a308640e842cf8da21142163c72d0d550ade05d82310126088213fc19f046107be05e824a83db23bc0f6884c83cf1eac1ee41d993d203a62ad801a81b3101c279404981d2036200dc01b00920b3c37c40498aca07bc00dc0490aca006c2fc89370b8e117c14b85f910961f840f681e7044609fc24c401b8aca006c15b893680371594168801b052d01262b2804913d20b1c48981d9059f000432942c78aca0d220f7c9e9058e244a024c44f0aca012415b85f903dd01262278565009224dc35583bf066e2062024c329009219ec167833b03b20004329804906520d2633d82cf06760b1e0ec82c700021912163c001058d07660ec867e8677113c0f742cf852e27a42fc801b80361b6c16782250d590cde3ab828707ae0f6422c87aa82230cb408841ef86c607b40f7884a8653130402442d185a20e141bd893885a320dc1bc8832856f0adc19442c785a2196a15bc6db00020b3c356427f86fa241a11bc0930fd5012613f82c7067608dc15b82c700920cec19b89e9036e20441c288d4858f0cec15b827f058e0d244f483298db60b3c32542b784fe000419d832906660cdc21687f9056d0d262b188db04ca23b2139c273119d0cee27f823e866f234c497826f12810cce2fc82d5127d0ade15b89e886531fe414b4309817a092215bc1e9063a034213fc9770b45006e35589e90bf2006c36d82cf056d08de2fc8912809301244088831106a20e413785c0846b215443b422d87f20e9a115c3f3006d07f638a83d2806f00dc088c333017709fc115403780ae0be43cf8001014a08b401b82f50222139c082877907b600ec0fe80bb075624d411a4111806e0bdc17a8057000208b4052879f05f20acc266800d046e0c241108509008e12dc11e83d3052218940884037806e137426840378f3e0bbc2638057001a004405280ab000208b401b829105f2009c00c82a980760da211bc00d0aea0aa411c83d30ee907f60fe857500ae000411680a50f3e16fc3fa84330aee1aea0fec05b03f900de2a486d1046e16942a0822109b60c1401b40cb8d4e032c36c431b8da2149218ac433133a122a088c0c90222150c3b9427f800208b202fc27700bd095e12b827e8627084c46e41118d521d84088869e823f147c28d8228821b047c1d540bd817a043203fc07f09da1cc2188c4dd09f5096e44d88d504b62472180c96b094e0b6606080bd0d0a091216ac5c708be1be215bc2b70d2d0b4e2a484fc858f171c32982d90c910afe2a685f2857711ac23742b588d6123430742a9868e27e42468132852f1a7431c829705ae1afa14bc5690e090a5605c898c828f13e40a342418a92089c27d423f8a921492114c3310c3902ce43c814f114d017602e867f04521c0a02ec0b300b908ce1fc83ac8453) (ReplayFast.packedGroup 6 0x4a624685a7031205f40c18133031a16f4094805682f323441ba88d4807f08e4074803f051900be013802e82ef1b4c36a4173822212a20b8c3010205049600180e5045501d62558124803b0074105807482cf0acc3fc412389b2139417940d58a560a7c13940cb882615340cf80e7099a123c4c180d512ce032a043c189047a021c01285ec80ab0c7c1d8405380a6000c02a40cd800e03344eb40918246064a03ec07d012105860b0895e827304e41e4415185ee1ecc17a413b8002033a00cc16d02760062004c01300121daa0a6c5370a7e089c1754145870e0472094c02702510136026824482830cb4001800b0bad04d600182f706220bba092c135051104760b780b30211046e0018230822f133c11841098d86000432640f7800600043b186a70ee61b643a985430a5d03d6000873881cb002c0e88003005f0aa402a400b800e00ac017822301ca07a40058341000627a40c880b881cb002c04bc0010dd5013e196845708a61c042bc804e8017009c0158223005e001c04b82ab0212002c0138223012e0aac017800302ea069a005c00b000e001400180f509b6139c07240f5804e088c04b82ab005e000c07a842d034d03d61a080f507ca0f0c27d40f58056009c4c840978056009c4c880270056069409780270056088c017800b000e0014001809701ca1de407a80f70213275c0dc40f78056088c0178007000a000c1b2814d0c760e1a07ac00302e6094a04bc0270056088c0178007000a000c171842703ae069c3da809702e9039602482f281c3000439140d785c608aa069c00300021a9c3b182bd0eb5033e02b801a819b16e413a855d000e12dc06680010a32086423d810d0cd503362ae80070b720a0c22680cd0b72157400384b704ea11344cd8183030205e428881ab05060fcc00182230746086416c823f0cfa0bd2066c4b7035608c420781f281970c6c14840c58076095200cc013003102ce062884f0165031644f887302a22532061c013085e15fa060c0030002032a042c243051204f428a8085061d01960328588817b06740de8166816b000c000877307de1a9a026c29d009a063a04bc9d7030902461c5835c810b156404284390511023e111816a809f098c084404d80da0c140d68308805b129c060401f817a033a001c02d009e013400f80dd0342029c001402d805a007e00f80a703a101be037882d06ea20aa037c38306ee249a00fc01f002601bc0c4808f01220cac052812480df030c009801f034202d407d812901c2025c198806e812f007c0d089a1003e068405a80fb0252030c07b8013019a02d41da80c3009e157400f81a101f604a407080e5002603dc1958001022202ec0bb809704a21d4a05ac0c3003e02d43898368816b007c0d089a10186013c2ae801f016a13343c640b58186013c00f80f70026068400080b5018a033622583c50656045c0d08001022202ec0bb8097062a1942062c013003e03dc00081a10186013c05a832b0aba044405d811d019a05041328752816b1574094818101ea034c1e580c502e20c3428080b481a703d40c0855d12d613044cd80b480df01bc3ab40b5858602d412d891b01ae017a05ac2d5016a24c2067c0d30e3a09ca066c32900e209f2061c01f003502c60f0890480bf1fbc3a2401f8572007c027855c803f004c02f82b9003e0cb4027811b02420684052818f028202c205fc21308c20c4a058c4bd0992148c0098001079202fc06183a5059e1d9a02fc2b9003e0b9c1708121054e004c1e7832d023606840528223031e27940a081c9081e1c8437b87470e9607341a6401f80260ae408d812100be0b9416e801f05ba0cc415c811b024202941dc8523066206841e4806f0199007e198801300020f2c067806f036a095c16a85f91152253c43d892911d602c400f405f828a0ae42668013009e046c09081a105220f2c02f8295049607144fa836f028216820a2c2b905e2004c08d812109a2130429b853b09b605141e542b980260c1a146c239044203a4258426b899a0a4413583ce81af035c05a42878222063a11dc0ad012602ea0eec2870571076630281d8838b27d40da4145851a013c02681a1014a02ec05f818f04760ef4036843503ba026a037c04f03420edc1b7823b0b4201bc0a285a9038a0eac31e41b5836a0fd4146c1a10776166411d4141828a0502139c2c70be908f6044802b0479028603080a084e3218c46c426b8796102402f8295077905de0bb832a818f0884063809a80d701ac11941e38662078a134c4490b09099618181ae82ff102c0bf4263865a0afa130c1b30c150086010842c849f1fac2f241fb833a07ea037c1a100dd01464f6805082d707cc4d141439222082c43840e5835e1e5c12740d78646050c18b86cc8033039406b8018827305ac09c813f0779091623488411345043608680e88183091c12280c1133102d60a1874d016a1c7a0d7c1af04c2098c135888084c709941318888835f09cc0d788d704e221fa133c52b05190986133826104d2228a121c0bd04850cbe19785290fe222120f5c1eb0f6906360c6853f0b4d0cbe44f85f711b50ca62d383a9091a0d72167c09907f2169a12ac0270a09033e12a80cf11ce10fc47242c7865e090a160c0190132187a12cc3c704b20ef20c5c15f03150a1e12184af061d09664b883ce82c30eb40b0860083e3))) (q (q (ReplayFast.packedGroup 6 0x1284009844b0a46130401c847704ce1aac026819b0271013606e86aa8073133422584c1005e06ac29b8523009a08c415b8003033a0bdc00d816300710136260802f0a3e12843808523033e0d0c02684e705c20f42026c4e905e603744ef804d02dd00be25085370026112c28d851f0a4611ec23a81df09c2072c266802f0856103426a875f03cd00be23d80130a6e01ac250844b08ea00bc035861508f6034a0b1c0a700350576108803305fd044e17781d5056d044625f84cb07f1026e29880010afa022407b81bf0f62026c110802b0c0501d603a82568213112c28f84770226085a036c09500da2402058c02502ba17c2057c6d502ee02c2011c0a700022054011810900be08d4057885905a22372059c11101650106088804082b704440f7415182221ee2048c1110121021e088808680fb044403e40098222002203ac11100e90216088808480f3044403c40a582220292035c11100d5053e088816280db0444036414982220aea0a3c111028d0086088802082870444311413d82221832097c1110b9904ae08882688153044405441298222155a08fc111040d046e088841680870444021411582221552089c1110715042e08884d281f304442af40f7822215e2078c111039103be08884a281db04442a040718b2e01c2075c003045d036e0ea80ba81ab1d9c069c0010cd50346078854707c614e2026c1110099013e088804e8183011c2dc40bd808e16aa037c001000619fa034c2e7023501364b980a70121011e02380c104ea0a0c140896707e6013403480bd0d9e209c069820d02121a9403782fb0cbd02f614080c1008e259c1f986c50d9e053c1ba87fe80d301a405e800101a1034e3ff87fd04be2012023c04703a1034606180cd80fe1b3a060c28107e60302061c33f025e02e2060c8f3070604a2020c2a1008102e600e81d0816f001c000814b0e7d02d621684db02e902ce03b815901fa02a2028c00700a102ae29b80d4800f000400340a5849a0922047c24d054d01e6015818a80e306c40ed406d833a10ea035c54b037501a60008007061500e601c82ac809f01a4101402f873601ac1ca401584de0bca003c007002a01c428089ed005e000c3fc879f00220fcc05584b7132a01b40278297035e0cca038c015000602ca036c9ed000608ac3cf801101560a4c02784b6802b00bc23e801508d208dc0178007000606cc006801b018601b428e85210452029417a406d805e001c16c80b500da27742348003000e00bc061801b05b202d4047806d02a2080417a8015001a01c4099804d016e27a435580790f6a07543fa812a816b001c01780c30036005400180b4816f001c16c801b005e030c00a800301da01e405ac9d7096e088c0fe82f480f3001c01780c30036000c036808f02a201fa026c0cd0ab900560268223002a006c00182ee809b11a411b802f000e02ec0d283a302d500564f68469043600543fc81a50446013200ac02f036611f43128079017627b400184690366087410c81ed05620bdc2a486190a2212dc00a85ba814b088c0d289d9015900be0528003005e02ce11584690006088c3d0402f8ff2001c05285010356113402380b5016604f4182814901761c54145810d005d02d6001879f096d02ce00380a50a0206ac22689ed000606cc05587150f3e004417e8293052e24dc4f485f901a210b418e81e4814b006c234821b014a02b40d281bd035611344f6800701760874059875f02661d9a059c00302a21524120813509b602ca052c1ab089a001c00189d90f62088c00d80b505ee02940a840b58356113400d87b113b2088c4f680070a92090409a84db014a02ce4cd827704d50296182815a809f06cc075828b060a0bf2003c007089611a40d9821b13da146c28f804f04c20e2c119801c809f27b42e684a7043a0912003c44b000611a40d984c10036001c10e8223023d001e234821b0036112c260851f0a36148c0d589ed000606cc4ec82450406268c19384a7060a09e40038015132a04b405b8247071608b43f680b30db1008e00e809500061e7c2c4801f804609c41ba801e8047008c4318209041e0dd4434402390ea0dd40a1401f90b2230c1068874803b00040538003003a08ac1f982230f3e1cfc4eb80230076007a011c6270216218c104837506c2246200fc04f06b5007600f808b003e007407c8778803b00043b9801f00061a9c02380a701560444052822307e627943ad82c508da181c0bc803b06b6036c219824f09d6045400e86d50ac2167c01140a580021dcc00186a70ec60c942a1819503f2164c2b5875b01de0fb4089402f816a03da00fc01f005e034c00080030d4e1d8c16b87730592186c3a9402f82ce007e00180010d4e007c3b181950ee2011c4be85930ad6061200fc0a707e6000400f87530446000c01782e90f3e1aac0f4873e805f000400f8753068e000c49d855b0d55007e0008767003e020401780c9082100be1a380a5005e226c1b58898805f000c01740a5824a007c00088150ecd007e12681a5065a000c00086d90182088c05380a50b561e7c2f0818d003e02e40ba81b70646220200fc24d0b5602941118551049a069419680030002190c06b801f0205063635588a903d2017a0c2c3e30ba504a64048375100d02c605888e4818b12341d38457026606341d58129018a02ec1a084b50a81) (ReplayFast.packedGroup 6 0x166c24f80c90976100c0b4870680730acc4be85930ad601bc0ca83e706da174a015c2b300de00ac02382df0dfe25f41f1859080570654165804a802300444e7401981ba039c01c8019022e0bda00cc03902ca039c009815901ba00ac4ee801900ee04ac07e82ee8073057c0b289af01ce004c0ac80dd0056028c00a803912ce018421e809906de01e401e86570cce19c40d381eb0aa6010405584fa80831fb41794039802a057c0ac80dd0146039c009802b050e00e4179810501fa0a841528101053a07ec03d806712ce01040f587c904b9010610a874f034e23ec32b40398aa2073c0af8159050e005406e8039093a041a01cc55102be05641438015002600ac03c80ff02ca004c3ec8719013a02041b385d0805f014c110401d890a00e200bc18100810036001800c8023029c048400d82fa021a004c009083e100c28784cd00ae11ec0088003001a07d43b1801d0d4e1cfc009831902361b643b98321068a0cf43b88595076615bc1ff8131037a01cc1e681568023143c0098671021e036423e83f88013002428780110006000420e84030d46005c3b0800b08a21c1c3a782cd126d005e00b80830022000c00086a30012010c3ac82bd088a00440008009002e020c021875900061a8c2b5802e8087143c0008043137a1da2021c00300021a8c06883450e9e1dbc0068618805f065c38340178022100c06a8017117200040a64017801203542018011012a00bc1c9813f02a20674021850f0f0205fc1ea8437002d00be2d385330ba1005e00b819d02162402008c00901aa1074201866f0a1e1214200802f0722152c07680130022133409684570a120eb42db85b90306022408c83c3028900be2a58524802312140504009801200043b684050106107400980648013004c06a84030cde19b424284050106002405d8509021a00bc05440098caa152c11280cb0022198c00485b90cca03b40df81b708e206a433440658006003c06a809500ca24dc2d383a9001614b42298489001a04b409a4065833a000c0078937001608ac3de80ac80bf1534005863e808f011c38840578a1e10242284053843a081428680ec808f000432d403789b60ff201ac003001608aa011c66f0c2a19aa008c73900021982005c00b008e16ac0e080c28017008c001801100ae02e404a822300ca10b404b8035001600da01ac0650046025c001842d0022015c05c8095044600d416d8037818e069a01ac003085a000402f805705e6038405f829b034d008e001801100ae02e404a822300ca000417180c70dd6000c0d380b509a100460618023006e01a401a8003002202e404a8013068201940d280e1024a029402984f702ea052449a834a80a700dc034812502060c0405240238006030c032800100be10b401182db01ca03844a788eb04da22a2011c0030002008c1794035818602e41a08065026625a40628035091227e4029802701ae02cc16d8003085a03d407083a50a460cba06bc013069502ce05c8133000600341794065800602cc11180b9064e0254032841b0f3e030a063c2ab08aa0eb2059c0c70295002e16d8013034a002c0598140818f029c00f4057814e015a04ec3a9056a0eb2034c2e501ad012604e86308047015c00380470026029c3cf80690172007c39c839f004600d40244023808e00dc00380a7003e09ec115822313ca093401186ea80d307440348047006e015c00380a7018e015c05382f90f3e0da40a2803b0091034e49b86f106fe24e2063c003000e007c21640a9821a086413e40a3814e045203ac24d00ea06ba04dc51b0a3e03bc084402f88b6078a007c00f05661304169841305b1003e1598647014600bc14b84150c8e038c004800f038601ec4c1402f882602a400980a30566191c05d82310012152c24380ed0c8e078c01781d501361daa004c00905b102a605182b3002a104c32382d90032003e002800f03a604da00cc19d135e004c00b801902dd028e1598647064902862a5850f0cf2002407640838c9e000436b4081878e05cc12c403d807a0282026c3ad03120f7201cc013058100be06d82ae802b00bc28d851f001203b4291801500260e340b7819d017603941a1402f8a36002407c822f0a36147c00480ed00260e3200ac51b0a3e002407680f908961fcc0408015094e057411740158a36147c00480ed01f2112c3f98081002600540888670802b146c28f800901da03e422587f3010601ec040802f00261304118822f033e0d0c10f8014805f146c28f800901da03e4009838d01d50026225802f009a06ac291800902de00e4051404d809a148c004884702de00bc25085370026189408f88c513a602a43af82988153148c00483a4809b148c004804d094214dc009851b033a05b40548477021222e41ce83a481530024291816f000e00e401780a3838e0e1c39c4009805e128400985230982031c0af81590056034c05180a9010202cc004870109d1034e02687bd005e128429b80130a36034c08483a70ce1034e017866e818f01343de8537018e04cc05c40c7805e031c22585230c06147c1188585033e0d0c0ec822e818f148c301804d005e128429b80130896147c23b8625023e0204041826701a604a44e0815b0b06031c11741298102067c4d940d384fe04a2026c4a10a6e004c291842b0f0222942338457078605bc1d081608073)) (q (ReplayFast.packedGroup 5 0xe1188001800a006c01a80010a021304000c0d30002002400180a706d2002c01482ab0432088c00f81868017000c1b48029015e0dcc147400788f603540038495075a004c0028049000a04ea003c0050002006c339802708ca00ec00984b502850016003847b0009001e003800f000b001c33780d5090a11e4009800d0016001437e81d0801b14c4046851d0a16143c28d825906aa0132005c0070cde11e423a854b01aa1214009807d01f2008c2848055017607c402b800d024604b2003c011002e03dc00080070016005c15b8605008a0da2008c00b000608ac00b8001000e0adc00e82f5002a1fd414d8010802b00040058003003a0bd400c8015045600843f6807f01e5008600388be803b005c00e823f002e1c6400ec51b0279006600080070016005c05d801300060bdc089814700060004003800b002e0adc17782a30afe0bda00ac00b0176024c001822b0332067400580bb012600040038017056e1c0419c8015000608ac11d8019029e0f3a00bc00b00b60304001822b016d004605d8509000e03a40228211006600fc036830b0199003e0098671045e08c41d5809f0a1212441a0839f08ce0e3c23e809b00e20b640f9802e801b003409081d0801b0034009800f0bda1254225812f08f601ac11980d4801f003c0068003002a0044018400f80060bb417082e70cba003400785a30346005c3a1801d031205c200ec2ed002e1d0c00182e105ce1974006800f0b4608942a981a3005600b408140178006003c0d180fb13be004c0aa8673069e144c310400d85ce003c2d182e1000600dc00682e7001e168c112855305da068c00184950062049c2f6801700ea17e40d38652801b0b9c00785a3044a0b8417681a3000600740fb80890b0a00340eb808504ae17e40d386f6803b0b9c00785a305c2068c00180210022054c24d806300b200740ee82570ccd0086001801303fe16bc05883ce801f0b9c1708003001e02f409080250062008401bc08f0cb90086176800f02420094018855300261254225806b08ea148c010811c806302f41128051003d003e23d80310006003c04440318182037c018402b81e20d64027400f882616bc06e817a80131964004805f0e05002601b800f066a000c40184830056017401b83350006002417b89368013003c35b840500121c3a007c3350006004c00780370e0e0c641158936806f01bc1f78047005701bc01b802b126e0f8c045870a806f0cd4037800305660b243d386b30df100ae03783ed00561c2c19a800304560acc2a3897d0b2a1c1c2d987090ada1adc14280370e1d00ae01c82b312fa164c2b58335000608ac037802b07c6) (ReplayFast.packedGroup 0 0x7000600143928001019d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15355 : (runProg 6 (evenMask 217) (s15355,get4 s15355 0) p15355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h36 h40 h48 h84 h86 h88 h94 h98 h104 h106 h108 h116 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u38 := (R u48 (R u40 (R u36 Z2041 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s15355 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6726 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1071 u86 86),Z2345,(R Z4202 u84 84)⟩,⟨⟨Z288,(R Z7042 u94 94),Z288,Z288⟩,Z1328,(R u127 Z2834 127),(R Z4935 u84 84)⟩,⟨⟨(R u79 Z555 79),(R (R Z7348 u94 94) u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1470,(R (R Z3121 u108 108) u116 116),(R Z5245 u84 84)⟩,⟨(R u79 Z747 79),(R u40 (R u36 Z1836 36) 40),Z3524,Z5994⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6768 u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1181,(R u48 (R Z2477 u47 47) 48),(R Z4290 u86 86)⟩,⟨⟨Z349,(R (R Z7125 u94 94) u116 116),Z349,Z349⟩,Z1375,(R u113 Z2940 113),(R Z5023 u38 38)⟩,⟨⟨Z605,(R (R Z7583 u94 94) u108 108),Z605,Z605⟩,Z1514,(R u126 (R u118 Z3217 118) 126),(R (R Z5331 u38 38) u86 86)⟩,⟨(R u79 Z789 79),(R u118 Z1960 118),Z3665,(R Z6126 u94 94)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6839 u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1265,(R u49 Z2544 49),(R (R Z4638 u39 39) u56 56)⟩,⟨⟨(R u65 Z449 65),(R Z7197 u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1402,(R u126 (R u106 Z3003 106) 126),(R Z5082 u86 86)⟩,⟨⟨(R u79 Z656 79),(R Z7681 u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u88 Z1650 88),(R u127 Z3263 127),(R (R Z5395 u39 39) u86 86)⟩,⟨(R (R Z911 u84 84) u86 86),(R u106 Z2169 106),Z3849,(R Z6338 u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6922 u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1299,(R u49 Z2719 49),(R (R (R Z4790 u8 8) u38 38) u86 86)⟩,⟨⟨(R u106 Z501 106),(R Z7248 u98 98),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1426,(R u127 Z3057 127),(R (R Z5196 u84 84) u86 86)⟩,⟨Z710,(R u40 (R u36 Z1819 36) 40),Z3380,(R (R Z5722 u38 38) u56 56)⟩,⟨Z972,(R u48 Z2248 48),(R (R Z4014 u8 8) u38 38),(R Z6554 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6745 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1081,(R u126 (R u106 Z2380 106) 126),(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R Z297 u86 86),Z7052,(R Z297 u86 86),(R Z297 u86 86)⟩,(R Z1335 u94 94),(R u127 Z2846 127),(R (R Z4943 u38 38) u86 86)⟩,⟨⟨Z565,(R Z7412 u94 94),Z565,Z565⟩,(R Z1494 u94 94),(R u63 Z3140 63),(R (R (R Z5289 u39 39) u56 56) u84 84)⟩,⟨(R u79 Z751 79),(R (R Z1894 u38 38) u39 39),Z3589,Z6030⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6790 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u88 Z1228 88),(R u113 Z2525 113),(R Z4334 u38 38)⟩,⟨⟨(R u88 Z393 88),(R (R Z7164 u108 108) u116 116),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1388,(R u113 Z2952 113),(R Z5044 u56 56)⟩,⟨⟨(R Z614 u108 108),(R (R Z7624 u108 108) u116 116),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3248 127),(R Z5350 u86 86)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2025 u104 104),Z3716,Z6186⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z6853 u116 116),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1286,(R u49 Z2551 49),(R Z4737 u8 8)⟩,⟨⟨Z459,(R Z7222 u108 108),Z459,Z459⟩,Z1406,(R u126 (R u106 Z3008 106) 126),Z5104⟩,⟨⟨(R u79 Z660 79),(R (R Z7702 u94 94) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 (R u126 Z3291 126) 127),Z5510⟩,⟨(R Z915 u86 86),(R (R u106 (R Z2184 u98 98) 106) u108 108),Z3864,Z6446⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6943 u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1303,(R u118 (R u113 Z2733 113) 118),(R (R Z4840 u8 8) u38 38)⟩,⟨⟨(R u106 Z505 106),(R Z7262 u116 116),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1433,Z3068,(R (R Z5203 u84 84) u86 86)⟩,⟨Z719,(R u40 (R u36 Z1823 36) 40),Z3432,(R (R Z5804 u38 38) u56 56)⟩,⟨Z979,Z2252,(R Z4056 u84 84),(R Z6584 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R u106 Z2392 106),(R Z4248 u84 84)⟩,⟨⟨(R u79 Z331 79),(R Z7102 u108 108),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1339 u94 94),(R u127 Z2852 127),Z4968⟩,⟨⟨Z589,(R (R Z7434 u94 94) u98 98),Z589,Z589⟩,Z1501,(R u127 (R u126 Z3154 126) 127),(R (R Z5310 u56 56) u84 84)⟩,⟨(R u15 Z761 15),Z1911,Z3615,Z6054⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z6818 u94 94),(R Z87 u98 98),(R Z87 u98 98)⟩,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u113 Z2529 113),(R Z4478 u38 38)⟩,⟨⟨(R u1 Z414 1),Z7176,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1393,(R u113 Z2958 113),(R Z5059 u84 84)⟩,⟨⟨Z618,(R (R Z7640 u94 94) u116 116),Z618,Z618⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3253 127),(R (R Z5370 u56 56) u86 86)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2108 u42 42),Z3756,Z6210⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6901,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1290,(R u49 Z2598 49),(R (R (R Z4768 u8 8) u84 84) u86 86)⟩,⟨⟨Z486,(R Z7228 u98 98),Z486,Z486⟩,Z1410,(R u63 Z3024 63),Z5136⟩,⟨⟨Z689,(R (R Z7726 u94 94) u108 108),Z689,Z689⟩,(R (R Z1737 u38 38) u42 42),(R u127 Z3297 127),(R Z5557 u38 38)⟩,⟨Z935,Z2189,Z3881,Z6490⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6982 u94 94) u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1307,(R u113 Z2744 113),(R (R (R Z4880 u8 8) u39 39) u56 56)⟩,⟨⟨(R u15 Z519 15),(R Z7296 u94 94),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1442 u84 84),Z3091,(R Z5211 u84 84)⟩,⟨(R Z723 u94 94),(R u36 Z1828 36),Z3463,(R (R Z5825 u39 39) u56 56)⟩,⟨Z986,Z2295,(R Z4122 u84 84),(R (R Z6678 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6761 u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u88 Z1156 88),(R u127 (R u79 Z2446 79) 127),(R Z4266 u86 86)⟩,⟨⟨(R u79 Z341 79),Z7109,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1366,Z2912,Z5000⟩,⟨⟨Z594,(R Z7458 u116 116),Z594,Z594⟩,Z1506,(R u127 Z3166 127),(R Z5316 u86 86)⟩,⟨(R u48 (R u15 Z768 15) 48),Z1920,Z3620,(R Z6090 u116 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6828,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1259,(R u113 Z2534 113),(R Z4522 u39 39)⟩,⟨⟨(R u65 Z440 65),(R Z7185 u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1398,(R u126 Z2992 126),(R Z5073 u86 86)⟩,⟨⟨(R u79 Z645 79),(R (R Z7649 u98 98) u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1629,(R u127 Z3258 127),(R (R (R Z5387 u38 38) u56 56) u86 86)⟩,⟨Z885,(R u106 Z2115 106),Z3823,Z6230⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z6914 u116 116),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,Z1295,(R u113 Z2635 113),(R (R (R Z4781 u8 8) u56 56) u84 84)⟩,⟨⟨(R u106 Z495 106),(R (R Z7238 u94 94) u98 98),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1414,(R u127 Z3049 127),(R (R Z5169 u39 39) u56 56)⟩,⟨⟨Z702,(R (R (R Z7760 u98 98) u108 108) u116 116),Z702,Z702⟩,(R Z1813 u100 100),Z3325,(R (R Z5622 u38 38) u56 56)⟩,⟨(R Z965 u84 84),(R Z2237 u108 108),(R Z3990 u8 8),(R Z6538 u98 98)⟩⟩,⟨⟨⟨Z277,(R Z7027 u108 108),Z277,Z277⟩,Z1318,(R u126 (R u118 Z2790 118) 126),(R Z4924 u84 84)⟩,⟨⟨(R u79 Z544 79),(R Z7333 u98 98),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1447,Z3110,(R (R Z5232 u56 56) u84 84)⟩,⟨(R u79 Z742 79),(R u36 Z1832 36),Z3493,Z5962⟩,⟨Z1045,Z2327,Z4146,Z6714⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6728 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1072 u86 86),Z2348,(R Z4206 u84 84)⟩,⟨⟨Z291,(R Z7043 u98 98),Z291,Z291⟩,Z1329,(R u127 Z2837 127),(R Z4938 u86 86)⟩,⟨⟨(R u79 Z556 79),(R (R Z7350 u94 94) u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1471,(R (R Z3122 u108 108) u116 116),(R (R Z5265 u56 56) u84 84)⟩,⟨(R u79 Z748 79),(R u40 (R u36 Z1837 36) 40),Z3553,(R Z6012 u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6774 u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u88 Z1216 88),(R u49 Z2510 49),(R Z4294 u86 86)⟩,⟨⟨(R u88 Z382 88),(R Z7127 u94 94),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1376,(R u113 Z2943 113),(R (R Z5026 u38 38) u56 56)⟩,⟨⟨Z608,(R (R Z7585 u94 94) u116 116),Z608,Z608⟩,Z1517,(R u126 (R u118 Z3220 118) 126),(R (R Z5337 u56 56) u86 86)⟩,⟨(R u79 Z790 79),(R u118 Z1970 118),Z3668,(R Z6130 u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6843 u98 98) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1282,(R u49 Z2545 49),(R (R Z4640 u39 39) u56 56)⟩,⟨⟨(R u65 Z450 65),(R Z7199 u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1403,(R u126 Z3004 126),(R (R Z5085 u56 56) u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z7688 u94 94) u98 98),(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1655 u94 94),(R u63 (R u48 Z3270 48) 63),(R Z5406 u86 86)⟩,⟨(R (R Z912 u84 84) u86 86),(R u106 Z2172 106),Z3854,(R Z6410 u98 98)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6929 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1300,(R u118 (R u113 Z2727 113) 118),(R (R Z4804 u8 8) u38 38)⟩,⟨⟨Z502,(R (R Z7252 u98 98) u108 108),Z502,Z502⟩,Z1427,(R u127 Z3061 127),(R (R Z5197 u84 84) u86 86)⟩,⟨Z712,(R u36 Z1820 36),Z3412,(R (R Z5729 u39 39) u56 56)⟩,⟨Z973,(R u48 Z2249 48),(R (R Z4016 u8 8) u38 38),(R (R Z6558 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6748,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1082,(R u106 Z2381 106),(R (R Z4222 u39 39) u84 84)⟩,⟨⟨(R Z298 u86 86),(R Z7058 u98 98),(R Z298 u86 86),(R Z298 u86 86)⟩,(R Z1336 u94 94),(R u127 Z2847 127),(R (R Z4944 u39 39) u86 86)⟩,⟨⟨Z579,(R Z7424 u98 98),Z579,Z579⟩,(R Z1495 u94 94),(R u127 (R u126 Z3151 126) 127),(R (R Z5300 u56 56) u84 84)⟩,⟨(R u79 Z752 79),(R Z1896 u38 38),Z3591,Z6034⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6808 u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u113 Z2526 113),(R Z4358 u56 56)⟩,⟨⟨(R u88 Z396 88),(R Z7166 u108 108),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1389,(R u113 Z2953 113),Z5045⟩,⟨⟨(R Z615 u108 108),(R Z7626 u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3249 127),(R (R Z5360 u56 56) u86 86)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z2027 u104 104),Z3719,(R Z6190 u94 94)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6875 u108 108) u116 116),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1287,(R u118 (R u113 Z2572 113) 118),(R Z4749 u8 8)⟩,⟨⟨Z471,(R Z7224 u116 116),Z471,Z471⟩,Z1407,(R u126 Z3009 126),Z5115⟩,⟨⟨Z669,(R (R Z7709 u94 94) u116 116),Z669,Z669⟩,(R u113 (R u65 Z1701 65) 113),(R u127 (R u126 Z3292 126) 127),(R Z5512 u38 38)⟩,⟨Z917,(R (R u106 (R Z2186 u98 98) 106) u108 108),Z3866,(R Z6454 u98 98)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6972 u98 98),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1304,(R u113 Z2738 113),(R (R (R Z4868 u8 8) u38 38) u39 39)⟩,⟨⟨Z506,(R (R Z7284 u108 108) u116 116),Z506,Z506⟩,Z1436,Z3085,(R (R (R Z5205 u56 56) u84 84) u86 86)⟩,⟨(R Z720 u94 94),(R u40 (R u36 Z1824 36) 40),Z3434,(R Z5805 u38 38)⟩,⟨Z980,(R u48 (R u36 Z2259 36) 48),(R Z4058 u86 86),(R Z6590 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6753 u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1141,(R u126 (R u106 Z2393 106) 126),(R Z4258 u86 86)⟩,⟨⟨(R u79 Z334 79),(R Z7104 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1340 u94 94),Z2855,Z4973⟩,⟨⟨Z590,(R (R Z7439 u94 94) u108 108),Z590,Z590⟩,Z1502,(R u127 Z3162 127),(R Z5313 u86 86)⟩,⟨(R u48 (R u15 Z762 15) 48),Z1912,Z3616,(R Z6058 u94 94)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6819 u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,(R u113 Z2530 113),(R Z4482 u39 39)⟩,⟨⟨(R u1 Z415 1),(R Z7177 u94 94),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1394,Z2965,(R Z5061 u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z7642 u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3254 127),(R Z5371 u86 86)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u106 Z2110 106),Z3762,(R Z6214 u108 108)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6905,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1292,(R u113 Z2632 113),(R (R Z4770 u8 8) u84 84)⟩,⟨⟨(R u106 Z489 106),(R Z7233 u108 108),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1411,(R u63 Z3025 63),(R Z5145 u56 56)⟩,⟨⟨Z690,(R (R Z7731 u94 94) u116 116),Z690,Z690⟩,Z1765,(R u127 Z3299 127),(R (R Z5563 u39 39) u56 56)⟩,⟨Z960,(R Z2214 u47 47),Z3883,(R (R Z6494 u94 94) u98 98)⟩⟩,⟨⟨⟨Z247,(R (R Z6987 u94 94) u108 108),Z247,Z247⟩,Z1308,(R u113 Z2745 113),Z4919⟩,⟨⟨(R u15 Z531 15),(R Z7304 u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1444 u84 84),Z3094,(R Z5222 u84 84)⟩,⟨(R u15 Z727 15),(R u40 (R u36 Z1829 36) 40),Z3465,(R (R Z5835 u39 39) u56 56)⟩,⟨Z990,Z2300,(R Z4126 u86 86),(R (R Z6680 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6763,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u88 Z1158 88),(R u127 (R u79 Z2447 79) 127),(R Z4270 u86 86)⟩,⟨⟨(R u79 Z343 79),(R Z7115 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1369,(R u49 Z2920 49),(R Z5009 u56 56)⟩,⟨⟨Z599,(R Z7567 u94 94),Z599,Z599⟩,Z1508,(R u126 (R u118 Z3208 118) 126),(R Z5327 u86 86)⟩,⟨(R u79 Z785 79),Z1922,Z3637,Z6098⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6829 u94 94) u98 98),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1260,(R u113 Z2536 113),(R Z4542 u56 56)⟩,⟨⟨(R u65 Z441 65),Z7187,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1399,(R u106 Z2994 106),(R Z5074 u86 86)⟩,⟨⟨(R u79 Z646 79),(R Z7655 u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1630 u24 24),(R u127 Z3259 127),(R (R Z5388 u38 38) u86 86)⟩,⟨Z887,(R u106 Z2116 106),Z3842,(R Z6254 u98 98)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6917,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1296,(R u113 Z2636 113),(R (R Z4782 u8 8) u84 84)⟩,⟨⟨Z497,(R (R Z7243 u94 94) u108 108),Z497,Z497⟩,Z1421,(R u127 Z3050 127),(R (R Z5193 u84 84) u86 86)⟩,⟨⟨Z704,(R (R Z7767 u98 98) u116 116),Z704,Z704⟩,(R Z1814 u100 100),Z3326,(R (R Z5629 u39 39) u56 56)⟩,⟨(R Z966 u84 84),(R Z2238 u108 108),(R Z3994 u8 8),(R Z6546 u98 98)⟩⟩,⟨⟨⟨Z282,(R (R Z7028 u108 108) u116 116),Z282,Z282⟩,Z1322,(R u126 (R u118 Z2793 118) 126),(R Z4926 u84 84)⟩,⟨⟨(R u79 Z545 79),(R Z7338 u108 108),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1452,(R (R Z3118 u108 108) u116 116),(R Z5235 u84 84)⟩,⟨(R u79 Z743 79),(R u36 Z1833 36),Z3495,Z5982⟩,⟨Z1048,Z2339,(R Z4178 u56 56),Z6715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6730,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1074 u86 86),(R u48 Z2352 48),(R Z4210 u84 84)⟩,⟨⟨(R Z294 u86 86),(R Z7048 u108 108),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1330,(R u127 Z2840 127),(R Z4939 u86 86)⟩,⟨⟨(R u79 Z557 79),(R (R Z7359 u98 98) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1490,(R (R Z3123 u108 108) u116 116),(R Z5266 u84 84)⟩,⟨(R u79 Z749 79),(R u36 Z1838 36),Z3557,(R Z6018 u116 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6776 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u88 Z1217 88),(R u49 Z2511 49),(R (R Z4302 u56 56) u86 86)⟩,⟨⟨(R u88 Z385 88),(R (R Z7134 u98 98) u116 116),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1377,(R u113 Z2946 113),(R Z5027 u38 38)⟩,⟨⟨Z612,(R Z7587 u94 94),Z612,Z612⟩,(R u63 (R u15 Z1563 15) 63),(R u126 (R Z3226 u94 94) 126),(R Z5340 u86 86)⟩,⟨(R u79 Z792 79),(R (R Z1972 u98 98) u104 104),Z3697,Z6166⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6845 u98 98) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1283,(R u49 Z2549 49),(R (R Z4734 u8 8) u84 84)⟩,⟨⟨(R u65 Z452 65),Z7215,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1404,(R u106 Z3005 106),(R Z5086 u86 86)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3271 63),(R (R Z5415 u56 56) u86 86)⟩,⟨(R (R Z913 u84 84) u86 86),(R u106 Z2181 106),Z3860,(R Z6430 u108 108)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6936 u98 98),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1301,(R u118 (R u113 Z2731 113) 118),(R (R Z4817 u8 8) u38 38)⟩,⟨⟨(R u106 Z503 106),(R (R Z7254 u98 98) u116 116),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1430,(R u127 Z3062 127),(R (R (R Z5200 u39 39) u84 84) u86 86)⟩,⟨Z715,(R u36 Z1821 36),Z3417,(R Z5750 u56 56)⟩,⟨Z974,(R u36 Z2250 36),(R (R Z4018 u8 8) u39 39),(R (R Z6560 u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6749,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1084,(R u126 Z2384 126),(R Z4234 u84 84)⟩,⟨⟨(R Z299 u86 86),(R Z7071 u94 94),(R Z299 u86 86),(R Z299 u86 86)⟩,(R Z1337 u94 94),(R u127 Z2849 127),(R Z4946 u86 86)⟩,⟨⟨Z581,(R Z7429 u108 108),Z581,Z581⟩,(R Z1496 u94 94),(R u127 (R u126 Z3152 126) 127),(R Z5301 u84 84)⟩,⟨(R u79 Z754 79),Z1899,Z3613,Z6042⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6815 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u113 Z2527 113),Z4374⟩,⟨⟨(R Z401 u104 104),Z7173,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1390,(R u113 Z2955 113),(R Z5054 u56 56)⟩,⟨⟨(R Z616 u108 108),(R Z7631 u116 116),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z3250 127),(R Z5361 u86 86)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z2028 u104 104),Z3722,(R Z6194 u98 98)⟩⟩,⟨⟨⟨Z172,(R Z6882 u116 116),Z172,Z172⟩,Z1288,(R u118 (R u113 Z2574 113) 118),(R (R Z4752 u8 8) u86 86)⟩,⟨⟨(R Z483 u42 42),Z7226,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1408,(R u126 (R u106 Z3010 106) 126),Z5127⟩,⟨⟨Z671,(R (R Z7723 u94 94) u108 108),Z671,Z671⟩,(R u113 (R u65 Z1704 65) 113),(R u127 (R u126 Z3294 126) 127),Z5521⟩,⟨Z922,(R u106 (R Z2187 u98 98) 106),Z3875,(R Z6474 u108 108)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6977 u108 108),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1305,(R u113 Z2739 113),(R (R Z4871 u8 8) u38 38)⟩,⟨⟨Z512,(R Z7286 u108 108),Z512,Z512⟩,Z1439,Z3086,(R (R Z5206 u84 84) u86 86)⟩,⟨(R Z721 u94 94),(R u40 (R u36 Z1825 36) 40),Z3437,(R (R Z5808 u38 38) u56 56)⟩,⟨Z984,(R u48 (R u36 Z2260 36) 48),Z4080,(R Z6592 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6754 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1142,(R u126 Z2394 126),(R Z4259 u86 86)⟩,⟨⟨(R u79 Z335 79),Z7106,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1343,(R u118 (R u88 Z2889 88) 118),Z4980⟩,⟨⟨Z591,(R (R Z7441 u94 94) u116 116),Z591,Z591⟩,Z1503,(R u127 Z3163 127),(R Z5314 u86 86)⟩,⟨(R u15 Z764 15),Z1918,Z3618,(R Z6062 u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6824 u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1236,(R u113 Z2531 113),(R Z4502 u56 56)⟩,⟨⟨(R u65 Z434 65),(R Z7178 u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1395,(R Z2987 u62 62),(R Z5062 u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z7643 u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1606,(R u127 Z3256 127),(R (R (R Z5382 u38 38) u39 39) u86 86)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u106 Z2112 106),Z3763,Z6218⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z6907 u98 98),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1293,(R u113 Z2633 113),(R (R (R Z4775 u8 8) u38 38) u84 84)⟩,⟨⟨Z491,(R Z7235 u116 116),Z491,Z491⟩,Z1412,(R u63 Z3037 63),Z5146⟩,⟨⟨Z691,(R (R Z7736 u98 98) u108 108),Z691,Z691⟩,Z1808,Z3317,(R Z5584 u56 56)⟩,⟨Z961,Z2230,(R (R Z3982 u8 8) u84 84),(R Z6534 u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6989 u94 94) u116 116),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1316,(R u126 (R u118 Z2781 118) 126),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R u79 Z539 79),(R Z7321 u94 94),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1445 u84 84),Z3096,(R Z5224 u84 84)⟩,⟨(R u15 Z731 15),(R u40 (R u36 Z1830 36) 40),Z3488,(R Z5860 u56 56)⟩,⟨Z1025,(R Z2319 u47 47),Z4134,(R Z6686 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6764,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u88 Z1159 88),(R u48 (R u40 Z2465 40) 48),(R (R Z4278 u38 38) u86 86)⟩,⟨⟨(R u79 Z344 79),Z7117,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1370,(R u49 Z2921 49),Z5010⟩,⟨⟨Z602,(R Z7575 u116 116),Z602,Z602⟩,Z1511,(R u126 (R u118 Z3211 118) 126),(R Z5328 u86 86)⟩,⟨(R u79 Z786 79),Z1923,Z3639,Z6102⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6834 u94 94) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1262,(R u113 Z2540 113),Z4548⟩,⟨⟨(R u65 Z446 65),(R Z7191 u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1400,(R u126 (R u106 Z2997 106) 126),(R Z5075 u86 86)⟩,⟨⟨(R u79 Z647 79),(R Z7657 u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1631 u24 24),(R u127 Z3260 127),(R (R Z5391 u39 39) u86 86)⟩,⟨Z888,Z2135,Z3847,(R Z6274 u108 108)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6920,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1297,(R Z2645 u116 116),(R (R Z4785 u8 8) u86 86)⟩,⟨⟨(R u106 Z498 106),(R (R Z7245 u94 94) u116 116),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1423,(R u127 Z3051 127),(R (R Z5194 u84 84) u86 86)⟩,⟨⟨Z706,(R (R Z7788 u108 108) u116 116),Z706,Z706⟩,(R Z1815 u100 100),Z3357,(R Z5660 u56 56)⟩,⟨(R Z967 u84 84),(R Z2240 u108 108),(R Z3998 u8 8),(R (R Z6550 u98 98) u108 108)⟩⟩,⟨⟨⟨Z284,Z7040,Z284,Z284⟩,Z1323,(R u126 (R u118 Z2796 118) 126),(R Z4931 u84 84)⟩,⟨⟨(R u79 Z550 79),(R Z7340 u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1456,(R Z3119 u116 116),(R Z5236 u84 84)⟩,⟨(R u79 Z744 79),(R u36 Z1834 36),Z3496,(R Z5990 u98 98)⟩,⟨Z1063,Z2342,(R (R Z4190 u84 84) u86 86),Z6718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6738 u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1075,(R u106 Z2379 106),(R Z4212 u84 84)⟩,⟨⟨(R Z296 u86 86),(R Z7050 u116 116),(R Z296 u86 86),(R Z296 u86 86)⟩,Z1334,(R u127 Z2841 127),(R Z4941 u86 86)⟩,⟨⟨Z562,(R (R Z7389 u108 108) u116 116),Z562,Z562⟩,Z1492,Z3124,(R (R (R Z5282 u38 38) u56 56) u84 84)⟩,⟨(R u79 Z750 79),Z1871,Z3575,(R Z6020 u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6783 u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u88 Z1218 88),(R u49 Z2524 49),(R Z4306 u86 86)⟩,⟨⟨(R u88 Z391 88),(R Z7163 u108 108),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1382,(R u113 Z2947 113),(R (R Z5033 u39 39) u56 56)⟩,⟨⟨(R Z613 u108 108),(R (R Z7594 u98 98) u116 116),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u63 (R u15 Z1569 15) 63),(R u63 (R Z3247 u47 47) 63),(R Z5341 u86 86)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z2024 u104 104),Z3701,Z6174⟩⟩,⟨⟨⟨Z141,(R Z6851 u108 108),Z141,Z141⟩,Z1285,(R u49 Z2550 49),(R (R Z4735 u8 8) u86 86)⟩,⟨⟨Z455,(R Z7216 u94 94),Z455,Z455⟩,Z1405,(R u106 Z3007 106),Z5103⟩,⟨⟨(R u79 Z659 79),(R (R Z7700 u94 94) u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u49 (R u1 Z1678 1) 49),(R u63 (R u48 Z3274 48) 63),(R Z5422 u38 38)⟩,⟨(R Z914 u84 84),(R (R u106 (R Z2183 u98 98) 106) u108 108),Z3861,(R Z6438 u116 116)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6941 u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1302,(R u118 (R u113 Z2732 113) 118),(R (R Z4818 u8 8) u39 39)⟩,⟨⟨(R u106 Z504 106),(R Z7256 u98 98),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1432,(R u127 Z3063 127),(R (R Z5202 u84 84) u86 86)⟩,⟨(R Z718 u94 94),(R u36 Z1822 36),Z3418,(R (R (R Z5793 u38 38) u39 39) u56 56)⟩,⟨Z978,(R u36 Z2251 36),(R (R Z4040 u8 8) u56 56),(R Z6566 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6751,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1093,(R u126 (R u106 Z2391 106) 126),(R (R Z4242 u56 56) u84 84)⟩,⟨⟨(R u79 Z328 79),(R Z7096 u94 94),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1338,(R u127 Z2850 127),(R Z4950 u86 86)⟩,⟨⟨Z588,(R Z7431 u116 116),Z588,Z588⟩,(R Z1497 u94 94),(R u127 (R u126 Z3153 126) 127),(R (R Z5304 u56 56) u84 84)⟩,⟨(R u79 Z757 79),Z1901,Z3614,Z6050⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6817,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u113 Z2528 113),Z4470⟩,⟨⟨Z406,Z7175,Z406,Z406⟩,Z1392,(R u113 Z2956 113),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R Z617 u108 108),(R (R Z7638 u94 94) u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3252 127),(R (R Z5364 u38 38) u86 86)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2029,Z3739,Z6202⟩⟩,⟨⟨⟨Z178,(R Z6896 u108 108),Z178,Z178⟩,Z1289,(R u113 Z2576 113),(R (R Z4759 u8 8) u38 38)⟩,⟨⟨(R Z484 u42 42),(R Z7227 u94 94),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1409,Z3018,(R Z5135 u56 56)⟩,⟨⟨Z688,(R (R (R Z7724 u94 94) u108 108) u116 116),Z688,Z688⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3295 127),(R (R Z5556 u38 38) u56 56)⟩,⟨Z934,(R (R u106 (R Z2188 u98 98) 106) u108 108),Z3880,(R Z6482 u116 116)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6979 u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1306,(R u113 Z2743 113),(R (R (R Z4873 u8 8) u38 38) u56 56)⟩,⟨⟨(R u15 Z518 15),(R Z7291 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1441 u84 84),Z3087,(R Z5210 u84 84)⟩,⟨(R Z722 u94 94),(R u36 Z1826 36),Z3456,(R (R Z5814 u38 38) u56 56)⟩,⟨Z985,(R u48 Z2261 48),Z4116,Z6670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6759 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1145,(R u127 (R u79 Z2443 79) 127),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z340 79),(R Z7107 u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1364,(R u118 (R u88 Z2900 88) 118),Z4989⟩,⟨⟨Z593,(R (R Z7450 u98 98) u116 116),Z593,Z593⟩,Z1505,(R u127 Z3165 127),(R Z5315 u86 86)⟩,⟨(R u48 (R u15 Z765 15) 48),Z1919,Z3619,Z6086⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6826 u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1247,(R u113 Z2533 113),(R Z4518 u38 38)⟩,⟨⟨(R u65 Z437 65),(R Z7183 u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1396,(R (R Z2990 u42 42) u62 62),(R (R Z5070 u56 56) u84 84)⟩,⟨⟨(R u15 Z634 15),(R (R Z7647 u98 98) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1627 u24 24),(R u127 Z3257 127),(R (R Z5384 u38 38) u86 86)⟩,⟨Z875,(R u106 Z2113 106),Z3765,(R Z6222 u116 116)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z6912 u108 108),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1294,(R u113 Z2634 113),(R (R (R Z4776 u8 8) u39 39) u84 84)⟩,⟨⟨(R u106 Z492 106),Z7237,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1413,(R u127 Z3045 127),(R (R Z5162 u38 38) u56 56)⟩,⟨⟨Z692,(R (R Z7738 u98 98) u116 116),Z692,Z692⟩,(R Z1812 u100 100),Z3324,Z5606⟩,⟨(R Z964 u84 84),(R Z2236 u108 108),(R (R Z3986 u8 8) u86 86),(R Z6536 u98 98)⟩⟩,⟨⟨⟨Z275,(R (R Z6998 u98 98) u116 116),Z275,Z275⟩,Z1317,(R u126 (R u118 Z2787 118) 126),(R Z4923 u84 84)⟩,⟨⟨(R u79 Z543 79),(R Z7332 u94 94),(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1446 u84 84),Z3101,(R (R Z5226 u38 38) u84 84)⟩,⟨(R (R u15 Z741 15) u47 47),(R u40 (R u36 Z1831 36) 40),Z3491,Z5958⟩,⟨Z1038,Z2326,Z4142,(R Z6706 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6767,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u88 Z1162 88),(R u48 (R u40 Z2469 40) 48),(R (R Z4282 u39 39) u86 86)⟩,⟨⟨(R u79 Z346 79),(R (R Z7123 u94 94) u108 108),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1371,(R u49 Z2932 49),(R (R Z5021 u38 38) u39 39)⟩,⟨⟨Z603,Z7577,Z603,Z603⟩,Z1512,(R u126 (R u118 Z3214 118) 126),(R Z5329 u86 86)⟩,⟨(R u79 Z787 79),(R u118 Z1958 118),Z3641,Z6118⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6836 u94 94) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1264,(R u49 Z2543 49),(R (R Z4592 u38 38) u39 39)⟩,⟨⟨(R u65 Z447 65),(R Z7192 u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1401,(R u126 Z2998 126),(R Z5076 u86 86)⟩,⟨⟨(R u79 Z648 79),(R (R Z7679 u108 108) u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u88 Z1649 88),(R u127 Z3261 127),(R (R (R Z5394 u39 39) u56 56) u86 86)⟩,⟨Z889,(R u106 Z2168 106),Z3848,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6921 u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1298,(R u36 Z2667 36),(R (R Z4787 u8 8) u86 86)⟩,⟨⟨(R u106 Z500 106),(R Z7247 u94 94),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1424,(R u127 Z3056 127),(R (R Z5195 u84 84) u86 86)⟩,⟨Z708,Z1817,Z3375,Z5661⟩,⟨Z969,(R u48 (R u36 Z2247 36) 48),(R Z4002 u8 8),(R (R Z6552 u98 98) u108 108)⟩⟩,⟨⟨⟨Z286,Z7041,Z286,Z286⟩,Z1324,(R u118 (R Z2802 u86 86) 118),(R (R Z4934 u56 56) u84 84)⟩,⟨⟨(R u79 Z551 79),(R (R Z7343 u94 94) u98 98),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1465,(R Z3120 u108 108),(R (R Z5244 u56 56) u84 84)⟩,⟨(R u79 Z745 79),(R u40 (R u36 Z1835 36) 40),Z3521,(R Z5992 u98 98)⟩,⟨(R Z1070 u86 86),Z2344,(R Z4198 u84 84),(R Z6721 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15355 ok15355)
