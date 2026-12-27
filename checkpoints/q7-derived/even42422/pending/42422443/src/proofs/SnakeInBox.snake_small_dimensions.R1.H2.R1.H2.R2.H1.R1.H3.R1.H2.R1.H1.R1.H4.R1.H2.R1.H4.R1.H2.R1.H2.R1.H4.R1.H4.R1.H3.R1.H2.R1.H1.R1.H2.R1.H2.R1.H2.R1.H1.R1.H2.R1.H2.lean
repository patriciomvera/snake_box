import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s36489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 801731997163995174) (lf 57349)) (node (lf 1269911) (lf 1116998268757762112) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 9150422825756193669166) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 13557555274) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454791) (lf 3244363) (lf 1098986069003108400) (lf 92918464454791)) (node (lf 31338833174537) (lf 8264925050528321617936) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 8043744292016778559552) (lf 59928551710789) (lf 59928551710789)) (node (lf 909359) (lf 93467615510536) (lf 909359) (lf 909359))) (node (node (lf 44533509398537) (lf 3187075) (lf 13153992772) (lf 44533509398537)) (node (lf 4362477615) (lf 8264961083723387158552) (lf 4362477615) (lf 4362477615)) (node (lf 8929206032956583854226) (lf 1098983321566609416) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 8117396131735627300876) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642887) (lf 119859854393372) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 136347495530524) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555817037) (lf 12819152934) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056879) (lf 134150351650836) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1204363) (lf 3227941) (lf 1098969576328790054) (lf 1204363)) (node (lf 4362346513) (lf 981902377450422358) (lf 4362346513) (lf 4362346513)) (node (lf 56630687948871) (lf 8043735274921919152174) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 1062964973599031378) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3391829) (lf 15838576688) (lf 1138699)) (node (lf 128104447402121) (lf 8043645186436697161744) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 1008926169741606988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380159482921549872) (lf 9127297032) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 3422724115) (lf 878297594512916496) (lf 8707908145663846449220) (lf 3422724115)) (node (lf 16308953267) (lf 1116976278525280280) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785989) (lf 9396019212) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 1098955282677628940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094446217) (lf 1008898686447255592) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622825) (lf 7822203205952626606120) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 12818448432) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 5369102372) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 11409162282) (lf 4630814725)) (node (lf 1466531) (lf 7600743184681767469072) (lf 1466531) (lf 1466531)) (node (lf 15637995657) (lf 8265105215404137693238) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 1044956066809110620) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944059559941) (lf 3408225) (lf 891813886658396216) (lf 15944059559941)) (node (lf 12550758539) (lf 8043744265628499492880) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 9150593986731289870426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 9003056017858387312648) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 756694357796782104) (lf 15570108496) (lf 15944596496403)) (node (lf 16376070292) (lf 954855485616750620) (lf 16376070292) (lf 16376070292)) (node (lf 1761367) (lf 945837291984273428) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 81367887380500) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627467) (lf 878307492667850806) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 7600923341861002149928) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214564941984) (lf 105015709139000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018081) (lf 107757508788260) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 1062950674377408560) (lf 13355786375)) (node (lf 127004935774343) (lf 6715371526736136437776) (lf 127004935774343) (lf 127004935774343)) (node (lf 99740291179273090748661770) (lf 8265105217603160948794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 7231790284410349322248) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3285391) (lf 13153894460) (lf 9731956875)) (node (lf 25841409253391) (lf 756688305382555672) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757764691) (lf 860288693024784392) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007283) (lf 828739301008605196) (lf 2007283) (lf 2007283))) (node (node (lf 954846693886673028) (lf 1116999920173121560) (lf 134155988795496) (lf 954846693886673028)) (node (lf 100617327796375) (lf 1116992771199516700) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 108864469516324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 105564055633984) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 8043744278822639026216) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1044942878508122180) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 14764703780) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 7453367402570055188518) (lf 155655)) (node (lf 1564823) (lf 117658683621452) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 7896071250339426730030) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1044946171204460618) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342520455) (lf 3490125) (lf 990902974870536240) (lf 11342520455)) (node (lf 26940786647049) (lf 7822239221555506102288) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 9150593972437638709312) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 909801896485978120) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 1098986069003206724) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 864774696439644184) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045651) (lf 76972189581324) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 107761535320076) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 783718705078321192) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 981901273039798300) (lf 12416639129) (lf 12416639129)) (node (lf 51133398229021) (lf 882810541734133802) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 882796790993436708) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597587) (lf 3162407) (lf 127554489745446) (lf 1597587)) (node (lf 12953329817) (lf 1008926174237950042) (lf 12953329817) (lf 12953329817)) (node (lf 12027736546106338197510) (lf 8265123225404600696878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 14764728412) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3424599) (lf 11946033202) (lf 5033517067)) (node (lf 127554691580040) (lf 954842291477512208) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 8043744299713359953998) (lf 1695823) (lf 1695823)) (node (lf 13577380158383141290032) (lf 107761266884616) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 5570453523) (lf 864780748316999696) (lf 945866977925791818) (lf 5570453523)) (node (lf 133603213631667) (lf 8265096191712208519192) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 1044912086343999500) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164280) (lf 129751768203276) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828750302635278484) (lf 837765199141748782) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136902151184537) (lf 6863008542915004121128) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843423) (lf 1826864) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 11945787428) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 97860561813552) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 9150269686876188377104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127556637982856) (lf 7822284280641524072506) (lf 127556637982856) (lf 127556637982856)) (node (lf 1117020816129425576) (lf 1099005865245966440) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887797112474035109892) (lf 3514795) (lf 111063023042616) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 756688302966538264) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465229) (lf 1564767) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 747674506507878412) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 878301993096364056) (lf 1098999263142838352) (lf 46731190542357)) (node (lf 65424767508519) (lf 1116985074618007580) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 990873288258060308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332443) (lf 990873288056373268) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944730714125) (lf 1116999922186387510) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 8265006128515753967656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942181) (lf 1098983324787834936) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 1098986069003108388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 491568) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 7600815242275805528080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 954868679756578880) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 74770012209160) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3482023) (lf 655420) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 6715398552731947221016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092925651) (lf 909832137216704520) (lf 133605092925651) (lf 133605092925651)) (node (lf 2040053) (lf 76971183046668) (lf 2040053) (lf 2040053))) (node (node (lf 3691192343) (lf 107213658325020) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 1116994970222805020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 115461539381284) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985325) (lf 945837291111841812) (lf 17248985325) (lf 17248985325))) (node (node (lf 778273) (lf 954868679756480547) (lf 778273) (lf 778273)) (node (lf 35738222010417) (lf 9150566937645734903848) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1062977062656868388) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8707745999584586399782) (lf 1138821)) (node (lf 1318945) (lf 136350381572172) (lf 1318945) (lf 1318945)) (node (lf 11953940565911115702338) (lf 954858784151928878) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892455) (lf 778320) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325701) (lf 3539279) (lf 655408) (lf 92919001325701)) (node (lf 57727112224777) (lf 837748700628860944) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625501773) (lf 1008919572671742028) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449976937) (lf 1098953083654111240) (lf 7449976937) (lf 7449976937))) (node (node (lf 88520417976457) (lf 3506559) (lf 9002956971651933814852) (lf 88520417976457)) (node (lf 63225878470707) (lf 8043645190834743672856) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 76972189777932) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 909804095912099852) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330320810210796666888) (lf 864783491727163427) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136902151184567) (lf 1117010363385823260) (lf 136902151184567) (lf 136902151184567)) (node (lf 51132995575837) (lf 11409285162) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 93461709930532) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 93462515286058) (lf 1409359877)) (node (lf 15101075617) (lf 1117015865977405536) (lf 15101075617) (lf 15101075617)) (node (lf 13893165191) (lf 7822284278442500816950) (lf 13893165191) (lf 13893165191)) (node (lf 7047274537) (lf 15570108511) (lf 7047274537) (lf 7047274537))) (node (node (lf 13624254603) (lf 3359067) (lf 12348522552) (lf 13624254603)) (node (lf 1400875) (lf 1116971880478769168) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9150593980134220103758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332435) (lf 990866690986868744) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161191059) (lf 954870333050617872) (lf 1098989367538090058) (lf 14161191059)) (node (lf 12416606357) (lf 8265123213309972791320) (lf 12416606357) (lf 12416606357)) (node (lf 134705007206549) (lf 105013292957716) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554745) (lf 81369229459476) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 954858789453594670) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 8264961092519480180776) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 134153237332016) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 1044936275599491108) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3178813) (lf 882806686598234160) (lf 1105927)) (node (lf 30239724199943) (lf 864770297587531792) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 954865381221695546) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 6789032397843495747592) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3228003) (lf 12348686392) (lf 1171471)) (node (lf 15839084684) (lf 83567984214040) (lf 15839084684) (lf 15839084684)) (node (lf 5436465169) (lf 860268901815189512) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039932162132) (lf 882782497342259212) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 10182981046450943836164) (lf 878307490654584856) (lf 134154512400466) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 95662612267036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 1062930883168428052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056435) (lf 8707691946493453205524) (lf 2056435) (lf 2056435))) (node (node (lf 51129237020685) (lf 102265520750650) (lf 51129237020685) (lf 51129237020685)) (node (lf 173726931304476) (lf 963862685006004264) (lf 173726931304476) (lf 173726931304476)) (node (lf 1925349) (lf 120952655151164) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 1062960569982205988) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541129293829) (lf 3162439) (lf 891820483057057840) (lf 22541129293829)) (node (lf 1384489) (lf 9150341744470226436112) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 1116998268757835840) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315693645) (lf 74772159692808) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892968591) (lf 3309941) (lf 15570108476) (lf 13892968591)) (node (lf 1071961176664260774) (lf 7600842268271616311320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 12818907144) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443547861) (lf 1062926485121531916) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838921751) (lf 105557411520540) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 963875879145439260) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 1826852) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058959936815324) (lf 1098959680724140052) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 188431) (lf 963877535526600768) (lf 188431) (lf 188431)) (node (lf 96718788228421268019740704) (lf 819750794793762862) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 13288333382) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 828753594659766310) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8707773021182350671910) (lf 1138823)) (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 14295801989) (lf 1116988373153185838) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 14966997074) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268844169) (lf 3162451) (lf 134148203872304) (lf 10268844169)) (node (lf 57728185999369) (lf 864770298393133072) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 1008922871206674508) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315529777) (lf 8560117987306438590472) (lf 7315529777) (lf 7315529777))) (node (node (lf 87970662170764) (lf 107212047613968) (lf 134153572876356) (lf 87970662170764)) (node (lf 11289920815357227327522) (lf 954846689524023320) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135043605) (lf 909832137485139980) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 945832893065330700) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345582600) (lf 107213658619944) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526441) (lf 6862972514117985091624) (lf 12953526441) (lf 12953526441)) (node (lf 14832853205) (lf 105015708942384) (lf 14832853205) (lf 14832853205)) (node (lf 2105535) (lf 4026925092) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 1098971775351783466) (lf 2483134469)) (node (lf 352291) (lf 6715299469142098378768) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 1116992771199696950) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004648) (lf 15839518828) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624369291) (lf 3490139) (lf 882806687403638840) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 9150512881256066826256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 9150593983432754987092) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 115457848393736) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 1008913528579162128) (lf 129755928952906) (lf 14161240211)) (node (lf 12349489300) (lf 837761893560287260) (lf 12349489300) (lf 12349489300)) (node (lf 1098999269653364884) (lf 882786897200971796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956185273) (lf 7748380189865518874644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107127827) (lf 1116988373152940067) (lf 6107127827) (lf 6107127827)) (node (lf 67623924949035) (lf 7822257249148155150376) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 12819251250) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 491556) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 945857082320945200) (lf 4765048839)) (node (lf 96218610196615) (lf 963849490866077712) (lf 96218610196615) (lf 96218610196615)) (node (lf 50032947060747) (lf 1116994970222952506) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040960235) (lf 8117197971152999383048) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3211625) (lf 120958627840056) (lf 5301739535)) (node (lf 1433647) (lf 6420223625954293252120) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 860280996443275272) (lf 6510223377) (lf 6510223377)) (node (lf 16712114419) (lf 1044912086343516172) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 107212584878104) (lf 127558113624156) (lf 10268876933)) (node (lf 135802102669491) (lf 1116988373152940060) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 105015306240036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 7748515297854340235284) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 9150512894450206359592) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 13154902084) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 127550328799268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 3293511) (lf 13153894448) (lf 9740061028098481635332)) (node (lf 57727112241189) (lf 783705505100316688) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140427) (lf 9150512907644345892928) (lf 51132727140427) (lf 51132727140427)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 3424633) (lf 108864805060676) (lf 26939175854089)) (node (lf 35737416622121) (lf 9150368770466037219352) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361344659) (lf 990866691188293640) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 7305739392490930634764) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429659287) (lf 10939367452) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136297) (lf 116553870311452) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 129755190755364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 137455329968348) (lf 9002956945263654748180) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1319063) (lf 1008911876090257472) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 7084387489496965791790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 1062958370959122502) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 909818389160394790) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 101166210285606) (lf 90117)) (node (lf 1269903) (lf 1116999922857476160) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 864786791067549742) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 13556768842) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907719) (lf 3293515) (lf 108857020432432) (lf 9731907719)) (node (lf 57728185999399) (lf 9150368766067990708240) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 8265105220901695832128) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 828737101985349640) (lf 7449731119) (lf 7449731119))) (node (node (lf 82208726765350394861289480) (lf 3219847) (lf 990899676335702084) (lf 82208726765350394861289480)) (node (lf 3288719377) (lf 9150404799263056248856) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 76971183144972) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 123156241842204) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 981897974504865820) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 11140849702) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 9003001981259928535060) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335435) (lf 3260709) (lf 115459861659686) (lf 1335435)) (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883271) (lf 8265096203806836424750) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 1062964968028889170) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3424597) (lf 16375513136) (lf 1006739467)) (node (lf 128105521160329) (lf 8265006115321614434320) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827885064449117683724) (lf 1117015860944044108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577299093589848621104) (lf 990866690986704904) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 5570207763) (lf 878301992559493136) (lf 9003056050843736145988) (lf 5570207763)) (node (lf 12550824083) (lf 8043708241229526974488) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206611) (lf 14966423564) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515496) (lf 8117513225325939146764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715631349897) (lf 1008913530189774888) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 7895990182247599030312) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 115461539381296) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 393252) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 990885382684540970) (lf 9463472261)) (node (lf 1315073083908046852) (lf 7822104113566684741648) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15637979273) (lf 8265123229802647207990) (lf 15637979273) (lf 15637979273)) (node (lf 136904835899561) (lf 1062970471157170268) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143965709) (lf 3440993) (lf 108863999754296) (lf 42333143965709)) (node (lf 15772115115) (lf 8265105194513416765456) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 12818571300) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 666609713080860684) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074131) (lf 878294296514854936) (lf 15838576720) (lf 46730922074131)) (node (lf 1499191) (lf 963862685005709340) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 12819005460) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315186360) (lf 882786895388868628) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111115) (lf 100066497495094) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 7822284270745919422504) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 12819300408) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 13153894436) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1098979471933243440) (lf 11208351879)) (node (lf 100617059360903) (lf 6862945479326081286160) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 9150566947541339553850) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 81372987424776) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3375473) (lf 1044942872669356092) (lf 9731956871)) (node (lf 61026049810471) (lf 7822176175558769311768) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 828737104602660872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662549) (lf 76969840869388) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 92361661374492) (lf 134156257230956) (lf 1237015)) (node (lf 135801968418983) (lf 864793387331960860) (lf 135801968418983) (lf 135801968418983)) (node (lf 104575551798932480008470554) (lf 108858027065380) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846332141) (lf 891794095449096212) (lf 16846332141) (lf 16846332141))) (node (node (lf 270363) (lf 105558217089088) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 8265105207707556298792) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1044942872669577284) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 15570108452) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 882796791798988838) (lf 155659)) (node (lf 1564815) (lf 117660831105100) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1062960575552520266) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 3359055) (lf 1062960569982206000) (lf 84122371432581)) (node (lf 57727649128485) (lf 8264961079325340647440) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132727140421) (lf 954876376337989708) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 74772159791112) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849072136) (lf 3408255) (lf 115461874925636) (lf 82209907429036952849072136)) (node (lf 4362477585) (lf 7600923333064909127704) (lf 4362477585) (lf 4362477585)) (node (lf 51132995624981) (lf 860280996711710732) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 8117450174931155845132) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 878297596123529256) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 1008922871206674460) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767885) (lf 891817740988891178) (lf 53332555767885) (lf 53332555767885)) (node (lf 974959) (lf 91264834125860) (lf 974959) (lf 974959)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 1008926176385433690) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504384708614) (lf 9150593962542034059310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 14967079004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3473751) (lf 882806686598266936) (lf 9597722763)) (node (lf 1044936279962468488) (lf 963849490866470928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 8265105228598277226574) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 8560172030501967134728) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 13556645962) (lf 10134659219)) (node (lf 133602945163411) (lf 9150539907251877609496) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 1062926485121916940) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259417144) (lf 8707854071681992327180) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 828746454143238280) (lf 864786796906020910) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614182553) (lf 7084369471799921393704) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827035) (lf 120959097602096) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 101159096746020) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 97861903990832) (lf 13221601413)) (node (lf 1315106069256880132) (lf 756683904920027152) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 127556637982856) (lf 8265006138411358617658) (lf 127556637982856) (lf 127556637982856)) (node (lf 1925227) (lf 1099008064269221996) (lf 1925227) (lf 1925227))) (node (node (lf 9731940491) (lf 3539297) (lf 8117477220718175928376) (lf 9731940491)) (node (lf 15906201741) (lf 783709901133414424) (lf 15906201741) (lf 15906201741)) (node (lf 44535523155985) (lf 127556167467103) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306159701) (lf 76969035464716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46730922074117) (lf 864774695634100248) (lf 1099008059235991632) (lf 46730922074117)) (node (lf 30239992635415) (lf 819750793317302300) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 1044940126843371540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 97866467393556) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537051025429) (lf 864793393975787578) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004372998013082) (lf 9150449844055423057960) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942187) (lf 107764957872188) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 13288128548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 120952453562416) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 7822176171160722800656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768011) (lf 963875879145537600) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224444023324234301610) (lf 828737101985251336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3506545) (lf 120952453726268) (lf 13892706443)) (node (lf 96218744414351) (lf 6862972505321892069400) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 909801897895477256) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 945832893065068556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838675991) (lf 95668450738204) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 105558217064476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 115455096930340) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248985309) (lf 9932767252) (lf 17248985309) (lf 17248985309))) (node (node (lf 221207) (lf 954868679756505152) (lf 221207) (lf 221207)) (node (lf 96716463925156082222497824) (lf 9150593959243499175976) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8929278100447367282850) (lf 909835989198389318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 1099005860212703268) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 9002893904764476096550) (lf 1204357)) (node (lf 2214830105) (lf 136352529055820) (lf 2214830105) (lf 2214830105)) (node (lf 11953940561512599404548) (lf 963865983540887598) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1826896) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 3178833) (lf 120952453726256) (lf 10268778629)) (node (lf 31339370061833) (lf 7600896307069098344464) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132727140365) (lf 1117005965339246668) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449944145) (lf 828737102253850632) (lf 7449944145) (lf 7449944145))) (node (node (lf 720655664502898824) (lf 3539327) (lf 120959433146436) (lf 720655664502898824)) (node (lf 63225610002451) (lf 8265006119719660945432) (lf 63225610002451) (lf 63225610002451)) (node (lf 64327672045637) (lf 882810539720867852) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 111060070252556) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 864783498371137576) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107875993) (lf 1008926169741606940) (lf 101717107875993) (lf 101717107875993)) (node (lf 12839366271999406669900) (lf 14966669354) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2105591) (lf 11408850980) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 882798990016774186) (lf 2483101701)) (node (lf 1008911880453030032) (lf 684626310076760080) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503909063) (lf 8265006136212335362102) (lf 15503909063) (lf 15503909063)) (node (lf 8121032805) (lf 15571083368) (lf 8121032805) (lf 8121032805))) (node (node (lf 11476787339) (lf 3391835) (lf 1062950674377441336) (lf 11476787339)) (node (lf 10994520702000933650442) (lf 7896134284241535614992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929432590) (lf 8043744303011894837332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 1044909887320621064) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 115462277578826) (lf 12013723795)) (node (lf 16443187379) (lf 9150593950447406153752) (lf 16443187379) (lf 16443187379)) (node (lf 134704470204565) (lf 81370236190740) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 9932406804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378259) (lf 1008901980485435427) (lf 1946378259) (lf 1946378259)) (node (lf 67624059232307) (lf 9150404808059149271080) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450695248) (lf 860288695843356722) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034753) (lf 1062950674377408548) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 891813885987192880) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 79169937702928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 963872580610654266) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960491) (lf 630578718649188360) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973579) (lf 3260771) (lf 990893079265935416) (lf 1140973579)) (node (lf 15839084684) (lf 954846689523630104) (lf 15839084684) (lf 15839084684)) (node (lf 6510223437) (lf 666607518017028104) (lf 6510223437) (lf 6510223437)) (node (lf 13724918087124272316500) (lf 909804095509135372) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268876947) (lf 83567984271384) (lf 8560280157574954451026) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 927837185984806940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 105014769303588) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056427) (lf 81369229656084) (lf 2056427) (lf 2056427))) (node (node (lf 51131384569877) (lf 102259682205754) (lf 51131384569877) (lf 51131384569877)) (node (lf 173727132655644) (lf 1008898681950797864) (lf 173727132655644) (lf 173727132655644)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 115454224498724) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 909834881834975280) (lf 22541666230281)) (node (lf 26940786663461) (lf 6715398548333900709904) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 7822347334334842257472) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639370194860933196) (lf 9127100424) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 15838576700) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 7822203197156533583896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 9127583752) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007269) (lf 1098955282677366796) (lf 2007269) (lf 2007269))) (node (node (lf 10268893331) (lf 105564055535644) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 1008911876090232860) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754267570412) (lf 115458653700116) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 778263) (lf 981891934036115520) (lf 778263) (lf 778263)) (node (lf 141300197695649) (lf 7822239238048180518958) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047258181) (lf 14966898758) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 91263492030502) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 11140726822) (lf 1204359)) (node (lf 2214797329) (lf 1117005970372755534) (lf 2214797329) (lf 2214797329)) (node (lf 15369543813) (lf 7822347324439237607470) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 990907379560972370) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342585993) (lf 3195219) (lf 14093533232) (lf 11342585993)) (node (lf 89464347826477860678582280) (lf 7600923328666862616592) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551661581) (lf 1117009263874179148) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047094321) (lf 8707691939896383438856) (lf 7047094321) (lf 7047094321))) (node (node (lf 87970662170760) (lf 756694357259911184) (lf 8560280149878373056580) (lf 87970662170760)) (node (lf 11289920815357025861650) (lf 963853888912982040) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12544200348022960848916) (lf 909804096918732812) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528440393833) (lf 9395896332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84122774184073) (lf 927848736896958504) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 7084333443002902364200) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 12818284592) (lf 15101305045) (lf 15101305045)) (node (lf 2056439) (lf 107756703318052) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 801734196187250730) (lf 4630618117)) (node (lf 417827) (lf 6862873421732043227152) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 8043708257722201391158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 16376127604) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3277149) (lf 107764488110136) (lf 13624500363)) (node (lf 12550791339) (lf 7896161305839299887120) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 8265123247394833252438) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 1116982327450206224) (lf 14093533264) (lf 14161436819)) (node (lf 16376070322) (lf 864783491727163420) (lf 16376070322) (lf 16376070322)) (node (lf 1098995421161226388) (lf 891817739512496148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284712) (lf 9002758786880050085908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107389979) (lf 1116988376039227438) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 8264979106917989695528) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450596896) (lf 1044940128856637490) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105593) (lf 127550328635428) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 12348489776) (lf 9597689991)) (node (lf 127005338443943) (lf 1008885487810871312) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 8265069188806141919290) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 666607514057605128) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3342697) (lf 127555697705016) (lf 5301723147)) (node (lf 26941189349415) (lf 6715371531134182948888) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396644407632502292496) (lf 74771018940424) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 136905641320661) (lf 7231871351402665394188) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108257235077) (lf 981891931351760920) (lf 129757136912476) (lf 117108257235077)) (node (lf 101717107859607) (lf 837769590141796380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 105015708942372) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 107762072190996) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 1008908582051905594) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 8043735271623384268840) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 13154115652) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 129749620490276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098951421958) (lf 3342663) (lf 990899676335603760) (lf 9740061028098951421958)) (node (lf 31339370061863) (lf 7600842263873569800208) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162635) (lf 7896161332227578953792) (lf 59928820162635) (lf 59928820162635)) (node (lf 909419) (lf 91268592222216) (lf 909419) (lf 909419))) (node (node (lf 26939175837705) (lf 3449251) (lf 909834882237677636) (lf 26939175837705)) (node (lf 26941189333009) (lf 7084369463003828371480) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056162730178) (lf 1044940126038065160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 7453313345080875483148) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 5100822556) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 117653516156956) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 129749620613156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140753864851676) (lf 120956211920916) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1319055) (lf 1008913531800387648) (lf 1319055) (lf 1319055)) (node (lf 140750441922720) (lf 837765193303277614) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693605) (lf 1098987173548294214) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 91264834207782) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 8560118003799113007142) (lf 155653)) (node (lf 1564827) (lf 113262784528460) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 7600923345159537033262) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 14966931530) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001325703) (lf 3342667) (lf 111056043720752) (lf 92919001325703)) (node (lf 57727112241161) (lf 7084369458605781860368) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 9150548936441364922432) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 74770817613832) (lf 16040943823) (lf 16040943823))) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 1044942872669454404) (lf 82209907356971112272592904)) (node (lf 35737416572945) (lf 837753098675372056) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 666609717040283660) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 7453367388276404027404) (lf 16712130803) (lf 16712130803))) (node (node (lf 7896026202252887867526) (lf 123158389325852) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 1008919572671741980) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294605) (lf 14966636582) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007735) (lf 9003056024455457079316) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3309861) (lf 9002956955159259398182) (lf 1597579)) (node (lf 6510092321) (lf 1008923975214694486) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 9150539919346505515054) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 1098993770618060882) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3359063) (lf 1099005860212703280) (lf 2885787659)) (node (lf 101166412513416) (lf 9150449830861283524624) (lf 101166412513416) (lf 101166412513416)) (node (lf 100344827939109294114947084) (lf 8043735292514105196622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380159482921353264) (lf 1062924286098374664) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 3422740499) (lf 837759150552727568) (lf 9003074065242245660740) (lf 3422740499)) (node (lf 16308986035) (lf 8265069170114444247064) (lf 16308986035) (lf 16308986035)) (node (lf 121510330785941) (lf 990868890211549196) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 120955675049996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6789122479188201341064) (lf 1116985077504344104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288604825) (lf 8264925063722461151272) (lf 106115288604825) (lf 106115288604825)) (node (lf 778327) (lf 1564720) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 127550328537124) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 129753781469226) (lf 10000343173)) (node (lf 1315106069458231330) (lf 8043465042451602014224) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15570878660) (lf 9150593966940080570422) (lf 15570878660) (lf 15570878660)) (node (lf 15638241449) (lf 1062970465587028060) (lf 15638241449) (lf 15638241449))) (node (node (lf 42333143932933) (lf 3473761) (lf 8707755016679445807160) (lf 42333143932933)) (node (lf 15771984011) (lf 8265123208911926280208) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 107764958093380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 666609713886167052) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509587) (lf 783709901133471768) (lf 16375513168) (lf 46731190509587)) (node (lf 31339772796967) (lf 981877083783626780) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 9932890132) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153058410180968632) (lf 81369229557780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698373275) (lf 107214598144054) (lf 14698373275) (lf 14698373275)) (node (lf 855786745484361882) (lf 7896071247040891846696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589668512) (lf 14966784056) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248821441) (lf 1044942872669356068) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 107756703416368) (lf 13355835527)) (node (lf 127005875364007) (lf 7084306408210998558736) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 9150593969139103825978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 8117233999950018412552) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3441009) (lf 1062957271447273532) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 8264898033328603856920) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102158438020455122562727954) (lf 882810539452432392) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 882782497342357516) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910035) (lf 92369915805724) (lf 1677910035) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 102259682131996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 111063492804644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846332125) (lf 909808493958610964) (lf 16846332125) (lf 16846332125))) (node (node (lf 270359) (lf 107215269232704) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 9150548923247225389096) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1062957277017636932) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 15838576676) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 7748515307749944885286) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 123156241842252) (lf 1826959) (lf 1826959)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1062960569982378058) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 3457359) (lf 1098989367538040880) (lf 92918464454789)) (node (lf 31338833158153) (lf 9150404794865009737744) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 963883575726948428) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040714415) (lf 9127198728) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849055752) (lf 3441023) (lf 8117513256112264724548) (lf 82209907429036952849055752)) (node (lf 11215908654132681310224) (lf 7822284261949826400280) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327135158341) (lf 105012756086796) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 8707745985290935238668) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 878301994170105896) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 981902372551442460) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767837) (lf 909832139498405930) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 11140382756) (lf 974943) (lf 974943)))) (node (node (node (lf 1089541) (lf 3309863) (lf 134151559610406) (lf 1089541)) (node (lf 12953329809) (lf 1117012567442522202) (lf 12953329809) (lf 12953329809)) (node (lf 14430101703) (lf 837769591349788726) (lf 14430101703) (lf 14430101703)) (node (lf 1908841) (lf 15570108479) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3490135) (lf 101160438956088) (lf 10403029131)) (node (lf 1044936279962468488) (lf 981863889644388368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 8265123242996786741326) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 111059801817096) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 89619861962768) (lf 990902974870585418) (lf 10403094675)) (node (lf 133603213598867) (lf 8043744270026546003992) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 105013292859412) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 9003001976861882023948) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 828750302635278472) (lf 878307492130979886) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405433495704) (lf 819747496258879528) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1827031) (lf 120952655151152) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 101160438923300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 11945787440) (lf 13221666949)) (node (lf 1368103) (lf 783705503086903312) (lf 1368103) (lf 1368103)) (node (lf 15570878600) (lf 9150449853951027707962) (lf 15570878600) (lf 15570878600)) (node (lf 8255283307) (lf 5460866824533992112136) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940485) (lf 3162467) (lf 8707773031077955321912) (lf 9731940485)) (node (lf 1392780) (lf 819738698689249304) (lf 1392780) (lf 1392780)) (node (lf 6510223439) (lf 129755190755423) (lf 6510223439) (lf 6510223439)) (node (lf 66528306045013) (lf 828739301008506892) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46731190509573) (lf 864780748853870616) (lf 120960372670546) (lf 46731190509573)) (node (lf 65424633258023) (lf 837765192095219740) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1044916484390510612) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266875) (lf 101165002326036) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537319477261) (lf 878307492936286266) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 927833887450169384) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 108864469516348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 111056043720740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3293509) (lf 127550328635440) (lf 1122313)) (node (lf 8486322021408760414342) (lf 7895963147455695224848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 981890277923455040) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 74770817515528) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3539313) (lf 14093533244) (lf 11745222791)) (node (lf 131403384971431) (lf 7084333434206809341976) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 945860934235734024) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114405) (lf 9395634188) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691175955) (lf 100066497314844) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 927847081589604380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1564708) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248919773) (lf 990873288056635412) (lf 17248919773) (lf 17248919773))) (node (node (lf 221199) (lf 954870336271843392) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 6863008546213539004462) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 945864786217418822) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 1099008059235991588) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 891803991053746214) (lf 1335429)) (node (lf 2214830097) (lf 981897979403911246) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 981880382318805038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 14094426194) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3211601) (lf 127550328799280) (lf 11342520453)) (node (lf 57728186064937) (lf 7822257235954015617040) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162573) (lf 963886874261880908) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726417) (lf 828737103596027912) (lf 7315726417) (lf 7315726417))) (node (node (lf 720655664502898824) (lf 878285499884830736) (lf 127556503011396) (lf 720655664502898824)) (node (lf 63225878437907) (lf 9150449835259330035736) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995510293) (lf 882782499154460684) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 8117477196528920117260) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 864783491928686632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297257) (lf 1117015860944044060) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890978005) (lf 1062942977796333610) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 97859890708516) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3260715) (lf 93463857463338) (lf 4630585349)) (node (lf 303139) (lf 6198790635077291409424) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 9150449851752004452406) (lf 14430036103) (lf 14430036103)) (node (lf 7047258153) (lf 15839256684) (lf 7047258153) (lf 7047258153))) (node (node (lf 13624270987) (lf 3440987) (lf 1098979471933276216) (lf 13624270987)) (node (lf 10994736881380318601250) (lf 8043708236831480463376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717255) (lf 8265105231896812109908) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 1062924286098538504) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 120959835799626) (lf 14161207443)) (node (lf 16443138197) (lf 783718697226534940) (lf 16443138197) (lf 16443138197)) (node (lf 1098999269653364932) (lf 828743701672427540) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283625) (lf 7231871355800711905300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 1008901984982138926) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232299) (lf 7084387486198430908456) (lf 67624059232299) (lf 67624059232299)) (node (lf 12986944728738600452128) (lf 891817741525762098) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056865) (lf 107756703416356) (lf 1056865) (lf 1056865)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 909828284765110320) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 927820693310242832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 981886979388571706) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255266859) (lf 7231754255613330292744) (lf 8255266859) (lf 8255266859))) (node (node (lf 1140973575) (lf 3309923) (lf 1062950674377605176) (lf 1140973575)) (node (lf 15839084684) (lf 1008889885857382424) (lf 15839084684) (lf 15839084684)) (node (lf 53331750395921) (lf 105012487553032) (lf 53331750395921) (lf 53331750395921)) (node (lf 1675403390463279188) (lf 76971182948364) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117108257235091) (lf 89620398833688) (lf 9003002015344788996178) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 954858784151683100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 12818186276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056411) (lf 9932603412) (lf 2056411) (lf 2056411))) (node (node (lf 51131384569869) (lf 107214866579514) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 1116985074618302504) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 655396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79790579942186610048679940) (lf 3227975) (lf 107757508788272) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 6862972500923845558288) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 8043708263219759530048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941739) (lf 1044909887320260616) (lf 1941739) (lf 1941739))) (node (node (lf 1187857) (lf 3252619) (lf 16375513148) (lf 1187857)) (node (lf 1071961176664227982) (lf 7895990173451506008088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 14966390792) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007253) (lf 801717703512834060) (lf 2007253) (lf 2007253))) (node (node (lf 10268893319) (lf 107215269134364) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 1116998268757737500) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 127556167467044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754267570396) (lf 8117513229723985657876) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 86441664369572614215221262) (lf 1008911876090232867) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115624272032) (lf 8264961095818015064110) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047258149) (lf 990900782491205702) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 882796790993518630) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 990883183661285414) (lf 1335431)) (node (lf 4362346521) (lf 1008922875703066708) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 8265069182209072152622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 1044950575089516626) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342651529) (lf 3277139) (lf 14764703792) (lf 11342651529)) (node (lf 101716168335497) (lf 7822284257551779889168) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468941) (lf 981902372551442508) (lf 59929625468941) (lf 59929625468941)) (node (lf 8657707057) (lf 882780298319200264) (lf 8657707057) (lf 8657707057))) (node (node (lf 87970662154376) (lf 878294295977984016) (lf 8707854102468317904964) (lf 87970662154376)) (node (lf 12550856883) (lf 981868287690899480) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262509879316) (lf 76971183169548) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440393785) (lf 990868890010124300) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101715094462601) (lf 954855490918711336) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 783718699239850024) (lf 16711688377) (lf 16711688377)) (node (lf 123160135155924) (lf 107764957872176) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056431) (lf 108856349163556) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 101166478721066) (lf 2483200005)) (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 15637995717) (lf 8265069186607118663734) (lf 15637995717) (lf 15637995717)) (node (lf 136904835915945) (lf 16375513183) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8117450199120411656248) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 8265096187314162008080) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 9150566962934502342742) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 129751499767816) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 1116999919636250640) (lf 1062964968028782672) (lf 7748434236364146507923)) (node (lf 134152768077972) (lf 92364077334556) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002017000365523092) (lf 909832138022010900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854497302812360888) (lf 93468420816916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 1116988373153112110) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9150422822457658785832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 1062954527366152242) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105569) (lf 129749620326436) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 990893079265738800) (lf 10134560903)) (node (lf 100616656707719) (lf 1116971880478375952) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233317385855918146) (lf 9150512904345811009594) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726091) (lf 666607514862911496) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723143) (lf 3178861) (lf 129754720993336) (lf 5301723143)) (node (lf 26941189349391) (lf 6862945483724127797272) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 105012487651336) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 747674509326467084) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295441557) (lf 1008895936929988632) (lf 134155183489116) (lf 14295441557)) (node (lf 135802102669479) (lf 864791188308672540) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 12818284580) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 8117450179329202356244) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 1116999922454822970) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 8265096200508301541416) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 14966882372) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 134148203872292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098951421956) (lf 3162443) (lf 1044942872669356080) (lf 9740061028098951421956)) (node (lf 26940786663433) (lf 7822203192758487072784) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 8265096213702441074752) (lf 44535388921869) (lf 44535388921869)) (node (lf 909415) (lf 8560036922513145774088) (lf 909415) (lf 909415))) (node (node (lf 44531361882121) (lf 3506553) (lf 111063828348996) (lf 44531361882121)) (node (lf 3288719401) (lf 819738700165857304) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 1062954524547579912) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 828739302619283468) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 13086851100) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 119852807847964) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 134153237332004) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 127553281785876) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 1116998268757737507) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 7822257252446690033710) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 111063492853834) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 11140464678) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 11140562982) (lf 90119)) (node (lf 1237135) (lf 116559171977292) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 7822284274044454305838) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 990902975072010314) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 3391821) (lf 13556596784) (lf 10268778631)) (node (lf 31339370061861) (lf 819734302119346192) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132458688525) (lf 9150566950839874437184) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 882780298319101960) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907429028706310520840) (lf 3359103) (lf 1062957271447371844) (lf 82209907429028706310520840)) (node (lf 4362477609) (lf 9150422813661565763608) (lf 4362477609) (lf 4362477609)) (node (lf 51132995625029) (lf 105012755988492) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 882782498147827724) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 136352529055772) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 1117005965339246620) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294557) (lf 105014769352746) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 91262686642212) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3326245) (lf 120957419880486) (lf 1335443)) (node (lf 10805780625) (lf 1008923977362178134) (lf 10805780625) (lf 10805780625)) (node (lf 12027664488512300269574) (lf 8265105211006091182126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 14765514844) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3408215) (lf 107764085456946) (lf 5033271307)) (node (lf 127555698237606) (lf 927820693310636048) (lf 127555698237606) (lf 127555698237606)) (node (lf 100344827939109294114897932) (lf 8265096221399022469198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380159482652917808) (lf 882780299124572168) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 3422773267) (lf 878304191582781456) (lf 13288210502) (lf 3422773267)) (node (lf 16308920467) (lf 9150512885654113337368) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 1044940126306500620) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515448) (lf 127552744914956) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720660063086346376) (lf 1116999921246863400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136902151184553) (lf 9150368779262130241576) (lf 136902151184553) (lf 136902151184553)) (node (lf 778319) (lf 778288) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 134148203610148) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 828760191729549360) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 8264825971336519286800) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13289160840) (lf 864793388137316410) (lf 13289160840) (lf 13289160840)) (node (lf 16712016041) (lf 1062977062656868447) (lf 16712016041) (lf 16712016041))) (node (node (lf 9887797105876965343236) (lf 3490145) (lf 909828285167910968) (lf 9887797105876965343236)) (node (lf 102816082649227) (lf 9150593946049359642640) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412365) (lf 108864469721158) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 666609716033650700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 783715955561054232) (lf 1062970465587003472) (lf 15944596496389)) (node (lf 65424767508531) (lf 1008898681950502940) (lf 65424767508531) (lf 65424767508531)) (node (lf 12617996332616565440534) (lf 14966489108) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056315) (lf 9932505108) (lf 2056315) (lf 2056315))) (node (node (lf 981886983751221386) (lf 1008906383028650038) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126004372998078634) (lf 8043645199630836695080) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876645) (lf 1062954527768805432) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 1062957271447273508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 5369200688) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 756683907336044560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 927847081589702720) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 747672307484622856) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3457393) (lf 13556596796) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 9150341748868272947224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410953392339) (lf 891817738707189768) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 909804095509233676) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910023) (lf 92363473354780) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 1008908577555300380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 111057050353700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846266589) (lf 111060607123476) (lf 16846266589) (lf 16846266589))) (node (node (lf 270351) (lf 927848738507571264) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 8265123222106065813544) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1062957271447494724) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 16375513124) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 107763280150566) (lf 1106053)) (node (lf 8191210140627507527822) (lf 123158389325900) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613893) (lf 927837185985052718) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 1564752) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9731907717) (lf 3490127) (lf 115454224498736) (lf 9731907717)) (node (lf 57728185999397) (lf 7084387473004291375120) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 981897974504865868) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 1044909887320358920) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 79724190736521) (lf 3473791) (lf 8560235113882099269700) (lf 79724190736521)) (node (lf 1466419) (lf 7896071238244798824472) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 860285394758287372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 891789697402585100) (lf 16577880247) (lf 16577880247))) (node (node (lf 84626873552489231146975240) (lf 837761900606865448) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288719513) (lf 1008923970718318620) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555702301) (lf 12819185706) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 1044926379994693668) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 872488965) (lf 3375401) (lf 828755793683021866) (lf 872488965)) (node (lf 15100813457) (lf 1117015863829921888) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 864791189114060854) (lf 15503843527) (lf 15503843527)) (node (lf 8121032807) (lf 15570821224) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476770955) (lf 3539287) (lf 945857082320977976) (lf 11476770955)) (node (lf 127555698237576) (lf 1008885487811264528) (lf 127555698237576) (lf 127555698237576)) (node (lf 100949364644900102929465414) (lf 9150566958536455831630) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 9127460872) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 927848735286345744) (lf 1062960569982255178) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 8265105198911463276568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 860280997248581652) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 81367081975828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828750302635262088) (lf 95668450983982) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 7822239234749645635624) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 129749620613168) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 12348489764) (lf 1056889) (lf 1056889)))) (node (node (node (lf 882786900221427845) (lf 3506491) (lf 101159096746032) (lf 882786900221427845)) (node (lf 30239724216359) (lf 819734300642738192) (lf 30239724216359) (lf 30239724216359)) (node (lf 15570862216) (lf 927843783054819386) (lf 15570862216) (lf 15570862216)) (node (lf 7315742795) (lf 630578717038575624) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174300680324) (lf 3195235) (lf 945857082321141816) (lf 79174300680324)) (node (lf 1933482) (lf 864774695634042904) (lf 1933482) (lf 1933482)) (node (lf 53331750412305) (lf 860264503768612872) (lf 53331750412305) (lf 53331750412305)) (node (lf 1675405039932162148) (lf 76969840771084) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10182981044251920580612) (lf 864774695835664408) (lf 127557442535506) (lf 10182981044251920580612)) (node (lf 93694038668630720082395158) (lf 864786790262095900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1062954525352886292) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 8560117993903508357140) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 102259682132003) (lf 33537050976269) (lf 33537050976269)) (node (lf 173727132655674) (lf 954855485617045544) (lf 173727132655674) (lf 173727132655674)) (node (lf 1892581) (lf 1564732) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 13556596772) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 129749620326448) (lf 22541129293831)) (node (lf 8486322024707295297670) (lf 8264898028930557345808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 1008911876090331200) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742797) (lf 882780298319003656) (lf 7315742797) (lf 7315742797))) (node (node (lf 13892706439) (lf 3277173) (lf 14764703804) (lf 13892706439)) (node (lf 855780147877691534) (lf 783709903146827800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 945830694914506760) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114389) (lf 990868890009862156) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838659603) (lf 102265520603164) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 954868679756480540) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 778276) (lf 138003407855819) (lf 138003407855819)) (node (lf 16443613405) (lf 1062930883168305172) (lf 16443613405) (lf 16443613405))) (node (node (lf 778267) (lf 963875884313002048) (lf 778267) (lf 778267)) (node (lf 96718788228421268288176160) (lf 7084369475098456277038) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315726437) (lf 13289119814) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 801731996492890150) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 909818389563260966) (lf 1597573)) (node (lf 4362346525) (lf 1008919577168183374) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115943859833552900) (lf 1008901980485681198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 14093639762) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001391241) (lf 3244369) (lf 129749620490288) (lf 92919001391241)) (node (lf 57727649128457) (lf 9150422809263519252496) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625468997) (lf 981901273039798348) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315726385) (lf 101164197019656) (lf 7315726385) (lf 7315726385))) (node (node (lf 79724123619464) (lf 89619861569552) (lf 129755526299716) (lf 79724123619464)) (node (lf 11289668611578869858322) (lf 927825091357147160) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045589) (lf 891817738975625228) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 8707773006888699510796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 92369916100648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136901614297241) (lf 6715398561528040243240) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 105015306240048) (lf 15101305051) (lf 15101305051)) (node (lf 2105567) (lf 101158828245028) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 11408900138) (lf 1409392645)) (node (lf 319523) (lf 6420151563962208682000) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 954863182198439990) (lf 15503777927) (lf 15503777927)) (node (lf 8121032745) (lf 15838576735) (lf 8121032745) (lf 8121032745))) (node (node (lf 11476885643) (lf 3473755) (lf 7453367412465659838520) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 8265069165716397735952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 8265123246295321624660) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 1098953083654373384) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 1008895936393117712) (lf 127556905664586) (lf 12013756563)) (node (lf 16443187349) (lf 819747494782369820) (lf 16443187349) (lf 16443187349)) (node (lf 990909030104334484) (lf 882810540257738772) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641238713) (lf 747678907372978196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 1008901980485607470) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 837761894768394280) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 909832140035276850) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056833) (lf 5369200676) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 101160438923312) (lf 4764803079)) (node (lf 100617059377319) (lf 954842291477118992) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435877294091) (lf 1008908577555447866) (lf 43435877294091) (lf 43435877294091)) (node (lf 7181262891) (lf 76974940848136) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3342691) (lf 115461069619256) (lf 3154255887)) (node (lf 1933452) (lf 1116976278524887064) (lf 1933452) (lf 1933452)) (node (lf 5436448785) (lf 74773166325768) (lf 5436448785) (lf 5436448785)) (node (lf 1675405039932047444) (lf 990868890009763852) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 14295408787) (lf 83567984533528) (lf 9003056058540317540434) (lf 14295408787)) (node (lf 101717107957927) (lf 1008901980485435420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 6375735332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056379) (lf 882786896194338836) (lf 2056379) (lf 2056379))) (node (node (lf 85835946946058649289785356) (lf 927848738104918074) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 8265069178910537269288) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 120952453726244) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 945863679390810160) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 7084333429808762830864) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 8265069192104676802624) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941733) (lf 1098953083654012936) (lf 1941733) (lf 1941733))) (node (node (lf 26939175854093) (lf 3375481) (lf 1062977062656868412) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 8264925054926368129048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 990896930509520904) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 7231952416195958210572) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 5100560412) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 113254932774940) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675162) (lf 127550328922148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754267504860) (lf 8560235087493820203028) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1319067) (lf 1008911880586788928) (lf 1319067) (lf 1319067)) (node (lf 140750441922744) (lf 9150404811357684154414) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 1044943972181205062) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 891803990382477350) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1062940778772955174) (lf 1597575)) (node (lf 6509830169) (lf 1117009268907638868) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 7896161322331974303790) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1044950569250971730) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 3342675) (lf 15570108464) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 7896071233846752313360) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947140) (lf 1008923970718318668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577380159482921549904) (lf 74772159889416) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1204243) (lf 783715955024183312) (lf 9003002007648207601732) (lf 1204243)) (node (lf 12282388627) (lf 1008889885857775640) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509764628) (lf 12818939916) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926621122665) (lf 1062926485121794060) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88520954912905) (lf 963862690173468712) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416524441) (lf 7600842277067709333544) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 111063492804656) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 111055640854564) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 107763548586026) (lf 4630683653)) (node (lf 1400995) (lf 684626313297985552) (lf 1400995) (lf 1400995)) (node (lf 13356277897) (lf 9150539923744552026166) (lf 13356277897) (lf 13356277897)) (node (lf 15638257833) (lf 16376389748) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3375457) (lf 8707746009480191049784) (lf 1155085)) (node (lf 15772016811) (lf 9150539902853831098384) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 9150593984532266614870) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 107212584484888) (lf 14764703824) (lf 1220629)) (node (lf 16376021140) (lf 927833887449874460) (lf 16376021140) (lf 16376021140)) (node (lf 1098999269653250196) (lf 909808494965243924) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315284664) (lf 828743699055116308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 864791194952532022) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 864783492532666408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958095008) (lf 882810542673657912) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105537) (lf 909834881834975268) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 1044936275599491120) (lf 11208302727)) (node (lf 127005875314855) (lf 6420223621556246741008) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 8265096210403906191418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726059) (lf 666607515668217864) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3244397) (lf 134152767569976) (lf 5301985295)) (node (lf 26941189316623) (lf 7084306412609045069848) (lf 26941189316623) (lf 26941189316623)) (node (lf 50033618231379) (lf 860285394489851912) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662549) (lf 8560036924712169029644) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408773) (lf 1116982327987077144) (lf 129757942218856) (lf 14295408773)) (node (lf 135802102669463) (lf 100060658843676) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626206978131) (lf 107764957872164) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 8560172037099036901396) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 105558217064483) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 9150539916047970631720) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 990899676537126980) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 14093533220) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432583) (lf 3195211) (lf 1062957271447273520) (lf 84122371432583)) (node (lf 57727649128487) (lf 7895990169053459496976) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 9150539929242110165056) (lf 51132458688581) (lf 51132458688581)) (node (lf 909391) (lf 765686706665242632) (lf 909391) (lf 909391))) (node (node (lf 44533509398541) (lf 3539321) (lf 8707773037675025088580) (lf 44533509398541)) (node (lf 35737416622097) (lf 7822239225953552613400) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 1062924286098661384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 101164465455116) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 113262784528412) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 123151745384476) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555817045) (lf 828753597277077542) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 129752305074196) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 1116998271643877440) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 8264979110216524578862) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 945866978798223434) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 1044926379994775590) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p36489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f47c4514b9f3609dc7fa41af835e441c2fe914a835f17dc2fc9108835706ac0fc81aea45b04ec281435387b60d4a915c7c910cd478e1eb91e2a45300d4209406588120194078843aa44f0d5c8655225a202125c89f5223805605d41958368a443126c78d521f816211ba90ec4d9099a2a9a90dc8572433242441c52178b4216e40ec9215918220264828808a42705e40d652118f6a168433f84b30d4e483e8c1888aa41b1d4c3a885eaa41708b4904c0e50235481e330868e84d708f41355205816211c2865c23d2195480e84b8481210947ee78f910723f643ea78fd2030906120478f5203a25e126c788520184ee3f6a1fec3df07f947fe30287370c9147f60f68108a3f712242408f06a3f31a0417e86a6a3ef1a0412782e8898316bc07884c0a3eb02c423951f38eb213b42bb51f1a3e2441c24c8f1ea3e3125c24e8f06a3df3c748a3849b220547b60728116a3d7168411291e30b7247a642f88c79192231a8f3c3db06e2478a8f2c22d0235478e11283f0a3c30f6c127868105d207c41aa51df809204ac01551db8e9e06ec1de51d98c761cea8ebc6e70ee923762e688dd0ce547461be8377185d09262fa8248a39b185c02c842aa37f089c0d648df816e177c2ee85d9059206f401547df84ee1f668b887d580ee1f4640f87c992061f7a125c5ed0f92436c3038faf217608d4020824b104a1f6443688230faa23bc41087d111be1f2486d860721760ffc7d780410c0a437c30190dd0bda473420b8673237e193c86451cd8f92436c30290df0c0e42ec30190dd0bda17542e88481239a125c86490d9237e11cc36a85690d5a435a8e5c22f0f8a4662438c235103a09223a2c62d08951d063a287930e811f263e48870a393474c41051c38326470645289090ff91f263e4840f0c5a113a8dfc5190a2614347a690d921ae04c48e151bd805e125407e80c68f931f248df90dd0c1642ec8de91c9238243628e4c49908fe472a8e0c5ed237e43748eb8faf20b6470441287d910da182c85d83ff0f9200848e490df23a243248e18414a3a346fc86e91bd0c1642ec8e7c47721a1470e2ea85d30a0a14348e151bda37e46f486e51c1851645c28dec5ed2392437c3e4860b217646f443687d9104a3ebc11a91d7239d46f61ff8413082200ec2828eff015a46f246ec8dd120223323e4c7c910e146b608880ce848b08d41224829846a47023e4d1d92392437c2ea85d123a220743e488991052010c0228eff1e9a120c24c8519219243648d684729053474441287d910da3ebc02083ff1052472486f85ed0bae175401591db1e9a146420a51dd890643228edc8250fb221b41ff91c921be17b409890d70a1a10528e8d1d11f5d47667d7804107fe08d48e490df0bda47640228f4d23b646e28eccfaf008208d441491c921be17b42eb85d5005647648edc86d0fb220948e751d987fe46e420b8f4d0a1a04c486b51d78c163ebc02090ba905320a47d7804110e342ec30591bf21b920a641488711f5d475643491d391ea237a438c05f200608dc2f68279049120a67d7805100c2430c40e87c91052017c80182370c2609e41298871207a0b6c82d487180c2430c309881d0f92014441287d910da21c420085ed237e437430582cb21763bfc21484130952120c8c790c8a393182486e91c91f5e183485d91d1808217b48e851cfa39e09228e8d171239f0a2c82d51cd8902126c8e5d0c901623bfa8e4c8250fb221b47d7860d217601041ff85ed0826123486851c78e2a060c1b451c5846a092a8e1d0d70ad2140243ec87d120221928e0c039049546fe34b905a848f00ec11c8601048d46f61ff91b91e9a00840088dc31b8a104c01d80351dfe3a5c05581612377067c0cd820ea37317f401f8519082d46de2f385d3083946d6288812302a146ce2ff824aa3631c540c18554a35f08640fa85b71026242445f51ad8ab615a486b84050d5a048c27251ab82a246a641187f791c21fda8d3c72f0e6a1eaa8d2c16b0dfa468e0cb872b2343200c46488fca33f07ec0fc82f50f460daa8cec3db02d21bfc1aa872b1086242447b519b8eaa15da8ccc5a90b89465e058865d08e216bc26191958f2a1e743ba518f8816463a8c9c61f053e0d6c033826ca323193c2428672a31f19a405d8470a31b17ac34786b70f5504ae096812b041d03e601980f91f45130634684c0a3170f94179477b8b5e1a3426247798ef21e443bd518982ee0e240d251878b5e130243cc8bd10f146163c786a7120e460e48488e2a303240443e517f8f9221c2299c4070a6520c6480883090ff21cc43f517d82f2083a44ec7d51139236630984288f9b1f3446c48418faa2102439c7cd10e514ce306853308390bbe1f282ee91071f64441517b920220a241fc83f11ea20ca8bcc10d22ef23148bac8e90fdd06060be8181005505d60bf817b005505ce0ba817300550fee1ef83faa19701a413643ef87ae0fba040c081011a00aa85ed175217a120c8655175890e126485b5173847a007c2ee826ea2e308d4123516ba2d624ac18189aca2df0c041858a74a2db45b434c869520d945b6837869b21ed45ae180830b124145a60318067041d3b0e180830b1505396e025841c9c9f393c72d802f00663b0a72dce4f1cb600e47264e4f806200dc01e8e4ea2cf459c794cf290932456a8b3c49b092e3c928b2c22507d9) (ReplayFast.packedGroup 6 0x22623c7c90f0f1d242e489878e920f242c3c748d792221e3a46ac90d0f1d234e483878e8b9b234c2e648cf919e1732466c8cd0b99206e46b85cc903323542e641f5903207d240bc81703e9205640d81f4902720540fa47db902607d2006c7db00191f5e3eb800c8fa71f4c00647cf8f9e00323e5c7cb00191f1e3e3800ca58b0134297841c87830f641e043bb87b20eea1dec3d907790efe1ec83be8acb168c2b245458b4a15122a4c5a50a91151e2d285468a9716942a544af8b4e12ba259c5a70965117e201845e88c7100c231445d88061172272c40509c94b0e2d085b68b6716842d945b58b4216d2954c40725514a962d592a4a0d708948354f4b87c23d2a8cdc5ab23354a162d49284a4eb08f493a4e5b880e396a927c5ad249d4a2611f9288a4cf0f849335281881a4a02913c629244d490e1119242a5831ee48f152498cae492290fc40b243d48b6362922ca3eb102c8fa51b987fe46e2414c5fb1051476e1ec91daa40b102c90251cd880247328dbc04b236d47ce2d591f285e30f9417842f787ca0bda262c5af09894a8e2058e5a8ae716ac2b9441d880e107223ac40b08e911be205846e88db102c23644bf8b5e12fa25ec5af0979130e2d784c286cf0f8c1b3436b87c60daa1b6c3e306d913ee20684fa878f0f841e343c587c20f12136c23d04d909a611e826884df08f41374503881a140a27ec40d09f9099e11e82668ab316b42ac45578b5a155a2aac5ad0aa90d961f1836486d30f8c1b4432f84820cba164c23f059110ee204843a88e3102c2384473881611ca280c40d0a0115462d685508aa716b42a943f787be0fda1fac3df07e915ee2d5857a8aef16ac2bb45758b5615d22bcc5ab0af116fe2d485be8b7b16a42de45c38b52170a90ec40925450e5e1cb921ca4e7103493951b18b5a46c28e3c3e3238d464e11e91928a67013429952bf8236018c13552bd83264aee46187ff91f61ffa179c26704da188c17952b98fde09b430f844aa56f0bbc07680e5013d4ad601f8414915b2324456484591f62112959c22702354ac63698f3b882a21b44784f359e6a3cea957c22907f54ab63fc88f0a557189c30f873ca553182c20e52a7845606b2952c1c323354a8e034862908754a8612087570ea20cba94fc0ed01d200aa20ac3ff08294a762ee801f04d548761f1870b02ee0da2835c5a10f7216da2e0c59b0b814036269921c9e933d2483581cf1ddd3dce3dc858d02922bec90a92989eb70f3494e4f399e7214442868f5a9e733dcc28c910a89ff103427f4f359e6a3ce428c900c9e6b14442868f34a53b1634946529b82f2409294cc217079a4a5e0da81daa21b1444886510f8a32144488748118432232c0ed886310214a36112928ca52b06ec3a784df0ac94a4e04c822703493d2e3ab83c68b7716842dd4f3d82923d2c7aa83b11e794a461f1817706c9399610c858d1cbf16843d885b70e46396646188f991f623e257dc5a1043216342db4adb95f6396456f837515b539661c0837b17552bee1c1837906fe2bea726ce5f1cb2074c0ea8e4c9cb339940e78e589d47187c3244e5f9cbe394c0e88ea2a2ab017c022809ea23f3e0c88f850f22a94a0e3c9879b0ee120ae1ff803f029e20ac20a44ff8d8a13fa581d28316054a2e9458986a04b16b438884330aad404e2d687ef24ea1c442ab4f3b9e764094287901289ff04ec27f528fa51e2e542c58b80a51f16342c88ca2960f2c541e68b06a51b16843dc85b723d20fba2b1c1b709be158a945ca03079a2772944c40b0cd217aa943c5a904561ef42e043c987c20f22942c22b0b814a0e941837d06e62eca941cbcb06ee30d2581cb0315ce0dc458a52818262140293fc017003e027a93ed27124e949ee022816124f3006c04f527783820f2a93ac05f04d949ce2d585ad09f549c631386230f5549be15d83c6a4db0fa4552926b86063032934c40d026213fa933c757079149966388b81079a3162931c40d09fd1f8e45e87e2a3ef08f430f8268a307035c1ed86810f6a13648fb86a71073460c41c526181ae0ba21e5c3e10795497e1f0875707950bd61f282f4a4bb17cc31c525b84720294159525985e2495634586870bd53cae11c80a505713c5678a92551e16120479552559e2a495423f8f0ca4af17cc20a5255890a3c5678b8f15092e3c12929d2531d0603f4770525381fe040472852518f361e443a1524f82f21552926c48709064472925c1f70402069a924c23901520ae2865c5f9082d21b645e886c91a307dc10081ac9067048c01e8511236646a40a747f9917a1fe2415c86f0ff721543fd47ef8c52432a380c6030c3e48321fcc3df0f8a08c41fc416d89b2088c3da85a10d020f7406b83af117e231448488e9102620e448387ef11ce491c174810902161a9435382b10c2a0154052802f0ca217bc15c8837106622f447a87d711a220ac00685cd04aa05b438081f50f1e06c43a383caa48f1a041ee830301ae0b9a922c7bf07f5490e2d087b509b216e2920c22d07f548fe1ff848d0bf2104a91ec831103948ee90687bb0f5548e620485af0b5a10ea91bc22f241148d63e285c4a4671ccc39c87aaa46302a415b483d857a0afc239411d920220f208bc11d03f6045a917c2fd060e29da2e2c5a904621712892c22701ce04527e4cfc90bfe17ec8924fc99f8e17dc7e44f898512)) (q (ReplayFast.packedGroup 6 0x1d3c98e53efa7de2b1c2698ab0a7df136426b8ca291c7234c47151fd842a1fc440791fca7db45dc08453eb85760f2a0adc0ed04c60bd20aac15502b600aa40bc81702114d3e111934f02154fa62738554a4fb16840b5927d0b754f9e02a8254a7af1a349eb53e585de081c1b653e386061a92991d32303c14f860bd8364a7bf223446253dd8306155a9edd29f05e94f66206840b0ae94f5e07882f4a7ab1c0c1a953d3902a22429e8c1bf041d4f3e3e285c2a79b15e49e5c203230d4f261c683fd0f261e549e053c7857a462a9e2c179242d4f0e1018578a783095c9dfc2f5277b081c1b553bb89ce46c29dcc2bb25a303c496853b780da09349dac62d05594ece02592a8a7631d7c16183caa75f0114937802aa75b49bc04f53ab8406046a9d4c7ff10b60fc29d3c431097d4e963f7844ca5e3089497853a381c204629d0c1c50791480e9019074a73f08bc9cec7bd23314e6e45488c2a5a74b4c2585399885a11129cbc14903b14e5645988c0a7270fbc0ee9391901e217a9c7c0d902114e369a88414a71707ec8cc5389a6c60aec1fd81f703f64d729c3c79d264d4e1645288bf0b754e0e15d925ea70305e42ab537f82d2065a922c22d2489205e8ba881691c7238c352537d883e12ca9bdc7930f361dda9bcc7bd0eae1dda9bbc70d0f554dd634184b0a6e71afc3d553718d060b9a9b7c6390f9a207a9b6c85f118e16ea441c461110620629b5c7550b2e1dda918c0d70d0248c29b4c2bb264e080c92f5367836a0f340ee52d3a5a604229b2c0d705fe04229b1c2bb0f221e541e58203264d4d8646288e722ea22fc90c830901ae1a048fc890f050a042a9afc2b1248d05b6181816ca6bb4c9c9adc79d079545f62d6917c8d5303440f686a8a6b319f492e5357a5ba1a9243dc00d10f610aa9aac5bb2576065a992c7b726494d4e036824d05514d46413886ea69f45dc2dd534d8b2e170a9a5c74f08a6159a9a4c08d019a045a9a3c3ed25b6065a9a2c17506d54d0e04d8116a68309341aa533f84520e941fe533d8292064a99dc0cd019600aa99cc703266f05c42a5533589b20c2c978533382ee0da2976c67f25d94cc602480cea65f0fbc97c8108a65b038c08d532b8d020c04992532981ca4c9e15d918aa64b4bf497186a4a647202c3ff8192a643039c08d531f83761d3c1df531d8376159a98dc173034d4c6615882d0a62f07ec10381a6a62b05dc1b55313885e17aa988c05f04d547f68fe81dca61f187c135530d82d6065a985c67f096104561018114a24b0264892530990524c1e8e48672a60b07143b08578a60710b426193018f46155a354c3bf0562462a351c6a90f021a8a97fc2190b714bf610b92fb8f6e0fba97cc7f110bd4bde072918aa5eb1ee41f752f3a42a0772978c7b907de4bbe8f485b8a5db036425852eb91ce1a9a974c48d1dc94b9e0ee92150b714b963aa8578a5c7218447652e1845e170a96fc22f23314b7696a85baa5b7200c42f52d989be159296bc67f0d4d4b5646388eaa5a7222c3f552d18d1a462a967c68305d14b3608587f30d4d4b2e44e886a8fa723843e952c989063f02963d243257345dc08552b190da206294ac8d3117d49f63ed88bea4df016c02e820ea4c31f5c40c52598c3a495e3018648834b04fc0d2517989b245e4921524d83ea235a918c1090d4a1fce3f988eca45f006404f52298bfa4ac22e6c8e10b99488e3018ea2a42f10b42ab521181b2042a8f8cf9b0bfa3e9a8f7c2b1077d47ae05f811682db0f840b648718bfa21c28f3c3e3244546be2d091ae85e708f417951e1847a4ae28ecc3e524b1475e11e927ca367086490b518385fa47823efc0330fbd404e11e90128ac7168c2b1514b8612460a7c4cf89229516de3d885b6a33f0f5c8f5519d86f646728b2d1f123dd432e26692108b8316a42e04b038b464a52489c4892499244601a9256921f0f74930490d87ca49ba484cadb16052416184922e8e0308f43804833846a20ca481c3ff219524061ff922891f7195c918483d881620f247ac1fd233d236620088d891df00f48d948e98bfe4712124c235049123263dc91e6917b1c1c8ec48b98f76475a18bc23b062d090e11a824287e30f5c1f842e787ba0b9a15ac23905690ae611c82b8856f08e415b4465880611922dcc5a10b711096200842488571004215435587b60d5212ac23704a9094e11b825285d30f741744461880611821a8c3db06a10d3e1ed834e85cb0f7417242b384720aca18dc23b06350c6611d831890c70f5c8b243ed87ae0fb21f5c3d707d5104e1ff841288230ffc208441787fe105a213c401084d10a6200842889c7101427145678b46159a258c5a7096115862d18560902b218c40a486190c62182424c8631091201643188048fe7218c3f941f5919207d2407c8c9101d22264648888911f23244474855919222e23f8c8c90fe1200e4648802801b2154006482790aa209a3f2c8550fc91f5e45e87d68fd322f43f448e791d2239a446c8e91119228e47d88a2915323ec45448b3920a22ca450c9051141221e482888691a7242446947db92121f6a458c9091161229648488a491172424445484b9212212a421c9091085238647088ee9177238445d485391c2214a44bc8f5112d220647a8880907723d441d47e791ea1f9a44ac9031129233648088cc8f8f24043e348999202) (q (ReplayFast.packedGroup 6 0x12a427084249b0f36f434b8d969a974b4c8b84d0d9bc235d47248dbb008251ac19a8e1d1a96143ca3c4313862638ba676c0af05910c4e189949d1bb238d4a518d9f292633b432886971b0d33b6a518d9f19d21aac359804107c60f94667827104ce09a4a278ce700321764676917f08e621942b48413092e33da667c04107c60f946868ced22e220944368413082a125c24d850519ee527c6674d0d80820f8c1f2805f04de17648b8882510da1a5c6d18413092e126c6d594771a1933a6a51804107fe529411d88cf103621cc4138ce704e20922673d48f07c60f941338269289e014400c85d919ce33a423884a911b15296a4783e307ca1844309826f00be339aa51c48100824714a50c82510da104aa4ecd79062b1a5c6aa43138476523c1f083e307ca5274138829104ce09a46af8d611afa35e402880190bb2176c30883ff006a0b246a986510626359423884a911b245fc4398865119e240435994a11ad10c4e32883ff04760f841f184810152104c43288cd0f8e0c541898c2ca93b36dca4e8d6ca9430f8c1f28497093635cc6838523293f15a4058850108e6006c2ec826ea5a700d4412886d120248fc24d848125a552766ec8def293a24026f7c0331bdd52760198e35091a126c240824925a7015c40e882522fe1f8c46c807900ee086c06c86970d224b4aa4dc033103a0922a49c3e107ca521633480bb0591367e34b8d9e9bdf524c4374cfb8c261004a4d489d9b02523c44e85ed0c0e183430583e507c6173c134827104de017c1f085d100320b242e9801b065e33ec0288e2f1bde0f841f282c91b1e35b40198e3b0472184c200948504922074a4dd17f119a236432b8651095211c470554858d5e36e267dcd0119fa339c67d8cd519b2337c32884010c2608d435788cd1c1f207412246398c72236c4138d8c913b227467884431b4a38bc34d8e0e913b2274a425499801e1072a4bc30b0606300aa4acb2127fb4ff461c5493904e0922a48c013083952160fe806d04160f941ef811b1c1e3694080948395320c0453c53fd86e60dec638536f85220922681c5db065d22766818d8090ef227443b51a98bea4dbc1244db7a91e37ba6c6c0330491340e6818e0e9a1f1e641f187a507be343a693c5a701be07d268cca3906ea28f2687c3ad0dde1cea685c1212351340ea4783e10f52082c1f183e509864ff420e800f0022004c016804d008e012c133826f04e217642ed863f059211c41978d0308fa34f46f58d8d19d235946db84010472029402b812128665102681cd271a06345c6878d19199e341c68584010476048402b80a9049250ce3eb8824a7fb523c1f083e307ca5214a419433291252449fe91f70c3e0a7c1378019003611c42f0832f067952463d082050a4e14b42bb5433a866389c23c8e00a91f0f8c1f2948d8c5201a41375433a906521410483e30f4a0f9429685210aaa48749fe91f70886187c14f826f00a238ec6788d431b8635b40c69432a7fb1e640fe9199290a1e9439d844d289e026c14e93fd2917370c71d87211c5d520ea4287a1040a4b1429485772912389c24984792916520c68c548b892211e4705548987c60f94236846f0bb2521e00c826ea90b1ea410583e307ca130c217843104dd520e23c82050f4215dc70094818cba47d28e4c5fb238a47248c8547f8032033aa3ed39103b551ee30392c4a8f34e348e254778ad247d2a36c60d28d951d64238803032551ce41188e10d9d51c61f183e507be51be5f7837b15d951b62968e5aa8d70f841f1946982761b1419753198c0e396a002c0bf2631000e0018005057220fc18d54678fce2082a32c60b28a946a60a791a90491518e30980570855518604e81aca8bf00f40a791a922e15176309925ca8b71e643d2873ea8b34714369945791c2208aa2ac0470839514e35c9280a8a31e643d2873aa89f0f8c1f2944d80be099a9f1c68127c5512e4218856a65f1edc110830b265d5126430890aa88f08fc11e82f0a88b13dc2ac53738d864dcaa21c327027a1ae419e53c780564a7c9e35441807a090aa1fc0c3042a0772a1ec6df0de24952a1dd18b05ea0afc12d85eaa6eb037c9ba5313a30e130c2339312a87305e40d354378dfa05ac2a5543584520fd2a19c033051a17fca18c079285f1f448b8542d838a1d842bb542b81c2038c015408b811601fc01552f9a5f20fc29e7c231279d50a6389836ca84f160422984c72259509611184cf271d508e381817106a950860b586fd0a9141be7de8ea5051241baa0fc8271035507618786c9067d1e3e34f88e70f1d506e11683f4a8330a347d254178c0210527d8c39d0f860ff274cce99282e3ec4144905ea82f0a5c1488f969d333a0c74c828b1cd550562dd8f151092232aa09c17500560c7c1b4541185ea1e541fd540f837a503619183c8a2cf08b48b351df815e08fc8ef540b8dfe0dec39252f3a5e64b0a8b3c39907e904e61bd81389e2b0dec0b486ff06a9244e78a891322ce43f296bc63725ad50260c18558a80f087c0cb54058dfa1c9a09cc16927fd04d609c8135041d500e0b593fea803139c2a853ff8f624d5610f9354a7fb4ff456384c715714ff626a84cb19614fee26993f9899a324a9fbd3f709b2134465853f7958e133455c53f58d1a03c426153f3887e10f415453d582e24f529f8d21b05cd4bd611292f4a63b) (ReplayFast.packedGroup 6 0xf8c1f2861f04de006400791f7054220e46aa8d7d066a35646ae83e9068e0c5407a80ce862b0f8c1f291f70542187c1378d5d066a356466a805104e20f841ef80770fca21bc18a8c4712020ec42fc8d53059635e218ac1fd07c60f948fb82a10c0a187c137801b001e0a7c10484570a620c5222bc3e307ca45cc11e87a1040a35cc24b847f1af23594a40865d0aee1ae42f543479aaa0fa466a8cc30c5a0f8410583d503fa0f8c1f283df0226115c6838a8514ee2a3c54c83470c8e0ecc24d848f24da1ebc340878e907318041f183e523ee09c48b8882510da1f8c1f183e50c3e09bc02891f704e220e403c83e307ca47dc1508cf090730f8c0c383e50c3e09bc00d800f082a14140b048198bc20b2238fc2490e3e37623e6c1230f991c7e1f183e523ee0a8430f826f00a209c46b68d430e3e063467847cd87c20f8ca35832f0d76389238fc0410c021f321ffc24907c60f9430f826f0032014400791f704e20a84a4783ff0e3e17f440c8d6119aa34b401a818d0a3233ec915841490332064678818d1a8520662fe80410f9b45c441287e300f233c238fcd5f19ca367469b85ff006606348b888250fc601d407a80fb019e344a1ffc3ff1bb1115e6aa80fb1a0d0ffe2fe83e307ca187c137801b0032014400791f704e20a7c15083ff08ae033c07a8cf10c7300d431c44578bfa115c6aa8cd51a0e00d407d8639882a48ac03b44578bfa11560208cce884b0b5c166865f05910ffe282820903fa0c560d6816084930f8c1f291f7053e370a11dc8791031049644e8125047617d42f98d5e847737843008d74824b0494717416f908a204a092cd6d0f321e94092816f0dd21cf20b7cd81113a08ec38c83e307ca09241d082690c220c540b7829119e105be020816e862b22743748de884771c643cc83e30f4a0f94364873d04920e84134861104763394148863884770104212816fa2e2207c3e6925c824b360444e8d6d046a08ec0b7845707fe01042129171103a209440f917f023a1f8c43687cd1072240448885050a32143466c8ce724ba1c6c38f86cb119a19ec092805719f610a421580770992115406c942109622234455412586de3604a4783d5198e0c5469d8d8b066219546da8dcd12160ec4424831b063204941aa4ce7a91e0f8c1f286110c2609a41378d3b073e337e007801b02c13366364948f19b2184c6f6946b06753366364948b24b920e636483e307ca33c402f824904de176c41c442580820ffc11a83e107c60f94138829104ce09a4a278425294a00642ec8cdf05921abc66c91c5103a45fc466865719cd20e61a08db7067505be6b6816f0a0a20e4674c04128f133864378827238920e644e86f51bd105be6c0889d1ada08ec41c816e99a3209c122483987c60f7c138828f0522513c2128ce11a02339466f8337075a33440c3876f024233dc28a882a82df05bc22bc89d1bb105be6c0889d1ada08eca47804122e22094411886d10a61054209816f1bf60c546c584571a760cd43b78db51b9a37d41d8859107a1115e28a876f1be905be6c0889d1ada010411d9171104a21b42098415103a45fc1ff82350c2633a441c813f0a1e14546c3836f049205bc02b8d010ede33da0b7c7af085210ac33f84c90dfa501447e88ad111e15240f8816f0962115c3eb4d879b02227411d834106721dbca358e1a9073360444e823b1ada33a4309804122e220944368413082a1f8c40e917f0cda20e46a18d8704920cdc6804d879b0e0f8c1f2805f04de176c6db833b0ede523c6cb8e269b6f0f841f18d9f825e0cba6cbc50704121e942ab92691c29361e680876f19ee11fc1578ce690731ebc02b8cfb00ee10a421581870436134433f88391ad20e04a384d6982d650146a5d1a1032520e618193e31072243a68bc30b0606301a686c371187d33f632e920499d30104674917099f7015c03c487187d20f4a18ac2cb2926345c2418dea86271ae4098852b24c5092614e944e847708ec18a8de0847709244388db71c5e0c4c6bc8041047633f4a27829d04e2371c8b8872119d3207c3e6945c8477010430986af04760ffc02b8291293637bc8bf88cd082a104c21485130a1a12a422a8e431c42382c2b49488862738bc6b686af07c20f8c1f2831304e20a441338269289e33a400c85d90ca20b2466c4871849221c46ba8dbb008251ac2128cfb1c3921c6a4788711ac236d4020946b084a37b467dc27119f5340e41188e10da921c66c3946b084a09c44388d791c42010467dc50d199f4e348b84871884a09c4a35861307fe0f841f183e5062635a4356850d10e209bc2ec85db065e008409782c91a5a354c01f82390ca24ac420a487187fe0f841f183e500a2006400d805f065e33542f08911059221946a9823919f510961f083e307ca099c134801b1a050c4e02082350c260ffc8b88871104a207c43687cd082a104ca2e86cb0cde2332124d48f07c20f8c1f283131a1a361c124801b00be0cbc2ed86bb04d237a46fd8d011afa392c13880351a9509266c38249062b379434b8d9c84930f841f183e504de176c197812f04ce09c4a35948f084a0c546b08ded049234ea212cd791c42353c124c0410492143c9c6431587c20f8c1f2826f0bb60cbc01086110bb2099c138831507fe08d40208249103a2094969917f10da528c20a84131b3e19bc2388ccf119a)))) (q (q (ReplayFast.packedGroup 6 0x371a005c6b300154f1ea2393c6a8774954a1d527d843e49f2918c3032461479e2f391e6a95f1c34a574e4b814a392a6afc0391abd342e01e8d0aa6571edc99551d7a89e475aa50c6192941523e10c948ea7db088c9f644178c02105aa63c03922e1531601e9170a69706ec9a5536584424d9299ac2232669158e2c385628b6f16842db54c38f624672a5ec601297950660bf94189c37164470d47fb850a1fea6bac1771ae933ee0208cfaa88b1c34a2254c18456484aa5fc7bd0b8123ee11c88faa8a70de437f918290c71ee4431452b8a56514a957c7bf255d52f60208412a97707dc1018118a973184c30a9014a96f17cc48054b58c02145420b52eb8a224baaa59ce99050e0a5473a42b78ca20adaa58c56908e552be2f485e7030200ac21a8556a36b17cc02091b4a7bb1c549ee54ad8c32186c3d554ab8dfe0d4aa54c2bb1b01529e05780ab231552962dc93df0965528e89b91590aba453aa50c6590c0617aaa0cc25d06d50a6614982992831527ea4f8e579cae03f40808eec9caf395c07f8e8ca93f4244a4eceaf01f63c6a66ec12504ee09cc66e549b8b5e039c1075491843a064aa47c5832585522e10b8221043a28caa44c225043a2cca65fc5a10b4a32faa3cc6850bd551c63ce9186a7db0c0c06b84d927da490a8cfc7b9233d517606c84d10cfe12caa18c0b90ada11ca20bc041082d50be3dd873aa7a316ac9e84d7d8f8635f2a04c22f02314fc63ab831d079208041b253e78dde1d029c9c67f1b654d9e10b9366a71b0dd41b98b32a70b1ec4a025371a0d60c1c4658861258137362d685ab1c5614846e652eb807a371a969c7b1043e4e14a1052b18aba121c5be52ada43e381223ac64b0c9e11d47025273871e06a2936c309021548f645288f69ba74ecc6e948ef846a23bc91e88faa4c313245eb525d90f22092916c60d1cb5478ea2b9170a36b0a3c8b851ab853a49d28bcc20d05e93586283847f1ac145ce02a943088eb16ac2d780b108e9395611191789c9707540644e49919a18543098d848fbf01543ef4ded895637b2721c11d0631389611287b907e247a48354def8a5a37ba6c2c5ad0b5e361490e8df29c4301349544e1b8b5216ac2c38e1a9c3b4b543524e1b8b1a3282705c5ab0b5e487a6fdc7231beb23e446a4def8b5216ac2ce4ded80b2185c2144dc78d5a371c8da4deb843e37a63d892c31bcb39643954de1870646926e9c79f0f2e1dca6e6c4fd24e6174ca484dcb8c164b1206ec4d3162d036e06d80dd0f8d372647c872a9b6b0c2c6da4dc7a55a1b526dfc36906d60c8412f85ea9b7b037c9b84dbb8fce16e26dbc7b923c6037c34193f0991b048c3569260956716a42d685af191a2b0c55584c7156532362d685af1b6e133c26a8c8c9b6f16a42d685af1956132c64f4db58f6e19fc11084d11b2f365c1f84db38f6a136492187e7a5aa1a9a3e7c7e70f9d36761858bc49b2f4bac42e4d8da85e01f26c5c40d245936262d585af1b0f19742364d818ec207141e54d7d84520ea41fe4d79847a0a9a6bac39306d504560fb811484a7016412947f582a2139444c87f49ae721dc2714d658eaa15ca6b0c55d192d357e0e791ab2389357632e84709ab308d44774d538bb209aa6a7c66908e534f614b8fa69a771ecc9264d3785223632698c61300ae10a2661ccc3039e23c43fc91b491b3139443b88d89a5f0d5c136489f8eae1dca3fdc61527cd053e44f87fb029d34b63cd87931a4f1bcc3b94d138e2a5022683c43b00c2113a67dc03900663952420c2c103820f12005c129063633ec8e2400380061724122881d1062047400540038632000c42088230485048601e83b102420ae441a88311082207418d85c923890c5e2b4928080170c6418b85cb00160ae2681cce70e4d340630080410a0a51e267dc11d103933de01082c899c3085c9c9441799c2105a424c60119d11e3e300804123890ace1598dce856b349c46b42b39a3e35b41ff8dd91b72010430091c51042474c40e811d106233ec1598d2f29261e3c4248d3d1a9e192c240867285670ec467b82b50566172c005831a99ef33dc0924cfb808218048e2881d023a20c4092812119f60ec418d85cb056a0b6c6d24cfb808218048e2882123a6363ca49878f1092192c71a86730902380267bc2db1a6133c63d9872707e2339e43088fe99cb1ecc1f84cd98cda0b3a667c3e107c60f7c663cb5f185e0f3461643ff9ada0ffc3008dd890ff004c01080ce87ff0ffc6a18cc71bb251ac43f850f1c2921fe092804110fd1f3608f87cc998f37641ff8ccf1a86370ca358333008238ec70a8cc722e1333e09282731a6204941398ccf1b620ccc6cc4ccf824a09cc020946b238a368c663c6ad0a22340a661c511113b1ab436a43ff824a36dc2f0833107fe344c6df804904ea091440e8821106220ec4248d891b96049444e80f51b3a0b6c1f4830c913b36744248d89024a08dc16d88fb1ba620e605880ce87ff0cc419a946b061e20e444e83fe92230dd41c08ae8913b01049c688e887ff010409283ff10ff09d4667484987c20f9467648399c76143470a478f87c20f9432f8cec88c321fc230471f86060c2c57645318fa2510222bc6b924c50ffe6e483351b650d1e1f083e508490c56a509170824b36041f183e5113a04948fb82a104920ffc38f8dd9062a010401a8cd4862b) (ReplayFast.packedGroup 6 0x3dbe15482af070e582a7b2c663059d3d5e7b28f6f09023d5ab11c30115dd5886a0c91e6ab9707e4ae5561f9626084c5b9559b8f62566ab00c6bb2c01358689591012276358489f5607873e581ab0ec6190c460aa2607c4cd09a6303ab0dd61918ee13246375619899a134c6334c63836e06d463145e38bba178ab05c7a90f3a1e9c3ca960aac2f1984238561599120c0461556138f521e9cb08c0ad0156083ab07c00f002203cab06c58f179d53c6a7888aeac1749c413756098c32188c1565607a566081c8df51db861e476a9d5c1f72755581618e92672c0708041b45601a79214eaaffc9fb13ca131c4f355fd80420582afdd3c9067d4c8e0b59322abf30e042c7906aab9307e4ae455d5abaa1ff2ab4c58d2ad1523e0b1836ca52b168494a948eabef039c04d811a980b133460255f589a629e2991c1490b224c8a6a5cd4b0e5557ce02e8184abe307e40fb879d0f461b1caf7c337027957b61b78366abd71b84363559b843e55ac46188f90f3a1e8c969959b28094ede1bd93b6abd325441bd89c0abcf55ac37e8de4a7cb08fc11e824127c957963d181832bca344c2049255047a09041b655e58d0e1a2c3d1840d2792495411e836cabc7341c22255e19faa09cc80d55df873a0fe2accc09d2b31577611e82a4abb70e24ac455d989e61b1a267c223099e16eaaebc2891cf557560db87daaba7176c2f0868eaa17084ca8583ecaba308743d9879d0f2a573c3648772aa17216c42f87ff101e542aae7c1690dfe55b2ae6c59923e54e8619293a0ab97081c08d55c9840e04629dbc21f2ad639649db559b89ba566a92ecd3724ba518a9dbc7b1276d571e0fb83faab8b0e7c0d55599873e5662ae1c201233557061d095bf8dd21cfa2f1c5e30d1d56f695d92c2ab770524ab644498c421122adcc31d07911f7637a87dcab6f08f41208366ab6b3964394550baa16064aad9c79d0f2a1dca28ed4210a3a228445349079166241aad8c6190c9151e63449478ab5f0c941e455ad8b1a05242da92bb032156ae3d487a702560582ad4c697222d569e8d09490ab4b026c91b55a3a1ba42ec24d8efeab4302741cf94c0ab2f0e1c12b9596ab3f1e743d184e90dc61b1aacec04902c1566e36486c6ab3305740d5559786420d9aacac40d08121542ac9c18306da46c49e4c241081a1b142f5530183f24c0247ac38d2792095c47a53b7a82a04e49db94daab230e641fb558f87124ccaac6c32106d1560e38181710f3a1e8c45488452b05562e1d1873eab130c8499952bd843e052495e8afaab0f1d3c0dd8564914b229447b872aa9ff08fc11e94d0a05340a4a7f558589e61672814c28b2051560e2a493d509ba0c3c363502984e640a2ab8d57122c11cb6274924e8e531cb43bf8728ab031bf4395557f89d21542a59d4b305263a62abec39f055d55ee10c8a50aa93155caa48550aaf3406c16d9040aaef15ec10085589cfb0a2c1398e7caaeb1c848a054d984325362ab9c2891fc54afe98892beaae30a2c7f34f8f852e09f41448f8eaadf0e1cab347cf8f9e0322ab6cd4b0e4d55ae3d885baaad34af42da5567863a471aab2c18306d9558e0b88548aac34d4c09c4811902216e2aafc21f043629baaaec061097d556e0b487af0272501c34d880311fa536aaacc31d067d555e0fb8576aaab137c2a454ef837a53bc1e4555388fe3c1a8e0d1c1032d55461c38340aa9f1334aa6c21f2a49552e1ba94daaa3705a41bd951b29b51a7e3d7869eaa9305f4280554784ae55161c382a6aa870c74933554183d646ca755cfc505123aaaa9fc31d2a7b54f49334eb39d660a5c1458e70aa7b08041b654ab82d252aaa9dc7c90f9554e62bc8573037e498a759cfd905123aca977c7b925de218aa9bc7b1282b087ca0a55358f6a16eaa99c7b50b6517362e686d4aa63165c2bc552f908a0d52a96c39929c954ae0958184aa530f0c10755278dfe0dec39555258f6a533c2dd552381ce4aca6c6c0331b195486216868eaa3f1ee49aa551d826e083aa8dd1a1032d54662668138aa2f1f7c8155515832e4684393551383060daaa88c7af2339543e0209170aa1b1bcc307431580820c52707c8311c1d349e8bb810484a7185c12941e3a2be3c9c24d911483c304d428041df83be078c0f041998f3a1e546934195833207940ca550b83d6076aa84d21d00ca0bbaa83c29504f63e3a9a3c7b3268d54165349503899a29ba73ac06904d5399e733827f1ce9539e739827d1f19512e3d9821d28951f763ce879529cd01de3ee8076aa03450434b91429b930fb46e4885aa9ff3f8c13f8f8ca9fb017c02e836ca9f71ec410f85baa9f31fbc22351cd82d24d5243cc82d10f24732a7bc489096153d61159198a8973c54a2583ec885721948bf842aa68f08749a354f380da065aa78c86107d953be099820ea9db4af42dd54e9844a53a2231c74908c5470e8e1854aa9d7081c089506ba0d647a443154e98f724db443154e78b361dc2a72c22d07f94a563a79294a647084c99154e38f2a1e8c39d54e182ba0d02a6fcde50b75537612b836a9aeb095c6ba54d9a9b216eaa6dc6ff0e55536646186ff1b91535e01a8077245748ac48054d59cb216ea6facdf50e551a7e34f872b29a723e447254d181ca0bbaa67c8c511ce1a7aa66c2ed0d1d532e3579228a993174c2e783571a5e006c1974dc78a22)) (q (ReplayFast.packedGroup 6 0xdbc38f902b28fe3dbc036955aaac30c04afa54158f625584a0a551daa3a00aab3bc09d2af959d62bd859c9a4f349c2dc56738d3a1e54b38d5911d85579e3d895e6acd70c045265603885a4f727b2c13b0a0122962cb87708fbb1e54ac888a50fba0274152823d0d3a45ac32286190f46580cac48f64ac0751fc137526bacba0b3a3eec8a50c321a74322916b0fba49ac8c655d186062d3aa8bc79d0f46537e18e9603079149ae3d195b72c6e52823eec69d0e3e3b0c8b5926b114a545ca6f830b2cd618b418187dca9bf45aca8b871f0c5a59b4a6f95d114ed537e38f916b29be545e30c879d0f2a58cca3f887f294209bc37082a506821dd402194f38b360582a6fd66d0602545a991c80329e549ae45286190c5a1a743d1864522d63b0c38f94d92646537cadb84d91eca1e8cac68321030649ac37e87b1043e1e743d1956b25a6230c26e88f90d8e1b243914f658bd652847b254dfa6461a7438f8ec3114a537c1c0966b86f659a2a6fc71f29b218b4a6f926b04e23ebcb3590bb0c020c5426a90d0acd71e8c221843d054a58c42ab53238d3a1c7ca6c821f22d6191430c862d0cf24c8c336918ca05740ac5424d19acd63464b36c38106f62a12b35caa514920dcc546566986062fbaabcc1f70b854c8ea9296692be946363d4879d0f4e1e543d182cf0ee608fc37094790cc64632815c30114e522961cc902b053e0a8c1b786190c5a02fc34e879d0f2a1e8c8b58ec32cd60b2c32c868f233216f410881f703f208ac1e592170e3e58cca50876f0b2e166c8db9481088e107c452926b0dfa05ac2a588af100a064c0cb813f020255e2452c7af26462a7454f8aa109be2292991c30122de293453e8a7914fe0f34991566ba05659ac34e836f0c5a0e7c1c3871f06061a7476187dd84360c2c3d78b4f17de05a4a6d88fd1006064c0a487dd180d59ae34e96730d3a3b0c815862d06de0e1ca8b95d186021ebc5288a85042605a4a6d88fd1006064c0a487dd1539545e53b8a4d14e657443ee814914f940ae1cc902b0d3a545ca6c51dfa4d6477c53f5517aa2e59caa6cd4d92cd5545e336862d0cf2087ca8b84d92a4949ae181926aa9bf1ec410f91a50dfa0404a6f5517843e18b433c95170cda5494b34c3012ccb134c54c55178cda57d4a9254d9861659c2935c30b1811477e1808a9e9d8759a4761926aa057477c14f82a306de18b434e9675071a0e94b36967729b2545cb3284d9146e1a6481554d98f62536411185bb118623e4a6d830315d153663d88a3329b228e2b3bcaf906062922b3ad1df0d3a59ce1cf871f8e3e28f41808a36ace30c0c605566f8c9e2372b36caf70606291ab35ca8106022a8ab34cec31549599e8809143090244aa8efc2a323bd5996025965d815e033aa8bc6992a2d58ce00a8023019d477e34e965d07320a7c34e916b0c8a061c119961d0f521e9c167823f0cc602bcb15868f0bd60c94b198201040658a48ef96638dc20cfab14c43100d55276757962921a1395e72b949cacc30c8436355799faa55e4820912b1ed623bc8a2565f8d36530ab2ecf6f28ff003ca3f55179d7a0404a8b55778f3a1e8cabb565b821e547499d5659870e4342b2bcacf06ea2b32920c2d7019604440879240929357a41ba89489393280c1b989c88d3b026c34e5653863a2102b28c301183958de3708321067554763d487a702665472b17c22f01ce0462b03c7b707d92c462cc8b10aa9702dcb1545e58bbe17943475241859e490411f8080a9df1ecc1f645e38812178a920c7a90f3a1e9c16794ef2c551a763ca92412c5e1964b0e868f2bee08bcae587a3242e57dc10893ab2c5e045c06595cb2692581c07a87a3232e102421884b51ede5944b2996570d3a0da4b0582a48d3b191431682710f3a1e541c3829f2c6e552c3ba86f50dc251e434e96592c2b134c4bc858d140d552e3ce87a30afa1dbc36394790d3b1a74b0a954b2cb327dc18089b4aa974b0c26988c313c2270c47c954aac2b58542698a10acaf1e743ca96550eea1bd437084faacab1dbc2ce8525067d58de757963700aa406ab29c4090482362ca80802b2be25282b28c79d0af615e4b2684ff0ede0cfcb27c13102c1465e07385e3232e12fab26c79d0f2a1664b25c6f50ee9465ea4084470c1610742cc86f5232d0d3e0b4834eac930c0461156478c4210eab22c3011831178e20585e32c87039c25f554d89a65532b20c583190d58fe2648b84914b1bf44529420ac7b18043ef4dc98f663722b1ac0e300d558ce3ce83c92c5558beb1a811727561884b1984090862032c167962f047e4ceaa8bcfe5222e1804a8b5635ac6a1132b1dc0330fb158d62238407022e032c9a480f504e21e8cb1a836f054a08f4822960b00a258dc34c8ebd0faa3f92b1bceaf0faa3f52b1ac7950f521e9c3ce94ad2c6603d408b86452692111c20e84072b961e8c34280e7097e47d4b1a9637047a0a7cb05958d28f158deafb82a52c6e58e611f82ceac6f51e499d84ed2be30c9caf8563584e20144035829f1f5e3a5c3eac0330faa090ab19cf650d1d58c6033960aaa0310243d182a5208a01a4b05515faa021a6c34c915eaa2f3af4a8b8fe4ac5f1e74167940d2c5558b61128219043e2b3a822d419282540ae81582db208958ae33182c8ac5306347b556278a761672a75c1f929d55896071817f00d5) (q (ReplayFast.packedGroup 6 0x497c07395f7042208bc7b7928b054a08f4a809196a51718b4336867906de0a7cb14966925164b0499fc85d11ce4cfa945c98313b60f349454f6f8cb2026cb0e868f1ede10c422646a18c5a19b433c8c89162630cc3d7837b0d415a163da93569c3b38742da567984264e5a350d4db29a61a82a44c2250f7216ec8f492f4a7cb17a427d8a25143a260c514858709be453299fc7b70d414a2e3db86a125c64bea1dfc785077d36fe1c395b71b7d43c687a872121e12e465b093d5172132e63d487a726760444b2d812b067d3196204840708952e562048407088d2b1eb16821d042e2b5254bc13b0a752a3610382ee94630aec516c3251e95284e05f82cc94072d841b98ad6930f0aec167486390c62a945ba8c8905be1a3463c84cd0f6a2c5410f89ff14061a2c3ce87951426582c50d8c35130e55843ba816918e259542be92bd189a16e463f88bf2c9a22c49a58c8694371a2cb0586e12ac1218e16f8863142624f43d193e52646582a509c2df04ae27761c3893b81360a92431d48905be218c524893d12762b1c68c8a8d14ba1edc0b492bd157e50f452e82df0d1a4fdc563893b127a1a2c3ce87952c161dd4ab0857d2caa4bbc1e68a9690c70b7c07294ff0d1a1a2c343898710c64d2404d81172756032c90289dd05960bbc12c9669142628c42638a1a93bb1e743ca87730eee582c37a840d2ce9261e16f80e529fe1a2c1b789c92c165584370833b064e261c17782cd04b24cea4c3d4ff05da0af404082a490c70b7ca7f94890d1a1a2c3ce879510c62e545998a3119621edcb0595612caa1b846518c650eea0f340da857d07da217c407885503b64d2c0a48cc12c9a32e2431c2df01ca53fca44868d0d161e743dc8863059e0bbc166866d04b202fc06680cb145a59a44c389dd25164cfc50956698f3a1e8c01595610dc20c9c19f958982621b1a516d5891b0200ac5168a131436160422985b9094a221c46048638136218ab05c79d0f2a287e3b981990dc24952431c2df05760bb43dc94ff29121a2c3ce8795055218b4322960b10c6217c46385b90afa4a3c3bb87750dc21bd450f9560ac171ee43ce87950cf24a2c92a86e10ee61dd4336857d299f533c2dc5589837a0f2aa8bd38d18894cfe431858f27224d9a4e4c9c912c11f7634c90f285bf1a743ca82df267e59a43ee87a3072656dc8b59589294259da3eed5170fb9548631095208fbb0b7c3ee839f013a0a94b0580192c560b32a8bc2df2cf20e4ca8b56798d3a1e5416f933f22d659a43ee879d073e59e412a94a1013a0c9446883c8acf30e7cb3c54d58f6253549c2554b8f521e9c33182c92a9602cc10756838b321dc2b40c13f03554b9e11192e6acd31f7416b52e78186163c97355f599ce1ca2aa2cefd01f63a52a0ac0c30996114c7884255847e0b3202cc05904a94d4e31694daa6471ea43ce87a70f2a0e1cb1b9561294249c4aa242df8f2a564416f87dd0d3a45ac3d1838705ae0b34adb95170cb219dc164801100425a04afa94a09b9304fc0c94a8f8b361dd216fd4150fba0b7c91a9685246a0c2cae883031806030c78d42df8fba0b3411f82d70d3a505491a8ec305be1a6c38f967f0f5e40ac0b4837b22d64c8ca6d966929411a7e37f837b1b9218b49a942df8d3a505491a8ec30f5e1f7416b866d20561bfc38f837b0cf21a7c3169687060248d4528967f02d20dec1ed879d0f2a5a0c54e81490326573c3fe86c910861dd478a859705be2a3c55085a30fb55a1e34e92352cfe05a41bd879d14ee29349a983cd2d0629d453e81492922573c3fe86c9108652ac78a830f049a0cfc1e482a9008a04b40b0535382d20dec9a954158f2a5644b43967906de1a7476194d90e3e58b481587b1282a1a6c99156878fba0b3411f82d70cb21a743ca862d0c32180cac88ec322d6536438f962d0f6217ac815837b02d2536cb34c8fd11ee200c4218193295604fc1879662a05759a481556558f3a1e5437087750f464e8419296550d8d59c6193833ea9e7010c0674a8f954206dc52847dd951e1a743ca87dd267e53d4a6c47dd8f2a1a7454796710fba53cab42c30b0606135c601532382d24674a6d824d11fa4c8c154566d99ce50129a9d44b26a64d1aa79c7952b2245aca6c871f2c6651fc43f8f6f00da010c067966d015e0b3c32c86772d0259a41bd821b0f5e53cab36c7952b221c7cb3f87af22d658cca3f887f1ede01b402180cf015e0b3c32c86772d0259b4a79902aad071e743ca859b2c955a061c3954504be17acafac3212be953ce0b494f3032d59fe10e821314a153ce37f879d0f2a1ff4401884311fa52ac393830f0d921dd4a79833eacf759ec54e567da1a255d6aba9144acf70c0453e5673ac26033aafac33906761b8c0b0556b844a16ea547ca8f0fba59da547c7952b2259cc3ee869d2bea2a3c6bc871f043e45ac2d887a90f4e1e8c15782a72cf201b40219045015a02ac26c82332ad6083c461816306c21ffc0c8813f0671558632c92958cee17aa547d5f50d3a1c7cb3985b10fba08cc3d19679283235e48b587b10f3a19e4a8b8f6f10fe01b4021802b016202b4b0981630306477c37e956114a229dcb328a8f07ba4b4c94a84dd0af62a82ab0c3812ac24ffab3cc2af054e017cb0555f5870e57d434e87dd2ce61c7cb3484d9282959a61859668abeb0e1c34e87dd2ce6) (ReplayFast.packedGroup 6 0x399cb429656a9f3586c98d8e2524c121eeb4a8b9b15be2cec4ca8991176a2f245e083dd036a1ed406f94a5235e49f40b2816710f5533631194cca9970ccc1b6549b95c22efc1b98baca6a30524a85520184320524ab44eb5a03e480475a531b97a613345e652e3899232c295fc333066e423692592669ff339fc97d4f8f99120de46194e8197922ec41ba8bea9cff4b8c96a4e7d8bfe1f7a733ce672d0a2d1a733d685264a2f223e9c7a90f4e04d493142398472045a224cc99099a322a11cc23903321a7422487d2906b3e3c73e8e668fa756cc11cc69d0cee08e437a86e92766598211cc2390cee1a743ce87950f460d043ba8dcb0e7e59823e8cba106022f0a369c7d10485179673f83ac84730b2c33b80cb019a19643ce87952b96179420393b30dea1dd46e5833f048208e4a688835117a59a434780e32c5108e634e85e527661bd43ce87950eea372c19f82410da61484b2694810a0a101c16586770cb2491407a8623257e56141ab85eb044e014413483ad0d560b6438c82391ce63a0475f8ead11de398a11cc2390da30a243ea42399e663f7c7f38fcf1f2600c420281230da208e405487d28bcb0dbc16586770d3a3fe4a6885e30bca423434491ff089d4236369949b03f6572c16594d10bc61794b14822f2756497c33b80cb019a1a74922879d0f2a1dd42be8835117a59a48468e7b1ce609cc81c518d85fa0c1c4d5508da0720a24a735039ad2a264a7fcc623089e53e43244f9595c22f541c08bbe9d13242482d44498dd256c437a86e118ca1122415c1230a1e20aa72ec78f26a252f2224c2cf0cc608fc066841d089217aa47dc623059e0bb494e918c8da71a74b5386d30dd256c406686f5083a113a369c0cb019a5a9c07a879d0f2a1e8c3b987750cb20b2c36994d10bc620d438c88fb0a0a166445e94810d1e50bc07395cb2c8658a421e966923e2090472e8e691f363e547d380352995397672e8e871d165a3c7444e5dad561f7c20b8ffb08ee3fe247dc5e30f3a1e543b98659019603343d193b30e7e113c1d186192d1a1a3cb348431088d1a861a086a1067520d63ce87950ee60b2ca6885e30eea032c06692450d3a56c42278dcb06820cfc1208835075a089c98d483584820c8418f956126761884b1246d38f3a1e543b982cb0eea032c06692450d3a1ea43d3823d0c465ac420393b31b965584b34850525be16641a0833f0d56595400d80e300ce52040e38357041e09a411382d9075a1c643698f9f1f223e9c47d86d111c220d2369ce5d00661b4c2ff90a28da7471440e882310622384369908d11f640e2b58c7950d3a1e8cb58873f29f30e2ca7c56b1ad4e1a74b30d5b1089d567e1a08e7f86ae0cfa72ece911cfe3a244778e5cab0b1e743d1862304da09acb3092549fd31e743d1868d24aa591c363959f2b0917e62fc85f31fd15abe2fa85fb0c02448280cc47720314afe08d80e5257d09ae311826aad5b3f6c2408fccad573e6c3ef8ff4ad5309e48d4549b8f524eacae5811b293603942f185e58cb2574c34785e5294211228f8d1f10bfe180484056a78cee0662b52d079214614647a356a380925a86292964e9d1f3a3c1478e68ad3f3a347fe82771f455a7631b9516abd71a34af5569b9d1a427c1428ffcad330bf4576569785fa302ab4ad69320d60c0459a83cd17315a4e1808ba4ad2317d4148963aad1f11dc20b568d804e09040b0833eabf71dbc2ce968d0af60584afd568d8ede16742bd81312d1704ec19f568982564ceab43ce8d1f460a4484f56759d2e3ebc13b9002ab830f34ae0565797922d1c1e68bbaac3f26744d0899312ca3d6c4c7560b9d5e3f5413b901aabeb1a148fa9642aa3b400c86d82851d2d4dbe374942ea4831e543d195bea40f3ccc0c68faea1ef12d490350e5848254727fbc05700aa3fda7b2c6c51ec9398601e8e609f7b17e47e44ea59d4a43dc7de90e5006a52dc9a8936ea02b015c02a90148d3b1e5434e879d24821a1c34694ff05ae582c3b98777240a103437a809b2be95876850909f0d2a4242afad237275659d2a99c47b091a41ca920d5f50d3a178c9204ac7958e54caafac69d0bc60664afa55e98f3a1e543b981992bd158263ce87950eed57d6b0e918cabd706648c655e98dc251e2ae7c7b50fcd325e2c18c96ab8306d46704f7586f6573a501cf751405553610e838126d954ceb16961eaa2f1eccafa83f0a71b17ec3ef4f758702595a4e4d38d2a2e0e045804949929227227aecf750a1a3d72a91c9e712a2553c4fd55018dea14d2431c79d0f4657aa34ec69d01ca218c04b92b290c71a74431809b23d94db63db83f0a07b3bb483c90871f46120c18ac6010629383e1ba838115f9218e34e94ff0d1a1a2c16c87952a5a196413880f5240a026cad280cd01960b2ca68825704b259a46328647053e383c43189c920b5383e203894921923ebc85d903d11f61804707494992920e04af453238dfe0d4296ac7b70d491a7632c869d012e0e7cb0495230d1d4a2ea999197a5aa1a8a7b7d36d25811c8682d909f0e42428a34ec7950f46570434e46a1825e058234ec5e30f2a54b432c866d0cf21a7494593492646026c7b781172c3a18b4065868f2bee08bc35095012cd210c48cb5501929a55344f053238f460e1cadb9322a5171a742f186592692026c9d595cb022e587406582cb0d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x23e447387232d6b1e2c3535695844613642dd567b87024b0268bc6d9285d01f6384855680f701f4000807a851f1f042de42839a2e59ea11cc23904f309e414782831f0d5a3e31287aaad1b5a34185830114bd5a365cd830314c959fea23802b253e017c17a566997960c2c538500584e60a1c802566184423fe2b2dc22107dd448e97c810890f721ec89156558d760cba997c4d1265d08e682f82391f2d587e67682ceac2b1ba43bc55fb8f663dbe1128f6eabd708ac369c7c1233101d607d86d300e9579630185d90cb648cc32455db846a09dc02a9433a866090a6ddc7b5043236eaae7cb3506022cea7a0c1d103aa3d0234ec4090d3956ae05d9485281a00aaacdc2ed04d5301617e8c04ab2f5a3cb2a558d8a322122ac1c2bd05dd538637a94e0aaff2e9c1808bcaa5d717fc9755277858249daa66c663299917e630085f89f7b19b47de5531843659faa91c7552a61544e3df9590a9f31c3cac654cb8e1e565aa55c37b29554e863b093a0a88b1c34abf45c1845617026e9d46d1ba54ade3e092dea4831c3caed472d8e1a1cb28fdc7152a2539d63148e749fff05f4a2245e3ab9e54d213ccfff04ea3e9211cc2791fe1066611c80230f3a1e542f187730dea023c0cc841ca1cb0df41bf8b2a9f2b0c1c1808b9c8047178c01182d68d3b18842f540238f3a1e542f187730dea066411c80232482020c04c869d021e0444167906d047e0ce4b2d84092b62111278bd1fb1e0b3c5c246849508f63c12792cf951e4a532c6384f2586fe0e0c58447d388f642da2f1c2390d3a008c92086772b62023c3e986f5083a178c2224c5da2263c9424191348bc731743e986e108121884ab085e304a9317611c808f0cee1f4c37a841d0dc21a7401192412b6208f43119561081211122f1c7d30dea08e404780830132008c34e810f0222032c165906d256e0ce42f190e48fa71e5496f879d0eea008c1a08dcb067604bc120857d0d3a08e492086772b62196404780830132506c22284090c42317499d956128565484b1b832502322424108905b0fa64342a65c37d164123ee245847920e5008e01188fb0d1a178c34495ea91f708e404180990046582434e879d0f2a1e8c922819911f61dcc37494cb2b620eb40c19647088a51b416b53e5967a2edc1e68bbea1ff19842364f179e2e11f424790fe9e2f3c3423b8f16a073143c4245027a2023fa624c8f1a9e7b28c492a4d619faa406c13c914099d306741074023a48a008a65ccf1b2256120c88047d38fa65a3c18395828fa75954b4a9582818b3e84424907480471a743ce82390f2a1e9c33b80c52b620e2c8eb84410c3218b43e9876f197233a434696430bc6008a674c79525be08e404c86590cda1a7433c868f18ba548c5638ce92bc253e2674c30724c132e611c80c50886110430c87d30ede196467485e30d1e590c011c76f0472023c04c86591972008cb46964d08e532e6073876f0472023c0418cb92cd202ec1664ce998ba41e48518ce9081a341e286909a98bb53fc072868b0472023c0418cb92cd2267615e82cc818b1a7411c80990f464dbc1d687d30ede15f433b808f01061e5496f836f0cf231744ce8445080e4aa46e58521067e35841208357063e0c74ab0925528f240a4015933b0c220284062499d8f464dbc3b7857d0cee1e5496f82390132196434e84090c4210fc4ce868d085a09aca9f902920725894b2a96952ac22f2c5df8bc50642134cacd4c5d8d3a08e404c87a326de0eb43e9876f0afa19dc3ca92df0cda0dbc33c8d07088a101c6e5833f158e09041ab8321063a51e462e4d07847210fc6834d618642218a683c2390cb219dc3b7899d096a1884204808f01061e5496f80991a0e1414674d1f11f4633a483c4d078ede19dc32c879d2bf65a342ce81c32cd12676310840901061e5496f8d070d1e17a41908fe88fa71e743ca8775066e1a7433b86e92b6208e404c83ad0dea0ccc37087a30fa6358434686890bc609acab0953f205208fc4a0898f12ca3cf44ce4d618f3a1e543ba869d0cee1ba4ad8823901320eb404786f5083a1b84ad547d38f3a1e543ba869d0cee1ba4ad8823901320eb404786f5083a1b8496f87a32bca1a3407386890bc609ac2229561299654fc21684b52c3e08040fc87d30af2409c6b0961527c957960478677083a56ae32c84451a0f188468395e50d1d409e8139158a2af3e8c84f82791ff9409e81382791fc141b602295aa84d7017c1354ffb8f3a1e8c2ac8f85840215da79dc5890b1e32da769cbfd180e0f345aa4e679daa11dc769487ba2ae143c7c246d78bfa00fc28c8f3b0dad0316563962524c25a5443d8b3b177e051c0628ec698bb399c8368ffb2c36389462d9661079a3172836d6b320d94c6e249849920e9498698d84d324c13fee7d0909504f23feab59cf9904f23fcab58c37f16655aae1ba8bae9f1f085c73f4c5da67e18dc93284c918b931167c7837106fe3112089c0e502255a6e1e68c56ad2f436c13f9002a997532c1d656938c4609a299fd33f26d9560e26987b518d630bc9619583118531060b4816b18815a3e18396969c3b1ed470e4c5b970a0f3462d566189922dfa41ac8352d352ea65d483cd166d5956b498bc8ac4b2b7c1808ad8ab0b2eac1808b96aad31b4474b4e7f9cfe4db2a85c31d1e9553e6a9289a2a99f1ed4a674e67a9f2) (ReplayFast.packedGroup 6 0x1554384842d0b4e168c63a8ca517062c8c61d8caf02920dcc6694a158b46169456084d7193907be2d185a51a9a07bc6eb87bd196613f45c692df29ea004c010813115822cb40678c9d0292030c68241ef8b46169c71e803f048e35346548dad085a36bc6528a150a9a1374206859f03de07a43de920d170616f496f91990afa2ad40fe822b191e1eac59180c321fe05249cb8d091016228c28d4dd78f7a5b226d7c5a7048e35346d6842d0b46323c2d382471a9a36b421685a3297e08bc26b8ab49b5b33aca5f81f90aae1e4cb644ceba46a169c2d1939d03f207ec115855700fa1e8c2618ca518ea32bc5918b83029233aa654c5db195246643c98dad09f610ccaa44dada97e32a62d385a30b4a07e40fd90251952369e2178689098536561238e309a9b16842d185a7195a10449fa8c290b4a32ec9ee8c431942135c56280e709861e8cafa855729d658c404d8be7049e360a6a0cd4d1bae14646a04d4d8a1a35326bdc4bd097e1e8c6b7c2070ab135ae25e84bf0f3a080c2bd4d678b4a1684b218d639586356626b8c9e9aaf1d542bd4d4d8a2234e26a5c4bd097e1e749e14d3f8ae615d43ce93ca9a6716842d38b850a0a2c9468481491baa34e423e81610092345268dc7bd1a35349670484771bc5346e2cb95792a453426245850d091e11dc28c8e071a3634fcb518dfe8ebb55dc25e47598eb21d742f54cff8bfe142444e4cef8b4a16846778c8319fe0e0c5f196db19f133fe2d285a1120601b49908cf989ae2b0a677c78d03d21e0c2d285a107021cac48188ff00da21841f8810126422b0a675c38119a5335e28c85171bbd334e3c681e903e61e0c6a5487781ce130a271c05709c621dc2134ccb817211ca481c78d03d207cc3c191a291771e8c25a855891370044afe48958c361c342f548938922125420e804b1a4920e6025883890fb03bc015486b8a2e3512434c65d0bd5219e316844c816b00ec05a887d0825164e2d385a30152195c23244118b4e168c2d285a1197610b465643178f7a16f201fc03f08220c5a26dc69b1b5d117e24a8d208823182c34d86951b5d0c5e01f86071c6100fe6ed803f048f1a6c6d340b58b4e168cb72403f9c7a174c01f8e310c061044432886f048e4604413831719fe335c24696e70082240c6758cef0ad202d46ac8cd2862f219c44a8865230217442f685a70b4200d444d8317091a5b9c26d80fd08be34246b594771acd117e43788270f1d10462f68411006a240444d923f1995104667f8cd7008248fa123c86b1176104467f8cf9091a144c12344118822144c714441190d622ec2f68411091a091c43481011b5910462f6803511360c5e4498ccb2dc204046d7403f807e38f205ac525250100fe01f848d016a2194a5e8d6e816b226405a850d09c502d601f848d23025b9c2e985ed016a0c5c208845f10d50c5e28285131c52385c18b8e0288bf22ec1238e291c2e380c2928316816b00fc05a86991aad091e2d185a10b2502d601f848d0d3252f443788271ab234ca01fc03f0bda224c020889b199652f4432886f2302209c8bf8e310c06388c6a680b51ab2354205acccd0bae17542d385a30b3e0114098802b0142117c70680b1017202ec05a8d2b1b2a46ec1238271013d35362d385a500a201842138df89997122c6a6489b8a1a35ea449cccb1aed00fe2d385a501ea00fc02880611126122c2468d4d0a1a138c44d8873084e37dc3018df89127169c2d285a12dc2136c449917f084e358a01fc0f51c3e144c286803f091a5b846b7403f81ea17b42d385a1007e3534b6f84129a9b123c23b8d4c9c3f03d42f68869091e122c2468477007e35346bdc4152596138a6a6c5d11a9a180c6948e411c1251dc70f4d4d9c8a34ac70694771c45138e2d185a50d5a138a01fc041007e332e3018d7a90d3169c2d084db10d2104201fc03f0076175c2ea859f199634a46a68111021e5a222b6c04323ea12dc058856d235a083ab76c0b10055240e2d185a50a1a1ab448192cb09c55bae2468e36add302ac0589186adcf169c2d1864f08b95b96053845eadc704c4015524f8e12493ab70c5a70b4252f4b6fc86909b54e6e3df83f69c87141c20b47d98066033c07a87d8868b54d49cd854a800709d41a28243000620742e58e42a5df089497756dd8b2e4f3ab6dc22d2bed5b661f1870b0f55378610d80731bc1353e05d8d4ea2d345a41375157a052455ab6bc7110aad51662ff9458adab463c96784708d831b0435e87aaacdb35748c792cf81d2462a6e2c61f04d9225e1098215147d21a644b88688d6f1adc35a87aa9b8708843d9966d07e1236606f92ce8d6337146e1820e8abf1ee411283f110b623e437e872b10be231c2dd96c102d65b541c086fd0f7208942d083d7099a1a6c3498e2507e2216c42b87ff1152234ca48943728421ac42af812300ae2362b6ac3810f7208949ff94070d364ea2b69c7070e0a17aa94ac67525295b4632383a1055d5b3e33f84d10d494be611092f8ad9b435c86f850d21755b2e11787c507f95b262cd85bcad8f1c24b62c42d242e081c26152f9a5f2042ab61c30b26d95b060b586fd0f660fc442d87ff115223e4a4894210a221c9a96dd2db26d92ede1838bb6ad7718ecb5d56bf8dce50bab5ecc4f27ae2feab4ac7b52d295aee320920cad7310b49fa56b78f5e1364b4a88c3118a)) (q (ReplayFast.packedGroup 6 0x31d2654c0231c52122c2498ddb1a4218349514c3b897600fc2b78b8312bb1e6c2a684108adf082c103859f0f5610b42ac856f097912ee01f82070f4612ec2ab487d8b261834432c86510f924de26b8a6e90d7167c432886b0f5615ac43ecddf091a3912435ccc5091a3332432c48b0922379a21cc6890872130a01fc023007e153c43286b910d310b45c148658f46141421695488b27102c3048868807f00fc2a7c42d0985136e20586b90ad217ac2de8a0c807f008c01f860d0c0a136c25a844488bb123434a8de2807f008c22e86b90f4656543428689007e17aa26dc0230c1a181427184db1bb6153cb7386951c11153e8c088650d2a52f46bb44db8046181430484db1c8d138e01186090c1a109e2138e0d08ee379a22ec7a31706155425a8c3a807f1a1434487a30a0a005411e959308ba107401f823d0d1a1a243d180230b4226d44e384d7085a4f142228937088e257404d91ff13420ddc1278d7e88bb168422e81f92332283222ec7a3242d109e23d848d1ba9091e3ca87932d8907be2ed85df087231d2011c1ef004602d63de803f8b2e16f2011c1ef007e38f42d285a1084e11742718cb30a9e1034435842d016a461c0118d590b2502d643e842701d616942d0886b085a28942a7840d086204c401584bb0b3e082c2718505007e07bc217875909fe091c7188159165e02d465f9233067502d643e842701d616942d0886b085a28942a7840d086204c4015804903f638f40f7845d09c632cc12386cd1bb6380c6908cef016921f601f81ef084e153c20680e70b26138c435824708ba38c42208cf302025a92435c4271c7a07bc22e84e3196612f425f87a3040e485c6b3454f9c7a07bc22e84e31966109c6b58e3d03de11742718cb3084e35041238e31007e16942d08409085a10c42178441144a1d642bd81c3037e00ac02481151ac5138e22e842703de16942d084e30a9e10b46578cb48a9f138c21385a50b422e0c65a81ef08ba32ba271c45d084e07bc01f859f0b4a168420684e3088e153c5128cb509de13b4a3c84bd098611a42b8856903f6082c9d7853e89c7103421381ef007e16942d0842d085e289465a875909da51e42f58467230e080c2cc857888bb109c0f7803f0b4a1684203845d09c621ac2168431144a32d427784ed083200aca3c846901d6461a435c4070b4a16842a78a25196a13bc27684190a4251e46a584c308d221f22a7c4f309ce287463a44e388ba091c71e85a70b4a153c718843d19e6385c2718df08a9f110c718445d88ba38f401f81ef084e153c20382471c6210f425e9643097e1e8c2c98207242e16942d08d588b2716942d08937158610b42798c7488bb38f401f81ef084e153c22e92c51a7d153e282841d009a21ac714856908bb35142888e16884f07bc123803f0b4e16942d08cab142e2864654854f1b5e36542138e5b1a11109e2a78d95087a169c2d0803f048e07bc2d28cab142e28646548cd70b461d646a684f30bd6192c6f88cf31c06015c2138875110211742c9847b1b22197c71b4df7809a10726a6c57b040235342a94cd78a9e169c2d08a19142e169465581ef048e00fc66b8ca71b5f10646528d4d887a38c2675c1bf0055335e1238e31007e153c28292a31952169c2d08a19142e169465581ef1c7a33ac684949919ad34262d285a10b4e32ac812929b0c7e53ac5928bd7156e01cc6794ceb807e153c21e8505254632a42d385a10b4a32ac2a994eb156e33cc07e8d2099af13d427985690bd611ac015804d10d638a22a7c5a10b4e07bc71e8cd7194e153c659cddb0a1a144c70b85691c51153e65985a70b4207bc65484470b4a32ac66b8ca71a12153c27a8ceb1922069c1138d4c9967169c2d08ca9088e113c30e803f0b4a32ac0f78d090a9a153c66b8cb30022593c6488d331b5b36b41cf86489b5b169c2d091bf1a9b135c55b4d338f76562a659c5a70b4228646548447142e169465581ef1a1213d471e843519ae329c0158159196534965eb8647196134262d385a11c7a00fc0f78ca9089e111c30e85a5195610d466b8ca7142e28643ac8d410af6070c0df802b02b233aa66bc5a10b4e169465584e7195f166429a4ca98b4e168450c8a170b4a32ac0f78247007e32a465784e70a7601146488ca50882378c692848d091e391c67e8d28995f38f401f824703de32a42d385a11432285c2d28cab0b3e329c71884410eaa32bc2a985511a8208040fc820902fa22542bd846b275d32be2d285a10b4e32ac0f784f5194e38f401f8ca9195e024c022886b1a1238a2657ce3d007e07bc2d385a1194e091c65484450eaa169465593dd187a13cc50c8a17195e08040bc8181164a34cc66b857908d617ac31d8b23196134ce2d285a10b4e32ac6538caf02f200fc0f78ca909ea34262b48ceb9c7a169c2d08cb39a663242657ce3d007e07bc65484450b4a16842d38cab09ea155c03e90250f261e6c64887750ad234cc04e86489953169c2d08a19142e1694655843f008e1074652c4e7288a50042a9879b0e2208040c085eb08d615ea63ad479097a130c23382072dae17aa61dc201040e51c42bd4a15add6376a208c203096e15ea0f7c5a70b4616942d081ef142a32ec65684111707154c2a882070f46130a591c37b19a52ad69c883ec942b48d40f782471bae1ef496f919903f208ac50a91b119d6) (q (ReplayFast.packedGroup 6 0x169c6558179170a0134023804b1922069c0d58229044e31dc55b92bf0186316c688454f8b4e16842d18cad0b4a32ac50b8a190ade329c9ee8c3d170a1b243c681e903e61e0c592854f097656ec658456f883232922a7c5a10b4e169465593dd187a2c9425d8b850b4632b4384807d280205f465381490a9e34d439b8cb28a9f01340b044bb86de0dec1b984bb196231dc271c7090f861d0a25cc5a1007e169c5c281ef0b4a32ac22284470972138c0bc809d00fa1922271c1ef007e169c2d185a1195a286450b8b85088a12e43ac844700da169465593dd187a18b40118b250976138c38489031961138e2d385a1164a18b45c285a51956168c656859f0aae50040fc82070412329c0a48cd319621cdc8d3906d1a6912ee1bd83771a4912e62d385a10b4a32ac9ee8c3d0c5a168c6568711253618eca008b251962329c0a48b2288bf12542468d148873117c71b44118eb2164c2bc41ef83de008c30286090ba200fc2d385a1240a104464880230c12183459744119a561a5469441ef807e169c2d084e3192100fe01f82470972169420885a1144a289c21c81ef007e1e5464f84d71586039c98944b9882216942d080230c12183450a8c9e896f3d948d84439807e168c2d285a10822091c65d44118f7a00fa189c22f0b7d07be01f87bd0b420c4c2d1803f0f261e5401186b90b4a07bc65d431380461ae401f87950f220c4c2088439195212dc01f879100461ae4208857704021e4c2d285a10aaa327a25bc03f0f22008c35c84110aee07dc2df44398dc6008a208c03f0ed6008a189c4bd0822461a0f7c42d1ade130a01fc023144200fc35c81ef085a35ea01fca21004600fc3068605273107be25b84390626288201fca21096e12e4435803f0b3e16840f78a1d09ce21a225cc40d081610243ae41efa8f207bc63a87590bd6119c8c3820b12ba1eaa25bc439144221ac01f80230b46168425d8cb6887328842168a21004610e435c8b828873168c43585a1087228ac5148a21007e32dc25c94790986081c25b802317065b5c293859310ca328225cccc5004512de43585a10b4610e45148a2b1442008c25c84b71af612f435c94788973168c2d084e3194112de2168a208873288421c842d1a9510e6510886b007e008c2cf85a10872080c10584b9096e1adc2b7879b0e2215dc2738a1d195e326221cca2108721e742a74439944210e4205886b007e008c2cf85a1117610b42618ffb09ce15c450e8c9910fa288a45dc6b90aee080410288bb0d6d2886435803f0046168c2d285a11976289c5128cb514421b7c3aa86f128f24f3423385eb14b216842d2886b144e289401f8cb500461bc436f85a3197628843aa9479279a119c2f5859f0406082c25b8577295a149c2224a59885e130a511c7590bd6119c2bc4a2190d616942d0803f196a168c2cc8cba90d7375c435803f0b4a325426b92df157521ae8cc81f903f64c0a25dc52310d10c4e2b48868807f168c2d2803f062612ec5c6886b0b2e4b8452c44bb807e2b14189850500461b2425d879d1442170c9e781f70456288c9ec85770d72498c01394790c1a18145604a238f1a168c0f481f30f0616945c795bb1659288625d8313007e008c2d185a50b2e1dbc5118a212bd112ee1898ac5007e12ec1b78be10b2e0fe4a7a8b8e97c316f41894b8f8b461694640838116592b065608022897712ec01186050c1a2b06304950c89770c4c01f80230b46169425d93cf2dba1dbc64e83f9255e0cdc59686b58292310a25dc313007e008c2d1859f0b4a2b0464089f113de165c68d84bb08ce170c35a85eb03f618942614ac18f1a2b143c180230d920c4c39388ff10c207a41f885bd062600fc2d185a50b2e327426b830715822f8411795f6965f12542478de688bb117471b486b8b4a2dea189c5a30b42169401f8cbb0a0a008c2cf875506261dbc64f886b09c62cbc8c384bd0416039c20886b724c6004c43f841d1e2d2cbe2d285a100461dbc5128a272bd121ae01f802306261dbc435860d0c0a5432435c5a10b4a00fc0118313193e1dbc5978c430a66168c2d085a51976119c5128a2700461b84af4886b0bd52cbe2d185a10b4a00fc65d8467004614141898c9f171e1dbc5128a2702922cbc37095e90bd621ac9518c2890d7168c2d085a5197621ac31284c301ce33e2621c0231aa212542468d0528da34e2189c5a30b42169465d87550a0a310c64f8b8f0b223744189919b285a07dc63083cd19064abc1fe8b2f066e05246a243139ba2168c2d085a519761d54282831309fe15c46a483c90292318459783cd255e320a621d5390d7234fa61dc1c50ec20f22614c5a50b42135c8928ac2958b00fc5628cbf16631ba40114ac5807e008c2d185a50b7a1ba45624a5989ae2962562c597197912ee3aa85970f5607f42e1403f807e07ec10384bb158a46642d185a119821c2490b4ac58b42168c011803f097630ec21680f11852039c562820b03f6080c2cf8b3125362e0c9ee9169188614ac6c19439049e02745f34cb3888a51542264b318a0a008c364878d0b4607a40f987830b422cc46598c4306f655b40a48b9299671b246898f65238e0dbc1c3951500e62f9a61dd38b007d136e2478d2a897700fc25d856f1876257425e856908ce1c4401185a11966136c662c60d0c0a1112659c505195132be205802310fa) (ReplayFast.packedGroup 6 0x350c3f4852b1c9615e4a498d8e824f35b41ff8db90082180450f8e35199204941f083d507ca0f7c71d86af0f9a373c19d833f11d220744118831023a238442986d50d9e14140938d8f290a197c1648e011b4a120c449839f1135049e35783b106323cac92d831b07a20f3c1a5834d0ca619541708127039a34ea3e6cd6d1a3e373c50f8e350596363c1ff8db90d5e010430088e907622074411883111c249247009481111a1b521ffd46b1c2a0ffc50b8e3a87ff51ac70a840f07fe180436483351a861f342878d5f1b9d287e50f8cd89463193c9844a1f87ca0f84a428e01090204946b68da504e60c52446c50d0a2638542b48e2683bf223462192452652077c5838ad683bf310c9228b151642223407282f5060e2b9c12b95a51666077c26992ef0b1e2b5a2d6c5ad26ed25869b9832e92bf0c2c2688ff8911b1e743ca896112be223450f48b7ad4e3cf2446c68d164e2c84264888d162a2b5c345896112be558445b8a31160d22de3368ad70cf24c9418581991491223662d92351665079e229874f03764d2c5c188b703ce22342584c5b95ae086462d868d164e13343da879d0f2a19e44b0895f18c238742dc866d119621846408b1525f62c1c48687730d765a9c92a4c818d1a2c9c26682190f6a31842dc88c522ea316c33c8e1d0cda4914524942518eb02fc16b4c618b1e2c8262dc199188729241858309162a544c5734c3d8a7e52c429d49498a5a1fd6306841c83bf2c842698b15044a1fd42da88c511ce2304443880903bd236e18783388d4b0b5c05f936683bf242404d8b1512be25241b786a507d20c049d581172b962be405f80e5055e0a94501864504b2077ca1d933b027e510a352c909013603d458a87b704e2045c74580bf00f61f9446d86a50ce236347d046a58d4a1a8c9ac84a68feb2c542c78a028b93048c6af85c90fe9043602296e2820f041c0f3810c98531ebc42d885d11f2239cb5a872a964b0f6c0b4881481bb037458f84c91649037626680dc97c3049466a827d1aa922867f085171fcd147e961851f114223025c7c0d9265d2e36387832106d92e0e2dc93950acd2ce63e183a707ed0ef63c283bc958b2b145958b298f860e741fb4ad385020a143954ac58f7e544c5718ad3248a290c10a87af0c6e0c2491a8b2909b20fdc1b78ac51b7616e43c58de496631d6cad74b2f89aa4b9a596c22d1f6117ce02a85f30c712c8e26c91972485078607886c103c12b162c78b1886331abc1d883188f4f1e743d38795295a47fa561c6e90e811f9e3da969509b21f9a560d0811de6123c84c4abb93ca2784015495992b22554015429b8c6e0a6a52cc195144f08749d44a23892612447864a2194424b247e64a2188fa123c7df4a178a1a212250ac65d08e5257610e96c0920718f432185ea91771e6c1e448b3aa56083a453c48f090637f244ec89d1dee3bf423b8efa913b477485c847d216d224e7ca8bbf05fa300a43ec48d1e5121ae7b2852b067521a62ec85d10c9121968a2850d227517562ee85d50c911e0e2ef85d70c911d768d887ee8dd71c2c1b446db863e0d9235ac7b302d6569cac04651813a06aa2dfc3072d39167e09283e107c62ce41278b5a8ae3093c6174537a52a1dca26dc6e91a6512ee328867289733d0476281d31dc511ae2ff91e31139117e26985b488bb092c86f90d70a1a144485d92c51e9910e635684e4837f06fc09e4435ad2a47a4b6143fd83f20ff2213c8b3114d1046aea819283e71bac36d85ea83d30f9434587aa807f0864979402383d202d401181f3007e169c2d1841128da323c3b7843883e707cc208803f0046169c2d1876f191e109c90f845e88230c5c0f441f3816a07a20f7c597233507a62d285a10b4e00fc655802303de12e421981f308821bd40f48b2502f210446d68c90882316942d085a7007e32ac01184b903e6110437a81e9164a05e439b91bf0b3d07a62d385a1170a1ba40f441f3966212e42d285a10b4e00fc6558435170a286450b85a3195a008c29b841103ee15bc0f48b2501260564a1c41e98b4e16846538cb10b4a32ac364878d03d207cc3c181492b760dbc25d8d45187a0cd48e3441183de00fc2d385a30b4232b450c8a170b4a32ac25c84330eb210442bd846b002232446ae857108b9104623585a70b4200fc29b8ca703de168c6568a19142e169465584b908662e1401186b909b61044648859110ca224c72244db804616842d3803f0b4632b42b4876f1922136c2b8c04b0871136e22780431e0911ae2d385a1007e14dc65381ef0b4632b450c8a170b4a32ac25c84330eb210d45c28023083a136c35c84f50bd600ac2278c9108d615c42bc8b2502c21dbc35a44db804600fc2d385a30b4232b42d28cab142e28640f784b908661d6429b841d0aee1dbc22e445f88be136c6f3445d8b4e168401f845d192115c601f85a70b4216fa29bc1ef007e169c2d185a1195a286450b85a5195612e42198759086a008c27385710a6d16fe04c859f956e135c64845718a5a10642bb856f838633aa29bc5a50b42169c01f8cab0b4632b427384b9086a286450b844f0ade070c0df802b008a166429b456f8b4a16842d3803f1956168c65684e703de286450b84b908661d642cc85768a9f010cb7644b98b4200fc2d381ef1432285c2d28cab0b4632b401184b90ade153c20e85a50b42)))) (q (q (ReplayFast.packedGroup 6 0x4f5c20487a30c42591cab0817d11e252ba658c9930616246a657c4d7099229a2372cc810616299a36ad3d700c2102404794ff29a2039415e82f500561e8c0be96468b97018405e8caf0b960e241b793d711c22b14036841f0cee19d4655964705ea03945b386e52a621b542eb4caf817a2384562806d083e5a3433b867501325894abf829506de32ac599859f195b084cae74cab88661c54ac945cba7ae47ecb23843b05ea18949de43978dca0c241838a3c817b172c3f7823d00c2102405e809307120e5c1b19412995341ac53745d7946a167c53640bd817a45543f78e750c5208f456284090bae0bacacf86090dc20ae236ac59f1b39175e05e8061013e010c16645c785760b321cbc7ef017a0e242e383971745172e03086290fde39d405e823d158a1104204801101d2027c920838905720a5430487410b8e2d9a1d2c30715390ae692a85eb0cbe462a05ec061047a2b14204808f013639d464f82b9074a00ac9e382bd0d1a487433b80bc874b026c73a82b92b9252ec11e86290fde2b1436a83a50982172c2c9870f0d7657bc1b445cb8daa0ae421f84411952175c2e5913b228a285c8804ca98bae55c4145914f142e445236acac5013639d465484c100c2008411e8409021a18a436a968a995304ec0308021047a10240868ac5013639d43f78c9f243a1c540be8609067d23be8a28f6b22563f5447790408573026c3f78e75047a0184204933b02f60ae2652c7bb0e8522864508f32993f196432f92f68573018431492390042039404d83e502224f4409a82b9193b13041d24c8f991e3f1c23b8fd0991f123423d8fbe98874f5cb0b8c4299032a641848bbe98c31c0c0b591c1266d316e24090c69887463c1784ba3852a2d9a5b4c2bf059d1b9651a830b15bd17e6b5785f91f8e17bc7e246d98db21b942f54a1fab52287a5b3d66906120c1c5524b6383f606a25add3d7231d20f641e84c0969b0c241858bc296672e8c1808bc4964f2e8c1818a6c961b2e9c1818a70913f1efc44f4b079efe14648b14ac58882457a518c6250e1210ea50fd1050d324482479cb9d0606299a478d29f2b0523862209156817b5724a5d80bc911b102417892d105de0f443d1964702fa4a7a438c30705fa301a1e8c5e107a109fe13f8ed88e5b1024219872d0bd520c618282f914f11fe60fd82f489ef434424690dc89e7039c0708470817b1024219842d0bd61c340be8555285600ac2798d87017905f6204843302fa155427b85ea8f9b529c06747a185164012358c3151f5d1abe35886ae8ebb122c7f446d58d72164a367c2d7015e0b3a358c47709063c6a357d12b091e3c4a32acac5161911563008454852b10fc220865322be175c14a86550d5e1a6c88a83150c020104245847722e2456489b88250cba51dc436914f082a14343b791608d5f0a542eb915f22824404aba8633062a46d40208825104621b442984150ede44fc874859110e1195614a85d722be172c78d91012aea0c5424c876f227d194e868869b21b5175e7ea869b1fc5172e34d8f27222a123c18a4295852a0a1c7f145c7870a50d22cfc16b238250da2b5c7bb0ee61e6ca17456981ca0bd2295c7090aa9148e1848db288e708642c185b88873134c2c78e1c88271c54ab243ff8ad23d921eac42d10ed0f4615f91d8874b1d7490e43199ae6518a15cc4730412354a11bc6650ad611ca104cd4f25a211ba0e4c26d23ee018c8c5414f829e10e2081c1c9020508161158177072651820e6c58d233d05be0b4816f2955049e1d29434824308540619230823b134c6dd40c9879a4bf2005c37326fd000e0928209041607f4102800b1b7251ac70a80031c4e03246a18331066a35b43588e3b04ea33fc2ff8cd111e503266b6800b1b7251ac70a80031c4e142c6e781d302460494104820b03fa081401e81510fee1fe441188f119fe38ec19986b104ea5102001c0c9001636e40018dd907c20f8c35d832f00262522064ce3b001636e4a358e15000637643d087990ee6372c6a185110d5a35b42ff803d0daa515c8e2400b9ada373c18780031bb203246c7811d024e350c19f803d28da347c052800b0b8e0482093c0031bb2101c3d087991b9614bc16a8e5b236e51b42e785d70a6d047608e8e2703fa1e642e18dcf0192363c1d8830f024a0f841f183e507be350c19f833903a61b241b78b6316b62d9c5a6859f069a08943dc82db07420fc46818b68823b000c6ec85330f321e843ba40c98006376409283e107ca521470080c9007a00e46a18d1f059633b471a85d11b4a17ec13982451042474c96291911c4d03261f283e1290a38040648e350c9e0472064c3e507c252147008dcf061e000c6ec81250596197c68f82c91b4a00441398243104a1fa40648e271b96252419f40c9814e075424380c8823b100c18780031bb2049411b85fb239247147138827023a38ec19f86af10361854a3d8e2e823b17ec0018dd928da347c2448a308007049c6b683ff1b72010430083e107ca373c00181cd238a2094436800b1b1e521470084830825002e8e2881d023a20c405283b10572002c92485cb1c2a380418d86b90a4615a408f8500800735b41ff8db91b9e287c71a81270082103c0928209041607f41028d1f05660b2c6c783b100060cdc35841cd9c4e35b409380410c021e841028499238a390ca5a88251c2a) (q (ReplayFast.packedGroup 6 0x26b418c857d196e4fb218cc92b09b2088c11889ad0d0245ac18c866d2d09179e205840d1aad177637a8778895b058c25645d5938205a44a84231846249142ea89f3197e1d54205840d0af607dc2cc85e70ede08c40728029003e177400b819905ea4bdc16581130136026413681612b3d17564c589e713ca235caff897513f6160c118867f0f6a079c2ea89cc91af4e7c11845e784624e7c2f347458b2e32fa2f3c029003e009400b8abb13f6262c4f384c712ea163c11885d5139a06d410c84070816103478b80bf0cfe1ed422f81e7118227cc4048cbf0eaa16642bd89ed27564e5c04c89508bab06649944319880e102c48989e484631d142ea83190461156610d807324d908c6957893f0ab215f44c582308b731ebc2f342318f7e0feca8982308aa745d446285b88463086c118897f12d2261406c807309b21ed42a985b88bcf0364268867f061218dc966435d86ba09b22a9c309257112b6204840d0aa50c660128017019e1d142ea87bf07f607dc9579389246a15642be898b080e1024205840d11ae26640618f171e1e34747838f111e323ba4336876f0ece3c842bd86ad0a1a0c644eb8a190612179c4cd43198186085406c8453095a28ac4ec895b0f6a349ca6781b524fa0c6246bc2150052007c0128017081210345028a0f13aa25643da84cd0b4e036492183d9036a49f44658a0b164a344c4e245598ab248d449c4559923208644c5892f0afa19fc3da84cd0b72231c49a893d0f86262c49785a7081210349c4892707b224c446b86f7164e0fec49181f90e06156449949358f6a15f448c8219131624bc26685b9118e19fc2d38409081a4e2449383d91262235c37f86fd1246344c4994931881610343a3874f126a1efcae3857a922b1ec42d945d58e8a25f448a89230baa24763e18b26922b175459c891d1afa245248ec91d279e24e40b483771afa1ed448a8919257a33144984b39967217564c5892f080e102449e8c650baa23d449193cf127233342234c65927a262c4978cc10c6e247447a8923279e319449c8ccd80da02746684cc1927a262c4978cc1199a4f3c49c4ccd926224f43d78407081a133466685b322a6446c461850d11f21ca4669c36f273533063d7898b125e19fc2d38407081210349e789390a6a3194364806d198224cc6898b9f12463346a8c89149983102c20686fd294638b46fd8cc1126933362c6891899931204896497d8e8a009400b80cf12f93316203840d0dde14d22f3c1b5271200a42f388f5065e33148d9813f07320ce2662c7ad2b2133063a3857293031ebc31b8de092fb262c203840b12fa32fc91a89991302030c78895531e3932fe205840d1ac9266626a84cb143125f64be9513133200a400f8025080e005c20692af24fe25640398e4d2a02058265ec67f2d092606205897f12fa2614a13898099771efcae39266996f24ac65ac9e5018625d2658c025002e033a656c31d06751d164c589e7195a27ec3da892b0446279433f84d101b2009420380170812102c4ba80cf0b1e030c78b8d270cda01b43a294ce995b279c205840d195a27cc3aa85970ae532b64958025002e102c4f280cf282a25d2630c0c31ca9262e3468409081603c4262492193160c1417c89209317247417f898a97474534889850d22b92e7e204840d171305e42a94b3386164b523bdc0f10ef51bae18e86ea964f0e441fb4ac582d61ffc45494910a16151a534c7ef27ad28c61858bc890631db43b387aa85f720c460182fb15310fd61fa8a6691e70c741b648f1863a1092470c38f252122361c791fa8ff3163401f47a1a202451428c8f6a8ebb16042c7858b1711194e3d095072d2d09fe329827304fd194e76f828b1d910a564c48301132502f614a80bd11c22b14220806d0eba194cb4680990cee19d4b128cad26de589420f84090e161c24b6995851666264c1b98c608ebb0a543dd80bd158a1104030840927ae28c4a178d170c121d8c3ae8d7d248a0fec04f81fb03fe00540f482b88ebb2b14220829500c202f49eb8a31285e1d8c3048d170f76238420487f929fe03943ae82f48ff332c494a925522f207a23aec7a30f2a196439d86090dba1a72329cb290529175e53783031749172e32c865b0f55124e3ae902709263c222cfc16906f6501a1facbbf05fe2e7214ac5cb248a194c05e88e1161a172c91a83df052a0fec1fa879706de4abc05e88e100c201b420f809f0022010c166842507e6557c2cf842d2c1e175c3fc8413030654a22ebc303173e2e94268945d27be53ea1f9cad9060628d214ac653017a238458685cb158a10fc030806d042208a404f80110086175c1f982948baf48d420f83f706de167c21692611aba32e4479459f964e167c2eb830315b1194e2e580bd158a1efc9eb8061081219dc33a92af013e194c1fd8015008a07ec17a87a30c42591cab0855527921ae419f47f994d22984537951914691b563fc83fa8ca707e410394108b9702f447084410b961b54b46809912120eb432946d58b9602f44708ac500c2107c20493d70cee19d436a86e5195e2e8c1d680931962223447882bb05ea4f1c0688cb5086632dc5328a6914c2298c5258a6d07ae169c33f81b5042e05c49e984b2996f0c2c5e28bc1176a2cec5d585a502e251741ec81b5042a4f4a65ac6750cee102421d92950e1a05f2478c6750cee) (ReplayFast.packedGroup 6 0x8fc7a58097059e19b44e8858f0819279e01995da93cb141422a49d987e21c9c42d42db812e090411e823f2076412416d9000938b03d44af49bb8dee523a4dac4d312f126c6120823d13610ff6120823d071a0ff24d8c39106352386120823d11c10a061408f8c935f18dc353407d82f201f24d6c23d106926ae11e836f073e0e844a689ff027253ec03688c3055223e49a9434d848208fc82583b120690d2e1dc834b069a49324d4c0d925f126264c183cd13b524964948925079a245a24cc2210931109e2138b02812f025ca7f895e92d701cc0ca4097812e25aa1e2c4d325dd025e4e089a9012e275c4d587b70482085c0da83cd067e0cec09f836f07da217c40783c4928f1d543ba43c583ae02fc12a409792d626c41e289d71356090411f8f4b012e26244ec918d135a0b543b78769135e247c2e189b4923f134c2c792f0812f25ac120823f1e9626a40da89b113ae26ac3db89e5123e0b3405f89bb012e251a4ddc9d71356085c4e281d7101221641f683810dd226ea04bc23d012e0e7c15249e584e225ac120823f1e9626a40da89d71356085c4d887b701ea0c2cb2d885f10ba203c47389af2c66030c26b943f05aa3b3c77a81d70b2219b44e28d0b0d4527664eb89ab123e0c2c3db965b10ba239c11e823f13120b3cb59866d0d46135c4d749b193ae26ac120823f1e9627944d443c593ae26ac120823f03ee0f144d489d9136a26c44f2c3cd12d526c6120823f03ee0f144d489d713561bd44d8896b1ee616344a39335044e247a4ecc241047e07dc1e289a90422275c4d5822b045e251c4b5891f036a0f3418580c910be203c4e281d7018626ba4e2c1491389275e11f92452c660b324eac23d1fe527361c28241047a0ff61b383650f260ff24e2c6f513610ef610d8073031d0d4e1de83529383090411f8f4a935b0c1c3db80bf29fe26bc4b589a9135a0f340da8ce10b2226c411794be935b26bc4da896b1352163cae0408b8f664be203fc017044e26b403f808b26764e8a4d6c017022e4acc071933a93170c1c31b898a916f005c45b49a78f62536a393c6ff02d21ffc42288f9032652ac393813f2839268e346961693374fe465149998c3e0a8493a498d802e1b9c3cd96bb285d262e11284cd0cfe25624c2d581247a50da4bfc0b1266114b629692a892fb423c84c8f4510663e82383c7070c5523ee4be88fb211211dc83d497da10a424c23f9074897312e47a449759e0643ac0e88f5292d308642c784d50186349a4afd63304a92416482968c8353005c10380eb01de06b408681a88b93073c2e443a5969a0e9453546e599020c1c372495b831a3a324acc7b71b2d254626b84c91481250e32383a1127f026c157493d843a4b6ca4849398b16467a49ac7b91edd131e38184c68823168c2084933a756550a2aec0350ab910460a4841092631bfc1ba8726925f42f4780492b8f361dd22dfc37f0b7d0ad62d382b4924f54ec03c49078dfa241c581492387020874b61474d8f660e049a8474b91a61d2c3a688dc898f137cab141e78b02131c0f34921833215a248cc21f29d917063de85c092274aec2db48d782d65242442c223257120fe18e83388f1f0be494644b3806217c46e342b58d060ad224cc67f12bd121e404936688cb3e5c18a905082531acc09443ab87561942090c4d702411036340830109a63872205d47d2cb5102606193ec880f1804a87431b8e160d9a094c12907620c6c41f924884630034442846482db08d42fd864f283e4712014c6af197243f423e8f08804b317424c90fd090e3c2200fc16d09b24d8200bc01f080e21243c78505104a21b4a5e823108161abc5ca8029004a005c067809902c108c6206840908ee08c489d440988161034899850f1ecd101e2048fcb08163f3c7ea84ab003e11dc20384b31409101e2048fcb08163f3c7ea84ab003e11dc50284090816262c25e84bf0f2a07ec7d183fb22d508c62878f6a803f101c83c84071f862e5403688d7003e0f9c9579235046249fc94e822d2836403c7d8836f070a09cc4d3898d1286556c4d1401f803e0c1c203840b21fa102487c89191316244a48cc01f080e102c87e840921f224842598913933612ac88048d7880e3f0c20490f9172a09c446b90bb053a0a8c1cc900f222a007c2fa8245103a45ec180825291af0dbc46b939b003d235e20383e921c1126623f84991e25228e0cc92f6902f3ee41448ea08f871f0c1fb4745a9ce09ccaeb46539d523ab42408ebc8c2f3f9c2f3c5fd0c71175683c83151f45157691580788a871eecadf40598c2e016228dcf3922323e042879150895b1e6c3b9431984ae0a9211cc6530471007e18c8029003e009400b84b3095a2aea259c4090816590a256c4ad13f6168418c8231135a0f744f395ff0d06037c2ae89f3197e16642f389750afa27b40d881f7043216d446188bf1182228c44587db101212cc25885d513e205ac2a1817112a2270404c9189027e0764241851a8bab10242068d13173e17522aec4ad2bfe279c229840b225512b69cf8319996224ac65a831913f61d144f9823122d6102c20684ad1dce157477544ad863227ec256823122d63bba256c74513e6168c118916b135a24ac06b83dd0afa166c4f2897513da135c10a81b70212205c3f584ad243222c44f89247160605c415889cd2a16270218cc92b0462))) (q (ReplayFast.packedGroup 6 0x2e56751836c8bbf177c2f54b4d89360c5259cc61d08752cbe01c9458964f00cc2354abb86fe3432535c69b1b5128ae01e96a8945323148ba8a0c8f3f13446534797945215f43cf87972c9524660b58918945328ac2d58a29145f28bc2c68c96945f2df42bf8b78945728ac5178e04945736245154a2f88f2384a515c5ab0b5e487c71c849d1a4528a62d485ab14522e2c5bf8585172528a62d485ab1c360ec464c41e18d1a16bc1f281e08d3f087434f4a258b2e4b82342c7a30f2a1a2434286d90e7d28763819562943726ec9b74a198022006405b809f034633a2508c0432759283e2948e20941b088c0844a0b8f6a1a9a204c58f081101660b4816b00b12826320863b0bd528163da92fe9407030c8fe49ff838a1d84adc49fb838a1d84a1684ff079113b636f84ed0a6927de3df964a93e71c2c2a149f181de00aa4f7c9c7058634b42f549ed89ce4fa42cc95c293bb136411192c688531344a81423b847610a2272c12309c9177e2ef861f0c3a01ac01549db8eaa1dca4ebc52524d1275611a943290f316542e181f927d1016643c805893a3187c11e86050e6a469c35b86670bd52736310968e884f109c26349cb813a5b4200bc0172b550ae600b82b88db3005c36c49c7802e4a524e2c01727b5270e00b8a1a87a3005c1e8410d802e0432481c017120507ce00b81f28a9f005c2a74537802e14da3acc0170eb1225600b88948adf005c2b749bf802e59fa4ddc0172d7526d600b96d29363005c9a249ad802e36fa4d5c0172089267e00b94789327005ca50498f802e50f24c5c017278d262600b942a9307005ca1d4973802e504a0aac01702a925be00b925492db005c99d495f802e4762380c0170e01253600b923a9283005c9064175802e05d20b9c01702e5060600b81808103005c040402b802e00aa2f5c0170bd50d4e42d8857108a212c1a94209a31e082487f92ce927305aca8f431b848208f41c5831a925b18dc6144929848208f41c492908b4b174c2d2492586f6556a48dc37f13151e9e3d487a68bd31d54b414435844a10d21fec5e907f90ed62f483b48dd70e2c37549178f7255aa485ccdd17c1238e11096c28db705ec36d48e18e0a345a011c0231c21204600b82d9012e4a7a3c7c219102116962ed96008873084cad64413abea21da206c3e714050ff63879620877319fcaa743b787024d1a1dac70f23cd0ec62c88f3a869b03bcb14434b86e6512a1a4d2d12a110be6073918685bb135449c42dba9f60a561bd8727118500564af939f002909563de936a83bb07e41b6401593ae077411f8097002a27dc16e86810f6a0b3c14a866d1326278417c84d3299e26ac3168d78802b090411f8f4b002a262412a83cd08190956120823f1e9600544c487b905ba16840ee834d012e0f7411e896f136a0ec41da868106020b3c7f7866d11c60d2473f41dd84aa07744e389cd13ed09560ee8015048208fc7a589d7137e2714492825513260a5611f82cf0cda0ff212ac23d13b9077600a834d048208fc7a5809707ba08f44c485a105ba1ee40ee896f12da0ed43408301136a54d445f88cb11a6218437b95ed25810776120823f1e9600544c487b905ba025c1e68681060258e4336935709a6274200ac015052a07744b689d7137e025c180891f1385077614a8241047e3d2c0ee896f04aa275c4e54255848208fc7a580970602247c4e841dd848208f416d9001069a0edc14a834b05ba257c12a80f5248a02fc1dc897305f2077490a845e87732784922892c86970b6c4ea8301012d0b8e97a921b05d10b6e1a6829505ba0b6c04b82e105c616841ee83b70f6a0d2a16ec225044608644b99245122d0a5600a834d048208fc7a5809707ba08f44ed8983138e06d416d895f059e491433689f72656085c3db86810602008c7f982e1069500561a68241047e3d2c04b8015052a27dc4ed89830d020c043db80c910c2284c5068241047a104c51285a5047e3d2c4ed809707ba57042be85910b1228745148755117228bc37e890b07720b6a14ac015052a0d3416e83b705b50b76120823f1e9610e214ac34d012e08f414a82dd05c23fca14ac015048208fc7a58295087327b44b74295802a090411e8413012e0f7414a96390cda10e43c7897313de278410c87b509a62cbc408927d125246bc09f894d02c60e4c949478f8f1e1ee412a80bf007d1e3e112878f012d10e600a834d08720be23c7c9790d020c044704439844a025c1208681060226ec1dc904885f325cc2c789e0852b005414a85a1002a090411e8413012e0f74b1c866d07fa0be411292f510b6217c47c81f502c60d941b6836f0f261e6c38584390afa1dd4364878f0d0223862698ff88f1f28249c28a1088731e3c04b43fd812e25cc4f082190d020bf421c4295812e0b644c9829513e10056120823d082608fc7a5809707ba007400a83fd11c226c4922809f0f0626b44c789651342267c4a0891b036a1ed406b84d924f926ee2d0809707ba090411e87b925ea217c42b81f51376234a1a6c9d7069927c64b2891f132d0d364f88097047e0d344fb8983079a27ca1a6c9f1048208fc12a82cf017e0d344b989e1036a1ed42c784d3236604fc821876f067d0d3604b89fb079a25e418084d3069927ee04b823f13e70c0481849f1848208fc7a5896f13b6090411f8f4b13db272c206c2190482) (q (ReplayFast.packedGroup 6 0x384e4da942e9c2326d46bc87630abd356e6cc82731ab5383e703905a8233572408c836d01c2090418f802a8e8b1d14b4f4417a0f2105c7d14e0d852e0a2c7394e09817a3822249c4932139382eb528e099f46212483c4e079d2e0a247d74e059cba4142701c21707e138062be85dc9bff000c2d44dfd8eaa157a6fdc21326791dfe0b5821f257a05243bf91c29bf305640a9802a9be70a3413a8e7a9be3004c4b048a78566229c6ec4def849a09a43d5c1250f5505b6201816c968b17fcb1d45818b02163c5a24deda86e2f126f3c4ff0a35377e1f181750056083c09b836c8a5b14b42224ccb8ade332a68ec0211ab928865108ddf1da12ebe5e18373175d1f1e3e38d1c99430c74ac74a2f8eba328464c858716fd1d763ae8a2e9bc737844ae8bd29bc3378459e858b168137862c6960c97772f245f58bbb168e2f9e3d995c092bb2f9c2c48b4685330a6474c471187022572219c7110865377e5108e6689f313e48cd43b782d60eda6eecbd515c22eb409c8bd29bb73e247434b37802a1b643b9468396922cdc1ba8b3a82e705d40b983ac8caf407c80c901089570e0c1be8b74834f054c0d34461a016120480b42e38d060b8a054c657015212ac2308dec9b6f2efc5e98bcd1b6e2e726ead6b11625374e2c7919e9ba32b845e98bd519a22efa6e7cb3125113736414833a9b8f1b64a714dbf8d5e41e26dcd49519b2383c5844cd999b24ff26c7c1111b1d36be6ac93329b5b05a4a3a8f1496c7081c5b14da9840e464c17a4d899b120a926d2d4af02fa3ffa6cec75f0eb628226cbc8e923fd3656041932c9b27000c2af4d918f5e1caa6c7c10f025602022fec5fd0c023ef47f64d898c3e2a9a6c2c47f22711cfe3d187950e7d360e3ad875f120535fe30e96d69af7055c015466b8f3619aa6bcc9b50e7519ae3358d588a7b51a429e4d778006348a6b9c0191a9534ce15482af070e34ca691cd590abd1cf61c586d90e79055600c8d2281db03b40aa81a69ae33b5422a8f069adf02f42224d6b8f5609b228ac5151961359e6588519223d196e32d875b0bd5348e0078d228b5b16b438885ea886710cc3154d45986635146444d63885a112a6afc7592bb1336666c837b185d3566389870f0bd51cc63dd82d9012e1cc40f486d89aa706145594d518cca157a6a6c20f0b5a06126a5c02103093526a34853a9a8f597ca9b4d4586f62c4a6a1c1fd0416046a079c0b301e535065fb837315f134fe4da873c9a7743c485846278c4e3c0a69cd2511a4d02e605c8d5c8c4f03fc07d8e9e86bb189c1ae4d35849a049441483630b9617aa699d48d089534ae1c0961a9a53355c2ce4d278dd234963dd87729a47006c4df4d21853e3a8a68fc6b710520cfa68ec185041d346e288846a865b0cb42f54d17936a16aa68ac7bf0da9344e3b486b69a2316bc92b4d0d853a4c42685cd050899342611681189a0b0e1ca464d03aba6264a680c7ab04dd33fe097802a8a8b230c45f88a9116215142a3878503d6159267cc05b2ab933d63dd89410ee133ce1f08323156600aa677c9b519d706642d54ce983fa082c08c4cdd8bfe53120f9c1f305413306af09090838344ec854904121d204a4895419f838206f4015419b8336067c6604cd986e60e0461c4cd7a40654cc845847720fd33560bd813c99a353ec8f4967a999b36047b24cc582a6056440842c7858e07049ae42b98c160ae2640cc8105120a2c7604cc195664cc265fc7bd2699019e0338063041d32dea14817b0a0532d62fe92b4996332c465a8f790a263d6265ac5070a123d82658cf5d1f05328e3ab8774992f1ec4a9391a10b3d32067d390a505223a424d5c387135511be238846f0cca15da632c2ed2c552ad69038e72942317ec12240a1814228424e8c0a113a1273605089cc9433028450c45cb8142172a418c0a1106122ce05088b292c302844b041e9814207a22b6c0a10ad92ace05096108d83028436046b781421ada553c0a122d129ae05095e493cf0284b6c494d814246ea474c0a1295920a60509372826b028409a47c7814249ba3d5c0a124e11e5e05091d68b5f028491945ab814225322d4c0a1234d04ae050812a8abf02843d5420f8142083a14cc36f053252cc747447582923dd2211c217079a2ad494c440586fe3892150c9b50e7d08d61c0855e814302846b8403b807648a2050c0a10f2e38ac2d485ab1a021672106c05f05424c3a050ce131bba02842218a6b1c6507fe9fd92e2818f13645eb40a1841a07fc08d8c651bba384c67a8d71006616ac2d78405046a348c07e84231c0a36242378e390142031ca338828884703f420287971c5616bc6f78aa71c7e12ac2ff87df1b0908d66328ddd1c2633d46b88033046a1e5c7158e0b1ba651b45598dcd1c0a14bc71f8e190806351c2ff86ad0246108c71c84750f8e36146f98277087a45c47198e4910391f1e6328ddd1c1638146b88cf51c2610142d784ab154e04046d444238bfe100c01982350845101601982350f2e38ac5598def1b9a38fc70c85ff080a1ab46408d231c16374c702852f08f6351c71c812308470b2c6c98657015223a440e89e7119a1f1c2118d84990316ac2d7849508fa38e46c38e0498cb384c67a8d71081e1804223841f1b0a09dc3ef831501fa348c2d585af08ee4ab262ec4470c3a19225f0c5d30c912e7e019827722e5) (ReplayFast.packedGroup 6 0x326426c8aa89e0f428c83c8513213900ee13f86e900750586482896f137d00ee01d827f02c20e7444980470886538c4df860b002a327c7a449bf9da23c1c4df89049c4f0c1c6374b2f860e2a8a0b0cf39165e020c13f82cd0cbe0054022803b017a0e2c67494bb088a26645048b311ea6389c0b0964f01ca15a4af8812a9ea70e7400a815700560af44494f4da1c239747dc4f39965e00ec05e827f19d2111432c8739002a2824708c1991a3d2cbe01d827f073a1b9201dc27f0dd200ea2e5c7bb1c2100ee597808f04fe0e2c38c8f390c06110c31d89990e661ce467494bb0b9600542f586ab166200ec28296a51c4e0cc4b2785690f3a1b1a7a4c9b526dd3b9611f813b28d20b040154b2f84fe3ce439b863b0886005438c89c70d5600ec282927b2d4900ee5978ecb1f4e00ec7cd4b2f9cba3b9459790809e73005413f86e91c2719d433b8e128f3f30b41e68b5e85f713643cf427f85f6491413f4b0d9e722c3213fc2fb04fe4e6a7a0c3f30bae249479eca611e770c0c5cb4f3985fa0c245414429a20239747ea40c7aa0a10a406347978f7e1e5c36a4f2b933e130a794c96f05e937767d08e5d20e909fe17d8385059a0bec91a8ed107be01b479487bf07f607ec3cb867704fe495cad888e905ea36de3ab842484ff37749f78f2704fe03fc5438a3f155e36dc64b4f2985f61e5c79484431d9d3ca60368ddd22ae3c9a3cbc7bf1e0e0f7c8aa944d2b361e5c9c489610ec60cfa793ca6709b22f4a6eecd611bb93c665bb84cd16fd3c4e0ad898a9e2300ac18f836c9e1f573c17e8b4e9e1318dc5c04ebd802a52ecae48b8d11e610944b7856891e70c741e4879b11e50fd678183f481533af472e907120e63fd483a80a92065105e64d8637179d0fd683e8e5d1f490bee20b8f0f08860bec4848f090c0656c492b861f0ad2224c1fa42fb9e1e495c30f861d0c36110c43486032b62105c1b58367040e572418e82f509863b441648f2508e20bea787c4171e4a3902179d44f00be513407282f29e1b09942f54f09882e3c94372905a882f105c1d6860324ae187c1f186591456187430d84432b6218b4418953f1e12020c04795c9023250a40fd83330662379c76782f50a7e21c45e74f09875a0dbc76886e51ab6109425c93f514a62dac6da8b76882f105c9cf84170dca3b3c305843f1bae32ca783c01324f136de31b8ab0882f0eb41f1836f002a105c30482cd0cbe356415886090ed21d8c370855f0332270cacd899f0dca455c6db4f05a1ea3d5428b90ee9deb00546ac959f067e0c7419084250bd61a2c3154417802a19d41d686771ab20f8c77a81991062105c023841d010652ecaa18f05112603944c582f502ae567a782d09f20d23c0e932863727c9105e6b790a3213a41e428984169deb1b946ad90692b3e54fc8ab93e49bcf14146f34d5ba2aa356a2e4cee51f3641942e490769ab73b44022809f13620cc4a7e42b9802a0ae223ac21308e906a60fd81a880eb0a2403a49318f6624c2276c59909d922de4e088b6938b511c4e249c3802a270a1e8c5d107a11ad61c086b48b4b17842d24983802a260a4afc01512bd09d613a8d5a858f03a41634ca38f7e328a512c7bd14493bce3d88afa9de30104a0b4eef89a24bb23d5c095011200540154403849a1eaa118c4030461102e10a840a8823084c2084edb842656ea15ac3dd056930f632e8c3c82df0f6c0b74075806601d2602c307180932ae3d792d694d70c2cb304a2b99564f722e4c03d0b9104762c7811c8cb319645354973ab6e25ca23ed00b201211f476d46158c2a28aa775d0bb239e43222b8cc030ae22efa773ceed212211f48434edf817a41e4776848f212138168688eff08fa43221face051f2d0bee44e82fb20a6415c82a8ff1015240ba17dc2fb07e93b661c18aa49da300449174ecf9f46397483c4c5b9d9e123462d4ecfa19a11dc86a40af815e33b4764c02b065b06f41964ec58cd2332c00b4ec1a8d20b0c9e44ebd9f3a3e7c7c38fa101523e4275dcab3019d2aee55d8c3106f231fa50cc0b31431124688b91010922444a756ccc516c53a660218e91a8fe027a747c2cf05ae010cb2e427ba3a209ea73dc2891d5d39161b495b702e937566ea8e448a2b55cc75d450b8a161454888449b89363bc49748ee8893739ec83a849b212d39ee24a848f20fd399e1438e8c9cb73a541448fac9c9b14e420e4e4b87022cea724cbdf17860e045714e4786fe0df457c4dd59baa0df41c18c889c8b2f245f5838115c9390e7d684552171390686890db1a8b1a6c82d49b1ab6e26c24e4c9c91a8938fe5ef96ab178538f668b86d928b538ee7d5904f05123a4a196c015065a0f2a71cc137041d38de230901e975f2ebc571427b96120dc457e4275824a09d413d8d549c6b0df41b88afe9c672f4ca748bbe9ab7356c0924e31810625b2717cb7506f22d72716c011084938ae82b9051091e3b82714c1bd12d9389e44d84249c47439c879848121c1373e3bc89db0b390cb6161832d079114f629e833e844f373ca424181830215520d3c21f161105f605b82c880ff089c04c95cb002a069c03f4027804e05f26b3d11f1ace44346584e1fa8d20cfa70dc2cd231e009270cc0030b5d06b603e8179088206b2384c70919491ac635890ba8b5b16b42af4d0b853e0a746854e178006384270ac9b52d7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a66b780a8937f02fc159827f067123c64789624931309fc01540a9925e4914054452d84fe0cfa1fad0a120f21234848427f826638e2054c03b125e043c0888083015224dc00a896d026a0fd4484905104fe21247cb43f5802a25b418f8338815324bc01d80cb021e04440418043075a0f8c00a817312da083c9e881bd01520b3c6a78cd707ea2622054c3ad07c600ec4978111021e020c00a896d026a46c418f8043019605cc9e882cb29020cfc0cc88a305f22b04a14843b015214b447d4989a2da419a219c433128124de1f189091b3124be74c803a8a2f1bd41a0450b9ace32c428b850a91e30c1cb4c4593a17a24bc2c9847f1df519967cc845520c9198633086650b5e21a20aac1551fa91cfe39f95b091c31efc6fe48a78cc2354244ed00d17c1120e89884831e411c1e26989368d872f342688a66832b065410f95bc8cb341d47d090992b1a3d122ecc9e71ad5172e470896f0b9516ae340933e82c300542d54155862a440208cc12f152d0386848915724c1023e25f84bd27ea07ec103954a80b728fc26c8b1e80b3428484384891dd900ee16b808f007610fc221860b1966011c02c805b0106066443b85d928361bd46eb83411b96055c4c58c9f180a565c2c7913e80bb4984848405b80b24e6c04780471da223c404f805f007610fc221860b196601649f38905188619647024059811e10fc221860b1966016402d808300ba1bbca718707002a1b0a02ec35d26dd016e047803b00b210fc221860b19661bbca71839d008e3b4404f89bf00b6227202cc05d248a023c21f805d033221dc04185d906de011c221806d075a03842b48059045e046496f4059ab2e301481491411faa406c78d91272c4a52e401c805927fe46a2070c5d900ba023c01d860b087e0eb40cc88772976020c2218cb3008e0384a0481551316565c6028c9f0b1e44fc6e587c282ab0d5c0ab8cd50a4e567a02ec5d9011e10fc221860b1966011c768809f00be01741c292350dea05543ce964d13ee28546e5852119f240a4063913b228a3f543e192eb1ed50556023809f00be110c0368155161a40a47a0405d813e017c02e8015075a2e340b045d9811e10fc478803b033221dc4538ee681c30d5c11e94bb0c1632cc02380e101ca2624686815719aa17642938ef491e3023c01d843f0886182c65980471da2027c02d889d2c9a2854773489d898635747734593a17a3bda247c7bb1a7d0ffe3dd8774811f023c1ff939a839f43ac78e81cf1ed9023e16b8593091e005405e8083011e52ec44e82cd231e21dc9fa879d002d22762c9848f017a0ffc01d8a212c86227414388f1256e498465c48f18076123c2c98ce9017a348c22248a7a31e0b32247c03b0b260ffc6df865d011e123c453863b0c82066400a8e3c914f4f9c37486a0891f164c01d83ff1b7e197427994091c56023c6ea84d31dd241d498d848f212614143b786a08b273b4400a83ff0076164c05e890527ea357444e82cd0cbe196433b87978dd21b163dd82a08cb30b3432f890507ca005448486591a0e0d0232cc0451ab61e8c4df45939da200541ff803b1b7e38ac32e8a150b2610944ff93a11212282433b85c9936a32922c9c03b1da236fc6ae93f5188629a422091550b25126e6218bae87ff0b5c32c924507fe02f432c8385073a11141668ed107be495c30195b10c361efc3cb8db70abd0ffe32c803b093636fc32e83ff09e634221ffc659007636fc24d83851da2357453482cd1876109419983312d4a30f42e483ff1945196632c82d68d8723844e346598cb20cc402288f10dd23af400a80bd088a1ccc39c863b0c820b3432f8a0912821dd4b5086c68cb300ec4788ebd017a1ba419f8015088a196439987390b4a1b14361851b0eea0e946748e1a8cb3111450486590cba229a75ec8f11d7a0cc401d838b18770b346df918f0176353c5348c3a9d9719dc2e545c99b7e123c6a78f430ab6172275ec8f11c6b1ba47054c3b98761092534ca6927e9382633a8d591c35327e78783072b9d3016acb8c0524c111f623e8edd0906405a478c8f1017a00ec7048c9e9c3706644184e09875a0f8c22282d71a47178400a92571326186c41888771c35341e30487690ec6270c6914c9f91e2241476880bd075a4f7400a83e300764fd422288690bc211c478b92571326186c30f88311b52356c1b683331bce14fc1d24ac19cea1112247c8491d96123c7d048f18076126c64f83ad1c6a0b3404188f1066e005401d8dbf088a2b0405d810d20f2341c7044e35859a00ec92b86030c3e3af405d8dbe91e300ec2c9c2cd002a36fc222918f017610bc47886e10b2504863d78120993f00ec24d8c9f075923c6acf833f27ae23c264fced1007636fc6ae8a1513fe109476f93f487870f0c40cc819065d324615f8f0c965f44547be851922c121c61848b2e8fa321c43e84be1955e1344648499993321fbc2224baf9a9e30eca4247c39ed63c6c0e790e8807700ec16b41198f2604622f0c5db17c1141e283915086ef2ebc71a8c3106ee195213fd0511e7e143c82c427b84f6526a01dc27f00763d4c05e85e10c163d222f0c27f00761f0c7a98015017a11142f086dd193e1b922f0c27f1ea602f4222863b0c0600ec3e180150e7e1b942f08c9f9412327c4494f5384fe00ec767860b087e3d2622193e7196517862f08e3c9e73) (ReplayFast.packedGroup 6 0x169427486c68b4b0cc42d24e999d52446473e900e824304845a3495d8b022572090ca6f174a04845f5492b8f2624aa748c6ff19e13a26a1483ac9a3b13ec9318d1d2a713a1620189c69cd338ac2aa4e679fbe14347f34aad889e2a5692c844684ef3f0480582771d4d109e5438a91155a109c5554a57953a295c1e68a949cc72de46348c9b18a21ebc2114e0987c619dc7044483995e120a6fec6c31bf9394e2ff94732389333619f8ccd0a3537f659e8f8f177d357647492569747009471f4b95802a19dc4a0877482eb05d41b64a2f8eaa4a948cd857302ea15bc1a68d5c88671e7421945078a0e2e8a289cd591729141e28385131bf9141e283911885731d7415c8a2e9c7b05e42aa87931c79392631b86a2972718dc8fc4585945e16142c88b929c7f38fc64c4e4597ba2f0c5e784d3126938fe6348435155138f63cd87a30b59142e1988ccd0a1538e606181069c6b3f7c7c98fcf02523ea24c7c6090cea263c0414e318dbe1d8c4e689c69c5f0e8c01d4e2b8f361e8c3d285ac9c1f4fd43f782f69c0b0e2401d4dfd8a12442a666cccd28d12b5e1bf8ad696c30c74650879b078d21ee637969b16fd1d6643d910f1eee14347af457b8eb215ea341cb610d052aee55d8e3e9be72cec0618a6496c338bc1bf837116c12d3683090511f2e2d3477046278d9e4cc2080c9410ee503fe31380ff0202394a6efcee320ce03f47424dc19ab24c525e2d339178934366ec83151aa930f66868c3c987f30fc1b98c7e9b6f0dec1c08c309b63398c28c8ebe926f0f7c49b4da3843e0b6a24dc0bb093532a66548a649b3f1bfc6f5440d881a2d74567837b16e91246248848b091a456a6ccc215148d35ee1118219146535de0158201040601aa6b7c6df0de217aa6b3c59b0bb9356e1198eba9aa32de463483cd18a1348e72490e50caa0e0c63f4d0d9a1a0df476c4d0d947a0dfc5244d0982021b4262dd0f521c2143487642938676367c1a04287850e0a4c73847cd80921f325ffcb5717fe0f3460547d398b642fc3e990b89a0f14cc4ad40678036019a58bca3f09a22c5a67cc17927ba5b5c1364ce9847e16a436c47078e0e3c9a4dfce6910923a1a4add05b12b63d1a497ce0f125e383c14989be99ab3abc7ea9143271a406a146cfa11d160a3482b4cb9a4a6551482b4281850259d2658c6071d45329e4848c9d9ab20daa17bc68d05ed317e240913485ef03c417b4c3d946a29c41c08a648393187c0e441c78abe273438b40678032071c0334c3b8ed6157a602ce7508992f863028648975f28242d4c6630cce16a25c5c0a908992d4e693879b0a852c0673a8446958301cc10d85b895670de45804a97a8d214e2511c21d26d9279e0af8d7a937f3a341468fa2850337cc140494980ce4c3a497ce671ce521f6340968485030a04739473b933e12f2376cbeb09b229c2359cb8b18fa0f3462f43b58dc20ed22b5c6e90ad518469508774876b18244b7867501050ec68b2887d1446447424a8f0a86b72a642688c6685e7440c72e8fd685730ec45c541738992329a0b6cfdf1e6614447f3412d8e761b04504412b8d0219fc5a9410d8cea3b2a070d0a7221643f4094903e814325bc418409f8642598a041c7690ec635da02ec68d2c8d00ee0018015007601744978111021e04ac718405d807601744978111021e38c404f844301061cdc4df4083807638c408781110106017430280e10886010c3248ea30c36377c92283ad137d027e01d8043014200ec0708043013e04340958e3128fe00aa086c03b013e24bc2968e3081c3032c76840a182223a4204fc203021e028202ec05d125e00ec08781110106027c05e801512da04b43a094510a5a0cdc00a945113cd027e086843f00ba24bc95b809f025a538c43b80e0821b0174561892f0076032c0878111010605b419b801512da04340958da31bb236c450b8d6c82db38d402e4135800604aa096c6ed0269027e01d804300be027c088810f289e08f44b6827f02560ce401d804300be027c088810f289e08f44b6827f0256017409692750fde173c19f81358dde32ca096c38b00b902a664e8e7480bb24bc922803b125e043c0888083015210fc021805d002a04b44b6816d02e6242409a83e50f321ea46e092df098630120b9c3e304fe4f820b6c01512da032c1d68173063e0f8c6ef8b8d27a250a43c9879b0f46104c96f85692b2e327c449858f180a44fc4a48536825b24bc041812d00760444087944f002a25b409ac27f02560ce2096c03b125e0444087944f00ba0054041896d025602a41d68a9722bd017601d892f021e02a421f8043025a04d474480cb13621e4c3d192df098608e402e4135825a24dc01d892f021e0444041823d12da04ac09a827f05722424a2682f324ea3cfc82c904714d20b2c8c786110d663e5c8309055007a05b215cc03b125e0444087823d010625b413f80cb0152010c1da8e450e264c4415c961c825b00ec497810f0222020c021812d2c3a032c1d6801502e6377c5c68713138d04b601d80a9125e010c041823d021e0eb41f1811106b6083c559802b025a587454bd3b30dea567a335c7a30cd502a6497808301522b0454b941b121235bc01d810f02223664095801512d92b06054803b125e043c0888083002a2a5c1d683df13cd2a5e0548015007624bc087811101060f8c4f3c12b12d9)) (q (ReplayFast.packedGroup 6 0x113c02784fd0f7e14945ca44fd869a013c3df83df089e1d9c474839d24ad13e6a678a6e869b0e6402740e1802a521405d8ec8809f013c00a80e1089e2a5439b89bb07fd013e02780e1069a113a276c81720d110ee2ff87d8869b06643b687671a8623a468840e1809e03841a682cb2756497a1a6c0e1089e013c08a89c10c7e2cc44e340e181c2113c31f85e7002a271c14f804f0c8e09c407a86750c06185c2238d43275600544e389410596534406680cb04e203d433a834d19fa1a3c2bc8d13057224ac6d2843b00a2006c27e850709da444a1a6d5cb2756005416594d101960d344b684f9142a0ae417c82df2139185e2828d6f0a6a13c44b6805109da44647e18b451d5113b622a86171ce503863b6876f0afa113c31f85e7002a271c323829f009e03d433a836f01c233f4a40943128ee13b4ae58d43088e0d3425a896d105204f409f86650d823d2473184d30d651b06360900f1f86446473e8ea88d831b04286963d1ccd143675f850d1d711b06816850d2045199680d8fd51d5e58f488040e1888e113c31f85e7002a271c301804f059619d46a1876d002a09c41cf81991a3e38ac41486c105f210ec66f850501c1179e08b804e8bb3340c4184249849239d403482ed0bb116963a2903c85e74f5c166842509d20bca241d4d91d861c7c6d1902a86530e1c24194d91d861c7c81582db8f5e368a027c04f05b6113c19480150cea28241e287570e6e0ffc2be83e10b5e19e431d862d059a0aec22389051cea1a3c25a8dbf0e8a3b42194caad05b70e84227804f002a18fc4e383c5089e19d400a804f0c7e271c16682bb05b609c49d08d4f20790b6e3018015053e0ca476182df05b640aa2aac6ff02e2152c91e89a685b71ebca6c839f16624e84563871f0406353c16d853da30e22721e2c2cb14590ca66ac83292a79013e027844f078a0e2c54a45258c3a111a1e2c04f002a19d422786030a4a0b2c43f947f1b8a2a5439b83a3137618ec504823307fe0f1429e87450e0d14f6ace8659199a0e92292c04f002a19d422782cd152a1c6439b83a31376282422382330a4a1aac274847d0e0e22744858a69085a10c42d784251a96552a23ec483120a4f5c23e44839b7e377223ec6e508fa28841398cfb1ca6120c884452586de47dc12482ed0b5d13a65ad9484809f0e1c02740759d623c74849901d1fae015403a42f381661312027c015089e18fc4e38603128219d41cf86e10466013c165887f28fe0bcc2928b9512561e6478784e91aa514962278675002a18fc4e3804f05960bcc1cf82330c060f161e285a52cc5142e3688fc10bce3f721e2c76d28fe21fc00a89c70dc2250419893310a4a02b40558efb10c61e946a642f390fe1b841cf829f04e219b4ace966328d21afc17991950a160bc414186650d66354452b84d510f90bce05f887f2b3a0acca3f8831199a111c1798555151a5482179c05d0506382a027c39f04660054227863f138e1b843018941053e19d4166804f078a2e548ca892b0a7a1e64274815702be0bca1e2c04f089e0e7c11980150c7e271c14f85a5059a271c37086750c06598c0ab815f0a4a3bec43187a5112a0bce4e2842502fa006405988b2809f0054227863f138e1b841e29195059a0a7c1b782f3009e598c1939469138a146ca428ba285e70054227863f138e1b841cf829f0cea180c44d8d3d084a0ae49eb889d1dee0bca1e2c44f002a18fc4e386030cea16742be82cd0dc20e7c323829f04e218b41b78d3d2cc651a428d83c5157e4f5c44e8ef50cb12afea42817d1aad0f161e28a5d153a2af45548a572bf22afa69ec39f0c7e0a7c00a833119be226c21293d7088e10ec44a8d5e94bb297452d8d9f149d0f165238a3f146628ec51e83cd078932066408feb1a7a39da7c7c69b13093e3640882ee9f0f09640154f83843216ea7c0c32508493df61848b229ef3387c29d4f77816e0b327bacb3501862e72514ca290b653dbe5868f3b07e6557c16d85d689f713ec28d477f89b2134c5548a3f15561dfc5294433886616b27b6c5b5118a239c33c838514c2387458687b11c3a0fcc9f182db172d298653887b1146a0b6c5304f6797aa10245d3412182422f4a7b2c76f250d3d865a480c314e13d7e662931680cb019417a4297852e0a2c7374f5d94860c2c32a4f59957e0c2c63f4f53861631a2089c22f02253d267dc884921c138d6980919881c338d422a80e121c138d671a8fb89e8b21fcace48b7916e4da27a0c083075932de2ed8d8b196d3c9e16f8e0a9c57386c3b68e2a9e430b2c08b4f0f8b4a279cb314ef59dea099a544cc3106162a22743cf9b20fa0a447434989849a049411f82eb04b20af44c44e6da0f211547d14d05863e271c21b896c826b04d4ace475d8ec61da43708e848c73341473a45858c7239b215cc75d0b0a0ae2786c301182d2ade57b8073174921f652b86b31da6088c43e489d913a403455b4efb938e25043634ef7a32a59b40124ef581f635c218acfa1062a41d2076c2f112be0bbc3d1879d102204bcac440e985de07ec10380e901d93ba6a698d909dcf39cc6988fca9dc7107ca2e4edf9f7621248714ea7899a136454d42679ce2212475340639cea099cb49806309893b762688c76956f135c2648ab693e303ac4f84ed980c6130a768cbd31b66299a765c4b51b0d3af622a910089d3) (q (ReplayFast.packedGroup 6 0x12e47a38fa321464bac84d40fb958e0cfc187810d1c7e3d745448169069e211c401888901f6064c24f81d109450436563833f061e3c1445082431046214c094928f021a21ec2dd858d11862d7c3938ad0821b164408641299ef64574288914c821b0f4c07d884710be2e449918acd1246293a07dc8c7100622242dd84a315aa296c07d8c41032d03ce12681251a02100c29b82ed1a3d013e459815d066200946e5804f116603cc29480150c1618ec31540f39166013c00a94e305e2343c086404f85e200944598529066203cc165883928fe013c482812881e7009445982f102ae0cc401d804d0c160b3407992232b6222544e2849b040e375c46f40f38a52055c0268dcb002a182c8ca862b089a375c3148437085e271424d80f311bf241443148b39c42009244ad25724463a2243ec2591315218e8c387d9913a424239dc98b04dd0bc61788025066218fc6e580150c16283c315c92b1df50bc6198802505e210fc14e8dcb002a182c50791950c551a767458fa12106497484a42f185521a741988025141e0bc439d82cb107204a681b9069210e4134094909a8e7701343058a0f0552372c00a82cd12563bec13088df092615d483490871dda427484d81d583aa4ac2284d13f228a142489d469d8d3a022414e8025087e0cc41d08dcb002a182c507804f05be18ae495862b1df51a761cf8387074204fc1b782a9049a03ac178c259009d03ae38f902b1d8654c46d6404f804a01346e580150c16107434e91950f990096027802505461ea492b80eb0ec61da40d0c00311d103ae0278025054600ec0ce87a924ae35fc30195b12446024c013839b03420cfc6f38863018a009402782a30f52495c30d85e10c0656c43c188690076024c0438027088203ac44e820b8f7a53d2075d3f51e561cec101820b01d627c441882f102761f62431c905074a04644e24817802a00ac50c8f8c832b1c7c0ca94d88f530e8471747a793e2130a361c65f0a9e33dc19746c189360b32357c0950f560af47c6469d933a279a2b6cebd1fa9153e16083230f550386346801501c1124e7628757290911de3dd8e16869b51cc12240e18f3a1a24070431593e2153c25f40e1859a038425f808f065a27c2124c095004e0054261824910fe27c2012c02508890bc621287572819092614e82cd05e61d5c160940f0f5507f600a887f0a9d0556a6c8ec30e3e1e943d891cd145640aa04cd62f05f22894a404025809e009471783a1004901866a782cc804b05540278027002a00943de8dd7016a16f48cc94f50ede07e40fd81fd007609c414e80950ada3b2c81e80cf1136382a013c09b013200ea012c025009e0554124803b033a068c0499673009e19dc33a802502aa092401d8093059a005434e86210f521e740308a19004e3b24b1542498cee19d400a869d0c42013c0308271053a025417882cb04920d342ea909120f211dc84342f18c420b34013834d2079009e3d1805d057a009ca5740258006013c012803b033a068c0498ebb009e009401d809302aa0bc403080150cea19dc357889d0d8235842498314804b013c33b867502aa0bc400a806104e2025401286c3113a1b0467e88fb06290bc614e8e051331055602780bd053a0bc43de80bd00c219d433b8095233216f400a81f903f607f42b681550f4d15b603086750cee1b04357856d230d1f66a408ccb23350ca63b48e3085e3013c05e8095053a19d433b832905961e9c00182f08f4f188412482de85e30b2c02780bd0136005404e829d0cea19dc036836f05e21b0c44e87a7145610cc3d687bf09051e9e44e95130f4b3b0c38f94d92806477a361c04f01360254b7480ce8653013c05e809b002a027404a829d04e2018433a8677059a05543578025113a463c1ef83e5065105563d182df0d3a0af46d2805c804b0b3400a86750cee1abc44e918f0d8200940aa46c18ece1db42d689cd2bc51abe166842f27ae2504070918701d627c419684248cb30f341808bfa8c733c3463745a5a6520aec9ad447d8c720aa21e2c6390552241458685d7255e0e143d883f31ede557c53040ed9f1a03b4b384349966249dc1968d7684930bc47c683490f46009a027c04f0f7a4b7c227804f0cea48d43578249002a180c39b87a71eca3d02124c24928fe21fc165844f009e1abc00a92350f7a19d43608a0913760f14547847d120a41a42d296a514ae354426b86588b4b0e8cace447d88fa4e2c177447d87164782124c44f009e1abc00a86c113761cdc91a87bd06de0b341ff85971a9e11f448284470492169223ec44f0d821ccc02787bd0d5e00544dd92350e6e0b34001855f07fe165c6a7867514121aac38c868d05da11f43a28caf0d851b0622786af15291ace3de83e51e5220c40fd85c28d5f013c3de92df089e18fc3578015138e0b2c027887f0c0618fc00a8941053e09c43de839f0dc20acc547959d1a3e191c8cc81fb05de3c9a357c04f246a045c22782cd009e18fc00a89c70dc2180c4a087bd0eea165c6a7829f233207dc598949f0d5e1acc7a646af94421abc74c46b39532294c1e68a90856702fc6ec82b31ada2794ace466594ba28ca07fc0ff1bbd185e75b827d2041179e13e82731ce11496a42808e89fb3a9c55144b59ebe0bd21a6c4b50d1d013e02787bf07be113c1a6852509f915e60e981d51d8d14963b18d9689fb) (ReplayFast.packedGroup 6 0x24ac8ca8efb015622740e0405d804a182c6fb8505006e372c9e78a0f009a0f7c00a83990736055c166803b125646543df88e113ee0fec6a7875103f602cc431889d01da488c660805c81db11345c58eb305ea0f12074c951162d03867aa90ed21ea346c7dc40bb885e1a2425e40ab885e12f2047c32f28d2004c726405d9faa45147578b272275013e18595d0806f00dc074873901c200dc074873300ba0e2c1d18025009e4ecc0258dd70a4210f41198551107251fc43f80cf030a02ac84896130a79013e027833f0ece00dc07487330e7201743d4838b07420054012836f059a03b470c89931a063e04192843d0176023a076c7670cda0f94534855f0cf20bb48488745195e37f2074c0151c2600da02ec0250c1600dc00a83a1120a19d44da83e5009e172c074883100ba18644c982cb00960cfc076947f1a5d03a63dd80e18c762e5202ec0250c16005401b83a1071624141f286750b9618b44da804f0f520e8c2be8831132610f435582cd0cf2241445b8a6905b21c64336805d05da15440708dd7016a1d1409440e19c9e0e5c44e80e12abe395c27c40e18bce185c7298f8a8143527c3a287c31495017615d8e1e806f0094305805d008e107405085c1009e0cfc0508389004a182c02e8047083a021c0d1819d01e610fc0c38015006e03841668cf328d225f444e887f0629038619f801505963b944be8539113a1d9c53480e11d8a12f201bc04f067e0094305805d008e107428280a1010e03cc221816d120a0f949eb8817113a047c193813b1ac200da02ec16d01e6028402780250c160174ad8843d04164c5c25a84c3120a1f6202ec05d01420e240b680f3009e0054012860b081e0dbc07f82cb01d224142e0815481ff113441a833f061e005433682cd0cbe1cb42e081550b821c1c4828b670dca12d445b87af2c9a257407f416d81420e2401280f3196201741268125009e0cfc0b6805f235651341ae862326d220c454b416d87124e92031c7ef0ef6018a079c39f014102ce4f8899f230d02860278015004a182c05080f3075a21a492b92232b62178421e83e31ab254fc4188a2b016605b420c8dd70a7232dc27787a70fb105b600a860b2766107417982cd00221f6435982c8816702840798869075a00943059223145656c400a8d5907c620c421e85e1009e2414794895f27ea0af46218da90d66080c44a889d25ca02cc18f8503083214241d2415189ae132455c40f3814218fc012843d053e09c42218015138e03cc0e884191bae51141c3816d0466033c41c80ad015635cc25f8151041d07460798025014210f422193b3053e09c40b6ce8d293e3e8c7fb87d481e70e1c0508025087a18fc00a89c701e651146eb84190c16250433a829f088618b4027836f06920cfc9e485390afa05b40678d730006356a0b6c2cd09d2023c44e8e570f861992079c0a10c7e00544e38675004a10f4221804f0c164ecc20e8011070e18fc14f8271067e4f247c086bf064a154416c93f501e61ef405a85bd0afa04a67278e5702523ee487a90071cfa3a82094ca5702da109c121881d104245ec41d830d0252132452a83cd152504a60e891450a2244ea079c89d1cae3abc7ea90150fa9028609480a1007601746eb815500ba013c050803b075a03cc6024155906a1c1c84840f3802a03cc0124129804a02841d6801500ba013c48280f38c161064059d59f013e0cfc4b7831f138902861c3802501e60aa4044843f008e028402e804f06de375c19f80b3059604a40aa85db02fb033c43f80ad02f70cbc95083ca82ab375c00a89c7064e5114af983151ab6054644e8da0825319d4012843f00da182c1b782df02aa092444e40b39bae19d4044806d002a0b34119854f09261b0c164817d011e0c9ca2280b3113a1e946d087c681e70e1c14e80a1291a1132050c05d009e0054012860b07ca03cc12b82a907a21abc6ac817b06da04ec19580a10a7103ce012860b04e20174282804f01e60aa49eb86af023e22dc6eb833f28d22274193803792be0b2c01b87c3025100de0a88037007a3b520a8cf3100723b1a094c24502a21fdc411824302523f742f88fd8848b3dc4798846b1ed1074679b82531ec504a609482451daa00dc798412984863edc76a8f311fa6330c7ee40f384b60094305805d002a03cc3de8941151d04362bc897481e7009416c805d009e106407982cb25a2227467e88ee81e7013c119833f13120b3202ec129071203cc0948187004a182c20e801300224ecc0278015067e01744828f81138e4a6c931810d1f450176305841d00224ecc1a38675116e10740078013067e0cbc2ed826d008e51a402e40ff83a203fc65441d1acae16cc46188c1108a221c2538df317520c2c9ea8a6c80bb005425a8e3d00ba32ca094c0f3004a013c1d6955907c6182c20e804700224ecc00a8675013e3564166959f084a25bc7948831106a13a49eb820325ca1acc0638de3227d03ce1cf80f2821b3d1c8518833213503ee1858b6a81e70094305841d008e0aa40278675067e03cc9e48629089903ce3368025009e4ecc305841d005a011c1c38015001e0aa41668013067e4a8407987ad0eda1ef43ca8675081e2b1c1c382a9049a09c41b78cb3083e11f445b812908a25b54216949f021a03ec9f7877f148e2af45458a5b029236b2094c57309820ae444e913e821b)))) (q (q (ReplayFast.packedGroup 6 0x4f22186c1b5078100a6014830d165200da186c0150cea19dc36242f39672111a178c905212104ee1da83ac821b04ec08686828583182c710841d012606aa159c6751a2d0aae4da87430c7607ca14ec42f1e5500263f1800900f109e6323874084db1b7c3b187691d09083e18d820e83fb51fc0fe4269847a1d7205bc0b70785094e00a8f2881df03bc9d34249802a0f42122c3871c09090e1208cfe803f1ed400f40af847e02ba11dc37b0e4d08ce200823a802f08fc00b420f8e161cf20eac2411a6907464e089ee839f005429b41c18f762cda0d1cc451d01067633d867d1199066e5f4858317d5065630181858c7e17aa0becd41181905b621887a682bf02cc2dd415da7122c320aac38312d5043608681ce827742b477e90c721a6075486740ff97d62ec41bd8ae481e74f945df8bcd0932299a075c29f053a113a070c83d05ed031626c96648167087c6bd40ad8f7a165c4a340a184ae47ea047c15b04c61e8c4d8402d8076113a014c029005a4e6a014c03700520d02035c58f18c1013614c8ea3050100e662e844e805300e401b8015067604bc047832100d600a4305804d01c202ca014c06b007200dc0598039011e01ac01b833b064204bc00a89c701d609940088049005101ae03580370676023c18e8039002a02b46ea8f25187a136407989050076028430592c51c42013429480c500761c8414c8bcb16922ef41e69488818b19b43168ea316460a045178580814300e40798905015a30f40358dd509b2023c0508505018903ce05680370676023c190812f002a02840af80eb8cee03864b78f12814300dc00a80a0815b00dc19d808f064200e400a815d1c4219d433b89c71b8218a47518444811f00e401b80ad0166023c05680370072038430592c5009a0cec0979195102200ec8c5898b059601447d78cb92ad2416a070c0ad006e0cec45b946901e500a682d8c4300521b92047c0ad007200dc04780b3920a416a047c0370072023a056c037067604bc01c8015121205640ae8e21157602b44828f070eda1d9c6f780b307c249dc6ae802b010e113a059d1f105261aac2f08fa30e4209e41a690a2815b00e44848037011f33141f2815d1c42056419d812f116e02cc14985e1089d0226111957a808b196c1e54039808a19dc01b8341258a24ac33a833b002a00e4b1b808e807301ac01b83411c42057411985050cee4b148ca8529009a0cec097813f04e24a843ba87ad0f3202b416680e101fe02247cb90631dc2416401c846a811300540758483011210fc44e8493097903fe4c489c481c327246dc8d19081a1354070858f1e3902b6710815d0466013499882cb1ab61f340be80ad1ae6176ca228aa727e503ce7d790df2176285c86b40458cee19d401b833b002a0114b1b8d59011f04ec4d64045811e0b340358037068201140af850501e60cec097813f02aa416c075806d01121eac77282bd0a6a3b0c2be87af032903ae00a82a5049a03fc075415584e227246dc8d1901c213546b8408f80d600dc1a0804502be03cc19d812f04e2005499882b31ab6023cb1b813b86c2271c31f82a6811f02b4165925f056601ac6ad8505006e0cec6b9817d28d21c342a8842d113a15b2022c06b01e62b1c33b8675006e0d0419d812f027e0054350959d011e0284022876d055e0a9431f824d2792141c09d905b1eba3d646d68a88827727246dc840d01c2163c76b8f0b1e5a285c79140f380d600dc04e88d101e504a60bb81219ab226b2079c34102b2566404e86770cea0cec09780152afa0a9431f89c727920c8419280f3059a03fca4382c881ff0af47c340f3a8fe25fc39d8d570b3a4652076c32f058e09ba070cd1901861032035c7bd0b8a1ef4a7a806a81670054043819b129a3ddc01540aba16a42ac7d58a17215d01ae6eb80ab002a19d433b803700d600dc3de801506820cec050812f1c424a8482d8775074a165c43596cc8157005433a8677006e01ac6eb80151212028633b86751ab258141a096370d42226c4e38049084a1a2c13293be80d71ef41a0833b025e01ac047c33b068204bc350889b2b3a01141a382cd054a0abc31f85eb064a3194414406ba97e2a3c0fc879b135a4a8202ec63f04be0aaa016c037246a01740168037070a00943df8b950bb6328c305808f067d00b601b838507360e643df867500ba0f7c00a80250c1619b43b38d5d005a148419f946509fe4f242a085ad139a1a2c34480ab113a0fec090869d0422298458687b11edd00b6016805d067e1d9c01b838507360e643df867507be0054012860b07f600ec0fc81fb1cd20284035889d0e0e29a40558d1f038e1e9a055d5b12d2620d2050c0150042006c193887f064635ac794842480d7009430580370f7e00541fd81f903f607dc1cd8399007600b420e859900ba0cfc3b3857d0142497c16083250056271c21b840300d5028601b83fb04220e6c1cc803b00ba0cfc1c283df004a182c3368961065e56c4055868d0142361c5c58f8c8157176c1cd839900760e1413488351eda0482050c2cb00760bb4050402d80ba1d9c01b838507321efc1ef80250c16003c008802d008e012c20c8d6b0b3a0f9c1ef83fb059a07dc6ab918f09d2310c11384a9085e0ebc474874501c20f3c428885322fe208c1218ee71fc50176012803700ba0b2c41c83311b964f3c50780150c16) (ReplayFast.packedGroup 6 0x5354af38939096624622bdc30706fa0fc22bcc21d0dfa0e04678457380763a32123c42d048e4e2c261456d9cfe217c3f8888f29ee04222a8c7b5099a4b74655454f885a1e5471a454d80fe4d0c01d8116823701fc01d811a8a7b087c4898192852b0a542db44278f5e109a179c2f3089d14de9f8827a8a5326ec69241a7834e31bc10e8b1e834f08940d34521800616a2242d10721f612148814515892e3322285d225228514262cc85dc89fb165427388790b861e6caab44f9a91a3b6413744f18c220cfa241ca87147e1a7c55842ff96a2294c17f8b6a844f085406181d880d32f145d540458742000608b800109f20a7c02282cb2b9600540658025059a10f4b1a89e6808b13e49d5829f073200041988387009209c41b7807f01960b3c24d8227008a593c6ab859d0ef1011624d95cb275618b400a807f01ea14144f380512c6a03bc21e8045079e01a406e961b0ef256cc933857d0ad214542418cd6844f0cc416784f1246e4eac11344f980020ebc02480cb004a0aa41338e20875f457cb0e426782ae0f142264227a4ce33b2034c3af08aa161202ad64518e1011684882670a1601547c58455201500061d0811700020a7c322863f044e00540668025059610f49d994d12756572c022963512da271c03495cd027a393420986bf0bb1089e1138001053e03d427c422780020b3c27e863f0c8a005414f836f070e0e6419f8ec10ef256cc2be85690a124eac113857b2c4d14262b4833f002a18b403f80f5087a572cb1a887712da142466a83232c3603742418515ac3621ec4cd8d9f0f3d13f627e80008a1f00543de81008a131f7466a44fd802a08bc6ca896d0c7e191419f83270bd619d427844f9a1463e8c7468e7d1ff913c6167866708890dee327837a89df1f7c79a44eb845e4c82274d13d090244a225ec48521f9129e6348301182101a6034877905960b3427889c680d3148425393b30ba2587a000c117033201a40004349a0363f543ef8eae80d30aa416592f71a15000619f838704e203d49a482a9059e11340348ee522be0d247d190a31e8e426c0008d1a89730c045f844b58c4243da253c5210839128e37f8ee8893f2cbc50f8697160d127684e8eed093a428224cc54d0c4a1af438b44939cce3f0a241c4d30992594223ecfe30d2a3f92235c757088b1ef43b94437860e2daa219c02505ad10beb568fc0884f1ed45f5419b83362d22212d3e524c238ca0f4c1e91d0d106672c8d908803592463e43fb86022d421efcd89055d0f0e1e18c7c87a730dc64d837518d10f463b2855e879f17f47e443c5847a01a40154045802a01120b0c68f02c10f0e2668c72876b00544a083fe875f3a7483286d11f690dee2fb867323aa46e21b0c4971b090d764c68d24869b1dec6a782f68693427c7d196911d190c86b438e0d0a290b0664f88930b1e565a14bc96d29d50a36b208b74850f084c6cc427785860b3a13ac20d160109ce75a849704ed094e0598de88473376c7c48e6f04e639e20f4c2971d55077601084eb0301071e84084551f4d068e12b93d683175a94736413b89fa136476e410d8006071a079c0031a3d0256007801b02d9020ea458ace80eb015c3ea402d80061ada014c28d050e396a008c015005200b40c580150052182433a87630ed20044041802d00ea02541a682c0812b025400a8029005a182433a87630ed20044041807504723d941f28d5d27361dbc13486e113864f5c129895f08665b5468e889d198a0b2ca9c810c812b00a400a86090cea1d8c3b4801101060f946ae83290889020e36c89b503d101d60088029002a0ed401d80290ec61da400883e51aba01d4016939b12124e6c1f287690cea1dbc304866d04d21b844e188b727ae54744af96d5059603cc2c9841d1be20c8203ac01107ca00a400a8329089900b6016839f00521d8c3b480110cea1cc41f28d5d005a3d940c380250ede182400a83330dea09a437089c3276610749eb86c10866011c44e9539106a378c03a402d805200940088015012a1d8c33a8731004a1da4304802d010635644c78333059a04ec17681dd07f500b63b186750e621da41d6826913861b52008c6750052182400a801106920054014802d002208e40c581a284731da43b186750c1236bc6e086bb1d09068e0168011069a0b0401692af120a00440148f650ed21d8c3b780150dc2271c0d188e907c2376413a8d551b3634346d596570b1611520d1c02d00521da43b18def255e24140088f650ede08e482d8e6d0baa42742c581a2869b1bd40144011805a00a401285330c120ccc37a93b3083a0044023908d084900b601486750c1200541a6802d06931b644da863b194900b61a68029002a00b40c5c67504d21b840ca82a6805b0d349cd80290ed21d8c33a876f0c121b2400a8905126e35740168533069200ec4848def1f2e413c82e905f1d063cfc7f885f51a6e074c30a881d10462e7c8bd885303161fec74883d2805b1d8c3b489371aba00b21a6c0290dd200a40128015069a025633a86090dea09a4370841d032a0254154434d804a00a433a8609002a0d341a4cd590c121bd4134953f06910d360128609075a0ccc37a8cbb06934ecc716841c865b008419682c8868f1b7450442cda7660b32195cb09061628fa082c21b02090c867108338863f3dac2b691010a1e44ea18dd46904be)) (q (ReplayFast.packedGroup 6 0x4bc4b640ad837649940c38015188e0a543bc84ad015a18b417f8a9106820b5c367813f019a5a8c35a818118a50bfe3bc857d188e0e0417f88e327ca217c46383e285ff1de42be83810c7e1914287830b1c4a21ea056c7790afa06ec9328c4707020bfc5488341067604bc18788e310b6217c42288c72956490c6638c572c6e02b46b3850108ba35421f1c9811582490c6298c4f048e315a17fc1bb24ca311c1c0893f27ca3c0c183905e852b0a540088027055e0a649f24295802219b40dd9265188e0e0404682130c5a07cc32c85ab17f507ce01388a3059647b20ddc01516a6069e33b86750f2d023614a8a53011a2e040d392b716fd069e0d3808d17021eec3748b6b0b6205bc33b81bb06de0e2c1d0802527ca37dc20e9371002615f427841bb802a19d40468b810cee26d43dd86e9052a294c03f8ad103322dac17f8b5107ca15a49558cea834f0a54529808d17021ba40cc80030f7600541ae898d117a19dc33a84770b5e07ca046cb6b052a294c03f8ad1034e2dfc117808d297e3542046c29514a601fc5688b6b0376069c5bf871116f6023433f83d1848e2dda0ddcb6b052a294c03f8ad1034e2dfc180830716a256949f2408d96d60a54529807f15a2069c5bf8b650376165c5be874f011a166c6a841bb852a294c5b5807f15a2069c1898b7e811b168c14a8a5300fe2b442828b6b034e2dfc3de821d0f6e0f5c2be81bb011a2d7c37f823b11a902360cc83e30e2a0f4404641bb96ca06ec2d1829514a601fc5688b6b07021c6410e87b707ae25dc4bd93e51e060c1c2bd85bf267e217c42b85f70d96215446985670df659ba1f4c74f0b46241a15ac7b707ae0dd437f944911c50a565b5822106160fa49f283ff24ca0a545bf848f056a1b243de8b6b29ea2b441c08cf10dfe596466342b5891e2dac1f493e507fe499414a8b7f056a1ef418587b704420f5c5b2897712f602b45be85a30e9e1084317863329ea2b441c089231cfe215c12f871b2289123e5b583e927ca0ffc14a8b7f0f7a499418584d116ee375ca7a82471aa22b443888b7a88431edc1eb918512b21c748a243ff81ea1ba41d080110203040469c43e996d60fa41b7837f06e218421f4c27116d61edc471885b11f20fa493282951e062dfc6da8b77048e56045bd43e981ea00441d9c4fb0ad50bfe10e86e9002a19b433b8675091e1a04180862d267e0df41b993e5198e58dc48142b58e321e2c3de87b7056a4f94781837f0e56339c47142b58d022d4433f8b7704421edc9eb825716be0dd4471885b047653d45684295a4ca0a5415a8375198e069c568807f14a60fa41cf82250f662d944bb897b07ae5a5445f88c52432239c17f8b7b0dfa0ecc5bb83ff0d02068c5a843ff89b216843d983d71666282c2f7862f04bd0eceb4a88c511ce22fc44584d90b4219fc65e945d141617bc210825e85ff01fc52980a1025747ecb018b51049a04ac48742b5834e2b4403f843514a50a5693281a715a201fc529830b09b24f941bf95fa834f0e0421a8a5303320a5466881a7060e4f9214ac381086a294c3dc84cd16ee21dc1ea841f0b0a2dea0d3c3810f72368c66884b3198e0c045bd838701422d420b7c6e90f76373a06fc1a710f6373c3dd87790afa49942db88c11012230c47c87ad1aa2037c1b78387048a4f9478193711b22311c5b58b090f1606d4291967923d62a6206fc7790afa49942db88cb10c2230440495b3095a037c0b78ad1079a2c120b7d67b0af64f949e0808d0cb20bfa06fc7790afa35446238b6b161206d463a96788147331c0b4803724ca1bfc0c38db916d6311c1ec89df13c61ebc04c80df04aa31b46b38d5108ea1b343658dfb08221ffc2c3874f0b4606d41ec880b116a2354b3c931d0cfe19ec33e80a31105037e6638099006e49943d78169030e36e45b5821310f64af46a885dd0afa0a5204cc011006e49943d78b6b188e06d403f81991612084c2b8802507fe0e1c663809910f6368cb0c809b10ee18849f9409980fe2c2404c8c6701be569460140df8b4e05a437f82b501be0ecc0b74621849a09a4092800087ff0ffc2b8c07f0ae200ec01b857127ca19dc0264571813601fc01b926516121ebc33a8677002a0abc15295cb0c5a0934090919d198d0ffe1b7807f006e00541d68e09062600dc781807f1612066493287af0cda21ec1dc8c6710ee107c4c283d518d500de00a86e90c42349c1ff86770cea26d42a1838b074200dc70d83e50ae20492294c6e9256e14a4008856a8a534adc00885288c431e6c00a8a1a800b4fb400292468c33004416b86cf266206aa046d551070e0cec097807f002a1a84ace808d05ae53ac33b86750241185e38c8b091e4a171230ad6b710f518465c089f3198d17fe2ff91448c17224c6e846098a3232d22fec2892c7517d607a896d00a258ea2ecc7e9237912ee8e984ba8b97317c8ad4101802a1eec31e864302011716ada94fa8a9f00ac12e832e895b1e4c2564529802a14a227dc0151376349a272c0110bb912c6aa484fa88b747d416942a7854e00ea0cec27100760a6206dc1230062184c8bf8899033a233469884e508b6036c25842478a9e091a2e1c1b725b116ee1aa85b3849a4f5a2d6c4531ddd16a6048881084bf1a443a5420fa7e2537c3af825f0f22360c107459383e24d3a2c2cf8f046912ce3dc821f25a6) (q (ReplayFast.packedGroup 6 0x1460b0860300a21eec45e83b480a305842a680cb019a0d24165919525ee005403f8675248a009c6eb93ab24be097c138863f032a0a94ae683fd04de13e402881dd1b72272420684d30b1e4524758843b1fad07766c390d103ba432423c90d884bf009cae5860304be0bfc026887724c2415c16090d2869324ac00a8675248a180c013807f004a10f46a195cb008a0d244e38a090c3e0eb4b1a8f108693176c1da85e085ff180c03f9223194d0aae7ea85ff0691092e356823282c3092c0b082ff0eda0aaa17fc24d024a1d9c3b6829f1aba1ccc70d42ab849a04943b38403002a0aac4e3424b802a1d9c3b681610806271c125824d024a0aae0cc8dcc849705841268125004e01141f241618ece1db41f181610cee005433a82ab0496009c17f424b804e350c6ae416187c6092c3b685990ece009c1f286770cea045c6a184130596357447494d10e6605821f2c6770cea491400a876d00fe35e470483ac87c7009c182c2071275092e013824b054a092c00a802704be4f9c17fc3410eda539400a850500fe03d46e58e091212547474b90db200617cc85d425f8c06187439f925728b60aca125c7670eda092c4e68015004a14bc70889c68497009c6a14207800601120eec0052161074e6968d588147483c6554037a70e2432002c08d0136028c1e680371612499403f800506de0e7c1c493e5198e1bfc0e98c670dca3c0c1ad8ee91955074e04680a3079a026c584803724ca00141cf93e50712331c78181d318060dbc04c93f50982383cb5c841f1a9e31ac2aa825518dd074e03f8a992296082c63740dfa8fe0b5a002c0050132026c04680a3079a2c2403f82fe800b037c04680a3079a026c584820b011a028c1e6803724ca1ebc37a8d510de6026404d8b0900fe2a6400a887b09b23e0c2c688bf2432074c09480051806095c12441d38d92023405183cd01362c2403f8a99006e49943728f030c29037e37a8d510d92026404680a3079a026c584807f153200dc93289df13c60f6466386ff0f5e037c3de876b10f6168426c8f831cca163445f862f0c66097c8a340df811a028c1e6803724ca331c37f86f51aa21b2404d8b0901be3994a7a8c6e8133023405183cd0131060603f80108147026c58280a324ca06041d18b528303026c58280a324ca0e8c00a81a6815b00445a940a3988e026c582807f15220c2c05680a3198e0dd44718c2901362c1438c80de814702b404d8b050e32028c06fc62d2cee3c0a056c09b160a01fc54884d9041621ea051cc4701362c1403f8a910616023410b89d3139e028c1bf93e5040a566443d8d510b1a178cb5b928b0cf619f436586cd11b9028e623809b160a01fc548830b1852238a04dc08d01460f3404d40a3815a037c1c380a28137026c00880ad06de311c5488181086a21ea0c0c0ad01be0e1c663816907b60e84932836f011a084c12a8d6718aa35440a484111b5a035c06c824d2d79026e05680df070e331c1d092650f5e023404d80a3079a074c0b4836f257a3144090cd430dea011206fc0ad06de061c046801527ca037c66383ad02d21ba43dd8037079a048443d87b9257a31441ae88bd0cee19d400889b519d60f94092824f17f50486056818701be14a41d640dfa7ca02b41c592650f5e037c0c0812110b5060604682130af504869f280ad0716499406f818110f602341e687ff03ba00445488d67024205520eed3e5015a0e2c93280df0302074e9cf887a830302341e687af015a0dbc0c08a9103320c1c48d8235189e0f546294181860a01cc52c81d31c4904860a48d5081bf04840cc80ad01320e2c78192650f5e061c01d93e506de02341098015273e21ec0c08c6b07aa319cb0d85510c2e224c364815b022e037c066896d0e2a07720c0c9852bce107c43b961a824302b41c5926527ca2a644c08ac118d6580c63340ad8302026404683cd0242314437a80ac824306ec932808d042604849f285bf0d920ffa090c08d029206ec9328381079a06041098121127a0c2c32c8a911242093412b8dad198d048633a8677002a058c0b48121198d06060dd92650f5e023410981810d921bd46a8814908ea331c1258207079a0e046b48c530142471c19a84210cb23d4443d95170d2a3342103c181011a06ec93286c90dea35443d78475198e092c0a48213188e06d4103825718061a041f1842110f616341f44421a38e095425b43e995f623044048c7503b10f8e623808d1aa2052493287af042631ac37e83e318da095443d858d1cbe147c316840f1cba11f42144207988e060404681bb24ca1b2437a8d510f5e11d4663824b199e1b84379818723f61b6c22b82070afa0fa4ace82d6840f58249bd820687d3499463586fd011a35440a482130a3a137c636825510f6397c7bf86951ed5081e8fd8c6b06d60804103898318061a041f18c6d0eaa30ec8cd43e387b2161c1f4424b83764f9404692650d92084c2df81bb030e3c9404686f51aa2052437986c924ca084c78187af1ad231ac8e391fb066a3a8c7a7418183760bfc25695b303023c0c0c393e507c6092c0ce43ff811a0f3405643e3837649943d7808d0426331c051857b10b623e4a934181802a0d040c0833b05ae04bc16786cf103225b412c856885ff0d0414ac62705ad092e256818105ae3c9406680cb1362092c7514181802a0d04a0c833b05ae) (ReplayFast.packedGroup 6 0x1e342dd8c66820b06d410d801725a20d6c63385a701b21f6c3f58a130209011604c832b02d20f6c07d821b002e1ff43ff884310960bfc02282c785760b1c168404582d20f6c00b809b188e06d4022881301a21aa417a87852681011600b85a70f12011463342ff8f3a1a3463385a701b2204c0d881b527d6311a168d4f300220b4216fc037002e05a40b58a8701422aaa07dc0fb14a5056600a8df882af3d4c55441538022261a04cc017006e01fc0ab834102a6056404c887d1389055e00b80370dc21bcc7568982821f35d412b87a3054a0bd436d85a8808b47bc9684037806e01fc95786e4806f0b7c0ab8037008a1c643728f2505fe42b408781950d3242ca087c0450e323c940ab803b021e00dc00b92d11c763c9421242ff80761b949d59383002d055e01d8037002e0b7c37281572756169216fc0372735055ea0d8004821f00dc1fc86e5002e02561178266806f005c0228719021e1b9403f83ad02ae039401d8357006e001404a88a3032a41bc34c8e9f05123eda0abc10f0dca248400b410f812a005c92283850736043c01d923502ae09349eb889d0bcd055e02283090c6e28fca618aae821f0c245434095812a01fc0ab86e4812b0dbc00b8ae102ae1b945df810f05be025445b88a3176e00140ca8f7320d638045e742df82ae00ec00b92370dc9055e0229245246a1c1c23e8bd28223381c358410f886e2cf204ace2717a501560ca9614808b02540cc8003012a01540228017002a15a430f92f7057e190468b40958dca0154022801727361cdc04a8099802256ca04ac003123a4e6c2d78d150e02037c6e24045808a015404a8b290dc9025600b92f7032a15aa022c04500ab2f54183830918e249145584045802e1a1c34580151b8d005e022801700aa29e4184951317390156022830305fa299ca898016808b491400bc00311260cb402a82ff00fe005c3d984490702025425f86fd02d6026425383fb0a9a3b6c06680cb0d921a84040804481330bfc44986f5013200542a69551070e0334065815707fa58dc656833b0a9e0a9204ac095094e0bfc4498099002a153438a80cd019626aa04cc00305be005c224832d00aa1ecc17f88930dea1534065808100020abc152862d049a4672040c003002a0ff408781110a5a020204ac01708920cb402a83810f660bfc03f88930a0a025416f81690d3e0fec2a68005257a11d406686390d9211ac04c86a0812b005c04a83fa85bf12e400b40958006005c449832d05be1c5404a858d0b0e18e43de855f0eaa11fa04ac32d00aa005c22488930e9a55bc002401785fe4e7c17f88930a9a033431c85a100fe0cb402a87af18061a041ee8b0913c20b7c0138051059e13346dc8c2f05b61bfc34d961b1bea4eac17c80950e8e005a266c05105fe224c2a680cb019a2dac4f0832d00aa0e1c4d5893f0dee12b431686c90dea399425344bf8602304a23fc3011829112617f807f2c450cb6196889285671eec00183a102021ba40cc86750cee0acc31e8d3e865b250c17f416d82da44bc23f914685df00542f582c90eb60cb2048c2bb23160bbc12c879d0b8e38a41e54085810a02440cf417382e6112225bc4b71b6e2bfc1ba8654896f30fc59544b38fea113a247c30301ae283223ec38507362eb416d8ae083e7289ca48408383e654c4041413d8a4e04f2015c085012200aa23cc7b71c0511de4f884be829f048c0a744578f1637aa21dd46d089d04e6a7d88c311f21ec4a9b86ff15a604e2215d2191086514a174c68105d110863d789ae88073a0c828905320be52dc02b861308550ffe89b847b2281002601e8cdd28be002441243fd8006363a080c6e9020105863b7816087c308742bd4129925204a2165c5870b8505b62468514803b00740b642878f7a0b2a09bc219050d02de09b80b6811308942d88ac700fe022200fc223003d03b600c80ec864f08fc762404d84e2013218ac043062905b6007816c863708fc64842cb8eaa2292080c3a1020109b61c3883e82e7134c0b9426989a658fa0c2c645030907ce1098215042e28f20cac0271e410496193833a822f34ac4cd405180a20044055c027022e0266165802480a3004403f9245004e19dc33a80992bba04943238195054a58dc370833b04d201446dc83410636001471080aa80a300441368050824b004449f80998cee19d409280150b92004492281f3112601fc0138f2507c2413c04c8f2124bd07ce0f9801087c3004415cc0272755049600892450cee19d40cc80150572093430f9223024a0aca15cc01500fe248444982b9000a366c82783251e490ae64908893002a066403f83e10eae14dc1928d5d0f7a1db43b4905d00a20ae46c0930513f60f548c743258c7633ba134c2690c3e0cec19289c687d3005433a8011127e01fc0cc80cd032a344c0ce86a085970b2c16680110dea06721f2c10b0fe6282a1f1c39905590d960bf8364876b392c5a4436d8cd64cca1a4c04f14a10bfea4b948285830a8c01d426781ca046a12fcf2509a637520eec045055d06760ce924502c24654495801500a2009c03f8d432b96011416592f7285e11341d68e75171a34141b6419d80a201fc0ce8027055e05848ca82cb25ee033406586770cea4f9c9228dd72756572c92f81dd002a0d041338c9d052507768ca807f2b9a520417c92610c162574a7c890921a5))))) (q (q (q (ReplayFast.packedGroup 6 0x82c611411380aa29f40408c071b6a306c471885d11ce216c47c8221050630943d792871846136450595e70f16307c39293c50d924a0a079c08100aa01741418c250f5e0e7c6038b5501e6027402a80110226308c328846b11a20cd4933411380aa29f4471885f118e490c2c78c1081e7301c5aa8bfd1da603cc611891f182103ce3289287027e15f4211405d80aa02046038c2514fa0dbc1c0837f06ea2bcc5d08bf3013a081402e8c2301423b4c0c940a1a4822d840e88ca08103334c91a8c2300aa29f4b4a88c511ce230c47c84d9010230940508ba10c6e108406dc78b1b2102861cc905a8103015453e83092a262e8202ac09500aa4e7c6114055812a02841f380810fa2015403f8af3043a066406d8c250aa208d41018c1a81b7025405083e701021f4402a807f15e60df43749371126a15f426980510ef1025602a808101420f9c04b809500cf228c0ca8921033222dc072807f007608bc08987bd04aa04d4079806712da08fc19c833f0de61ba418d83ac812b228c0ca807f00760f9c0b78921116e13b4190800519620c1c1fa40558102028404b8ba100aa02545ee4055979e16c403f80db16822b8c10e87b707ce134c2c785b5119621841f68d2306ee0154704816e81b72d041e688b71771020606d80e500fe153449080cb019a0c643508081053e077218cc6f30dc2260a101c3d5183d036e06d8027055e009c0ded3490966081a06dc0270c5a02843db807f15e608741f3809701b60dbc1d08387040e30945f986c90c0a0ccca0588ff10c20fb42a68ed30196033420e80250dc2499c13b8201040606f42ef40db804e01fc13880db184613ac60d8c1109920c642a680cd0d421fd4721431980fe2bcc05080970631036e03f8af30142025c06d831987020dcc6128bf30c7a190c38581d681b718b403f8af31822153426980cd0d421b2437485c518490286050832b256e036a02ac0551145036e050832b165a301c451819502dd02869228c070e3201fc01380a118f6036c6918bc3063248dc63e431980fe19543d78637130a107c2d893f50679036e01389eb13d21c6403f865501ea09c4ad28c7d01b601dc2698c6880ef087c0b586fd0f5e54d41a29355118622fc02b88f9111601da06dc36f063212da03bc16b0dfa087c1a292d30f5e5014af3891926aa1ab4319803101b601da050c71900fe1954b5c832d01420d0cad28387078631f416d8c3086872f0c9cf833d8c6e31cc33f87af13d627a403f8655078631f410f95252a6a17142a885f7118623e439586f90df6005c33785cc814301fc38c832d2d721ebc32a80a1178618dc1a183c318fa0cf410f95351862230c45f9567238e23e44258c49061e1cac3c28b6f061a0ac44514343804e48da19ec3c3027231f2050d6b900fe1954ad280a1078631f49db8c30865b0dbc69180a1096d0cae9228c7e8113022472f43298bf64c1c8b8432594a60bfe2688b7685eb1b243bc400380060fa216fc0030649077600181dc8003000c00042d180060f7a163c003065109fe001894880cf000c033423f800609fa0efc0030cc1075e0018cea8397000c453412d800604b20dfc00312c1069e001917c83270c2c26c9488831f4fa42738f8482c7000c31d8ce882af000c17689d082a7000c11f8bae8017087400540fb8cfe132453580fb171d051e110830b0cfe03642b688e281f71224777409992de4bda048cb0900e62efa022d4ab283a24c201bc38129dd005e022807f013200dc00b80150122001407d88a3124215341588195049a096405f896d0202051c5688b6b06962e020a3c07f068636e400b81531612077c58281412c0e1bfc0da885b10be215c0a38845101e212c0b1817106a2075c98f8b1b061e04fc58e84f5037d054e03f83431b72084c0b481530696581c62c81b5028d054e01b801718e2351cad28c6e828f216c42b884510960efc1aa40fb8132005c01b80450122001403f88a3124215340ca8257017e04046dc8c2d16be30bc57e8c39036a085ca77885f101e4d9c0eb857d0292177461b40458132005c07d88b7000a00dc022839f06560e1c02882d70d9e53cc067933100963d540a481471dbe1a5c7524147813203ec01b8045073e0cac0a48157027e005c4c3829f0492005436782d7019e012c0a3833f0dc606120a3c3331a91050610a8217161201fc54c41059ade1de204dc6e10de617aa048c0e5002a0242022c0450133544c01b4045802e054c04c832b006e005c00a809b008a2a64082954704ae0284a6582a504922aac0368903076e2ac2082c0fb008a2a440da8a990f6e026419582df0136020c543837307da216c1a987ff061e04140c98099065604fc0a4833d0dde055a082ca99006e02642414045806e005c02282570db61abc152404581320cac0228cd9006e03de00a81a70201011604c832b006e0c2c617804500da0a94157824d0c5a5b44a888c70808b0264195816907b60c2c4f180fb043600dc13880451cd6338c0828847100603dc0c781cb1d25041601b82a5049a0264195830b1e2a5b4463840f78436200c0fa818f01a603540a3814113a9011604c832b02d20f6c4f180fb043600dc1388017008a063c09f814702820b1c04d8c47036a041415882bd29e603dc17a884d109e211416881f485eb06d446d83ba81ef03dc06980d513aa3b32168c0170b4e) (ReplayFast.packedGroup 6 0x5c9cf8b7f19a22dac07b879507aa2ddc6559167167903de03f8ad100fa005c47588ed118e2184a7d8b7f25be1f14aa68b6a80fb069c529807d011b01fc568407d834e294c03e836f01ee16c45c08017041e2dac511893510b609a4454802702e22cf41ca864716be113420f842d011905c60d38a5300fa009c5c081710e6e0c820b8c0f70b62005c03e836f041e2dac49a8269034e294c5c0817116f60664b63417181ee005c03e836f041e2dac511885b11521ffc712857d1702235c09f81710a72137450e838b16bd05c607b85b1002e01f41b7820f16d624d413481a714a605c45bc41a780fa0dbc07b87b51702136421a81a716d5023699c8b7a80fb083c5b5801700fa2b440468b5f06e6416a046c08d041f2ca45c041718f6a0f841be885b26e22b1420f8093833221da046cb6b170201f456880f7002e023426c8a5301262cf41be905a8127009c32382791a0e113a046cb6b17021c2c03e8ad101ee25e400b893529120df4002820f167901f65c0807d1afa2daa03ecb8101ee0f9c03e807f14a6136400b83ab013a191c13c88d124a20cd41e4809280fb03dc2d88b81002e2cf414d8b6b00fa2dec046817116be1c0c1b888c910b6215c42292192846460c1484171970203dc14d8b6b00fe294c26c801702ee1bac049408d970203dc2d8829b16d601f45bd8b3d00fe05c40468b5e82e32ddc33f80f714a61364111801702e21c0c1b888c912b2093c42d82852a5d02360bb8b8101ee2dac03f8a530dd602340c9429b9afa2e02148c5b316a103de5c08b7f2bd62b4491a8b6b0f6e087407b837d07c2216c3ff92b714a601cc1278247261a2dea127ca530f6e005c5bb8325135103de5c080f707422cf207bcb8101ee2cf20d6d2af16d506a61bf8375167a08145af40db97020e0c78480da81a31f141fc959101a22cf44c08b7a834f0dbc1d48391074e2b445af8b3d00e64732068c7c507322cf496f824714a62b045bb4093811a5222045cb6b01162dac0d48b6b00fe294c00b817905fe2dfc049836f06fe0dd459e8b5f23f61c54a6e9603194209345a88b77011a035c17140938e320e949c086f7002e01fc52982210f660fc442d88f90e321cac31683a50899021e0688b81010e027403f81790126404c67c8291071e580c22091c7064a0cd4b3e409381a22e0404e8b3d002e01b44468b5f01260de45a8842b049e20bc14d40938452024c068807f14a6005c036923505ee27745bf40d184520ea40d684e2812701fc52980870126005406880d9034e2ddc2b7842d06990bde5c08229013a2cf403f8a53010e024c03680150afa4f3c5bf82231e1216e45bb842d2c0633e45af914b16a203c43bd82f7034e15bc6a7408b813a2cf4045837f035306a45c0408b80fe294c036808b16ee091c5bf84d9076f005c49a43a5802e2e043d9807f14a608841f8885f118e0bfc5bf842d099e2dda17fc2ff29820e941bf809d16790e9617f94c100da01fc529808b07a10bfe123807f14a60dbc471885d11ce005c5bb832519560e7c59e41a9abd601f61d18b7f074a232c430807f14a601f420f82ff16ee25e492781a907ce1edc00b965b000a25e44bb897b0d0a007c9938b50874b01fc5298b7f09b2245a17fc01701b2517486588910c5a2184471836f0e11022e110801701b20bfc4d4921101161e043f58b8111164df403e42ff89520bfa1bbc19525ed0a46114817724e500262f8829100110d8e3d9809486c3005c2ea43599e6614647f34355892e12347eb4353806639821a8c3631b2505b60b68484809f013cb35434b861213643d880730706164c9ff4343930e2412134c2691e310cf61ac8363054906fe00d81be856b45dcb4a409785b2025c4b7402380460ad2196c023164907d601181f48657008c3ed428f8046205211fc02311a5082637086f3133d080e968820881f71ed4aa0920081e703ec079402d8c0a00b42f541ddad4601fc998418f89fa1e4c3c8818e82df015416c8400828f15340084135833a4eca089c28922e1044626985e281f70d8425e911681e7172c8894075997201d48308e831f2e2d342fd843d2c76015c829407581e610f400b80fb00ea3a6c74a84951ca103ee7d68ecd092a3eca03ac0fb00ea431207dc0330bf617f48b8800700ae209486085d91df103cead18110812b088489140818fa20e9416c809480bb017402a80fb050501760798af300ba02041b78113180e0dcc4f98bf28227334c040c081180e03ee594805c81030174040805514fa03cc579821b01f60fac42f8113026a15f4147413596aa015453e8a031821044e02a8a7d09ae3042040c0f315e6015453e8c23043603ec1f5885f118e020448b40fb81f6308c02a801100ba0f9c76987c1012e46640fb8b31276228242b540fb81f6217c463805514fa0174921857d0022585207dc0f314462bca079c05d0746017407989cb174103ce02e8d7d180e0154141905b00ba0dc45f9870b09b5020602a8a7d09aa304202ec081180e015453e805d01e610d461140f396aa01740798081180e015453e88e310be00441418c251822135c07d81471da6306c23582470d9215e460f40fb80aa29f426b888f01020a0c6038c2501f6280c60d8589048e308460f82870d9215e2079c05500ba00446128af301e62e8431b805514fa020460388e310be231c089857d2486)) (q (ReplayFast.packedGroup 6 0x6d42d88427079a2f54269858f0f1e4bbc09f836f0a2d028638980a080b71d542cc89f680a30d0414d86a080030144364800115c209ac59082e31612008c0a085be80a30144171800104d63c945708b090ef215f402d9371163d016e02887790afa0b8c000826b1e4a2c243db8017050e11ac0118b1d160a001423c842310ae04fc42591db067d000613582e30002008c0a08b09002e2c8402d8051045200140c9846b15fa36e43648e908453016c0288d671632008c12a8b1d0b0e06dc1718b090f6e005c63a8ce0832758dcb02950b0e26074202dc05b163e28fc1718b0912a6255c0288193000a261c00f8aee80b7255415982e312aa005c02d8db90a9a032c06689ab0f261e6c02887770ee651b4767405b81ea0004138801700a2009c8308e8300f61f2440f827114223e5a000c001273e01441d08b2100b60b8c584836f002e0004011847910be1fc451f82551ace2c7458c8587064a02fc9b28be715de22dc582405b84d60b8c584836f002e0004011847910b623e442b87b707ae2c849cf8a3f01d201441238b1b0dfa370cac086c90d2608a4222400186de0b8c5848955002e2c7c960885b10be23e446382ef00b60374135802700462c840008ef30d922c649c286df0de20a9c58d42ef963e0b8c584836f076d0b8e00b9245246a016c84842a7885a0bba135c5290dd22554028805f8f760d746e7404785ee005c84882ff008e017c44e93ef0e4214cc5b181ab0ca210fc38393f5098609ac8ab405f8416011e17f82e3087e005400b909105ee0a9c02f8325069a011c3908ab109a20c546494047808e375c3fa434d80be0054848889d062b21fc18a432580a20b5a17fc02705c70bdc00b82e30a661c84157829917a90b8e0d58017055e0a6417142f780a22d4a177c99f10ed0b8e4ad8ae083fb009c0fe42e180223a3a161cd19011636e4206840913910aae0028f4c8543298c1858bb485370124148c14705ad0a1616183c684f3124428541cf8a861eec374879b0c36073a0fac2e103e909a600b9090849f1e8c24c84c4847f0674ace41a98ec606a20b0c0150eda1dbc33a86770542009c0b0823f155a000e001854c847f065416641ad8a76362c19f401f803e5a5206dc1ad1d2e009c06d81ad1d2e08fc85d84431c8108fe11f801121b908fe20781ad1d2e19b4ad1848103fa43220d6c23f00da24bc13490d1047e42ec7d7806d125e101c412886d0c0206b4480845509163bac86c865d0ede51dc22e423fa0b6093c86d806d087a08fa134d0bb09ee1ac20d6c1470359093e6a290d0847f3a5c7d790c321a2015c684407584e2004403a42298e8e08fa107c027089d063e2ca818e83af1eec2f4403d807a14c403c41d5802e3742058c5770aea1e74058887708dd04d60b481f281df1534057c01501764e7c05d844301de081c057860703aa498409a8ea30e89075605d844301de081c07a860703aa3a8c15541d5817603bc09ac6070c761ccc0eb40ef8176181c09a8341258a1de205dc04b002249aa057c1d50c0e10f40088229059e083c16180af107202ec32440af887a083c00a93f50096181c6ce863b015e20e407742298c7e005421e93f50096181c00886cf059e083c13b82ef107211da107d3f50a49075621e8092835b3bfc86e905b035a43420e5c22307c906b624a801681fb2f8439a80fc83531da46c941a78dee08fa0bec385273503ee0a4858d01f505c673d8fd481fb1cbc0e5802c800f03f42fd94c72c76209400385d88257187c30181d4820705acaaa40f78eca1dac6c9408d84ba0d92045c17d122251ba043c7bb0dce26340ce877080fb01cc109885b10be1ffc3f881f502060ef2011c07d0e3203dc59e8f09010e008c5bd86fd1b2223fc430808d16d604ac5298981011504ae043807d00462dec37e871901ee2cf47848d9111fe21840468b6b11fa231c03f8ad1004e472c5bf94fb04d2039c8f2408d810e005c4718a23011903de043802316f601f400b80f716d604ac5bf8435046a02360468a52825703dc5b5817115a2081404e8b5f00462dec00b808700fa1ecc0b88ad100fe294c11083f110b623e445486fd0e5604ac99c417180fa1ecc043802316f61bf400b821d07e2216c3ff88a911f24c34a1b872b00da04ae20f886681ef0e6404380db802e416a043c07d01b62b441c18b3d010e544c5b540db810e06b2045d2af15a1021e1b7807d06ea0e041bf8b5f15a22cf404381a916fd021e03f8a5307ce064cb4a8005117e4fc45b0921904ae0ac49238b50804701f406d8a5300462dfc0438b6b01162b44068c3810869021e0688ad1010e08a41cd921281a3008c5bf80db14a601f4068834b1679034603e802316fe036c52984d929f622fc90c88c311f21ffc3d880d116be54dc2cf9527049a01b431683e281a3005c1c688f50255008e01180d115a205e4043839b254d034601180db14a6034403e4023802e2dac06d808b291601f43d98ad107020fc442e88e710be223c529824716ee03642a0897712f60c94127867f2d9e4c2c6da945d012a193c3178633083e518c05393dd10ea21cc5af8881119e118c01140db81b603dc3ca83d5273e09a207bc0db25be09a40cc83d481b701f403f8ad10e32005c07b939f16fe53ec46188f902e2069c59e80db0841069e03f8ad100fa005c668952d16d505c603f8ad100fa) (q (ReplayFast.packedGroup 6 0x5c03a8c69008e0dbc03f80011446215c90c80550022066416783d5056236f4645407580160e64023c00b008e0fe48b38194808f05740008047033a326403f8aa9002e13648484047801602b402e815d000201fc554809d18d209c400b80471b6a417c645868d01e2461c232883900e9011e00b8c6902ba000403f8aa90442002c008936d10be223c42d8845015a0174830809d1d0609c431685ef055a011c126825720a230dc2ae942300ae3254201945d085a322a056c01718d202b40ae800100fe2aa4110936d10ba239c34087b703021a9c1058f388303005c0ae800100fe2aa400580ad0d0231a4110936d10ae4864487824d013a4ed2056c15d000231a4056818110be231c0ce8c9900fe5a54554419d8016081411586d307a5060603f8aa90442005c97d40ad82ba000403f8005015a02841e9415d81b631a4008838116a6326a049c4d1242101f600883b280170604049815d179e005c01d800119b6002caef92b718d22aa41be8e8304d2008c1c58c3702d20744268807d1916035c534805c8017000401d809302ba2f3c0ce8c6906fa005c64c92c110b61ffc74180010716002c61b419d82ba2cb40cacf3904d1024e0ae8bcf030200040398aa901262cb4634409382ba2f3c0c0800100e62aa495b8c990006281c00b837d0126455c31d86411c4a15f43748cf481272f3c0c0800100e62aa40e888572432015416c8017049a39d446c8093191506060ae807f074602b20bdc0170ae5057664d8bcf082e1ebc134815d1e7206640bd415d830253d420b8181179e48d464d800107061ebc00b8c6902ba216c47c9581192a06541238c8a832b2b0496f8aa8830309a420b87950f5a326c5e787bd02f73ce40b9807f10ee000420f842d0706261464a416d959e2b5c5644161804e0b820aec4790045051e0138e8e822b036433f81ca81df1c1436340ab801e006413189b0809f013c1a44051a12205b400b402d8a0a593c283401180060042012c74100c5000e01680250006009c0ca8015059a0b1c226402d8006083a012c07f0156051c0ce80508007000c01280ef002a1da43b186e10342271a001c603004e06540b081990cea00540ae802d03520d0419d812f00061784911818129d6045464e817a830301fc11f402d802a1e4c30d802d125504168ba8e388173154c71c40779fae2124881405b80221de201bc18100ee02e42be895d0b222f74272805b00fe2b941098755006e22e40ca8bc90f6e01fc57280631baa0ae45e4919b24be0accb2b94f0806f2f2403f8ae50426074c0318dd5020a070c8cd92e50566463c457925f10c2595c01b41c397ae49845e487b700fe2b940e281c32cae0fb442d885f1152223c1598d6508a2463cb0b937525ee2e92082c02700fe074c6ea806317922b943aa89a101ce0384082936d10b622a415993ab0aed0ace26e84e728422f8a082d59725a20afc0824181817216242c880b51bae2f6a05cc077168e1ef42be85bc80ef15f42c785810b1637840c085dd1592134c008875500ee2d0c27389ed0aee35943d183d5017101de07a866d12c6259c4b282b3167e0ee431686770cea491470a8b3b00c60e0403b42b3804e039c07089c70dbe47cc0ce8114830315f46f081810bb90a9e26c843903e2277214ec38912e5079645687f10a9207c40f28108833f0c741369653011a01240cf88bb12e50a16434851284d7111c057844c848314347544217844a088c55240a181423282047c00f011d080626c848e83eb1ebc5c94099802a0262070c5cf01c1075e3af828483a71b9c0eb41138066044a020c04106a505061098140806f087401b41d18f6e0f8200ec01b003906960408e4483371414258415d8c820b7a076c2410a9d008601080ec829f00540e940e18bb60a72033c511029d018e0318beb246a2f2c0708301174e2d9c0318beb134a066403383771acd03865ea806317d64e7c0318beb16922f2c0cd83cd177a1d5c3de815d134a29c47b0801104aa11ac5f481a5100e2034404888b22ea21642d6936511c62f645d394f5041203844868351121106960318beb1692066c5e5801104aa2fa40db8d6717be0f345de93790afa3d843de967929ea2b9a0cdcbcb00c62fac5a4821702ba1edc1f7885f033629c450185911bae2f7a0cdc063273e2faa0aecbd500c62fac26b84c914e22f6401384ea80c72d242d8842700c6074453886ed02ba07d45e5826b270652a415d81b103ee08045f4819b08e6467c46088c506de20248ba950b12122f5471c822700da0692135c1d114e23d9c5a441f583a229c40318b4927123d9a0aec15d16cd074603192451796074418088b7174d074603f924517962d2410c806304d64db442b921910b622a40cc9329174e1a040fa82e5054e09341d6953f2a160d7c3898b8d03a107d60cc9329174e216c422885f04d649145e583d700fe2b9c158925f1e96542c0d8830f17660d3c0b481f4854f06641728dbd049a2f649f8887707aa2ecc20f933917c909ae922807f06de064c4844229aa161c4c38781d080c72f545a4806317be16345de81b50432117c460880904523d84b3c936715ce4abc5e5422980c62f7c5de8b4900fe49145738f731795018e5de8bd50b6208a45e592450dda29c45a484090b1e2e9c50288bf273622c41c2805b17d24c749a5845117b2018c9eb42299692) (ReplayFast.packedGroup 6 0x1fbc06e401d8a9a4e7c0169261010600742be803717a6378404380cb00c6005c03f8001177e08d40cc83d517a10076016939f24c2039c001836f004e479400e84d3002e38945df401d805a4e7c93080e7004e47942a680cd0106038405f801100fe2f245728b4703320be400e82cf0cd2353c04d875513b61de402f832726c61664031965717761d340b740cba73e00b401391e501ce4982041c9a109a6265a001d41b01b6000c5a980cb005a01fc041825f03320be400e80e7002a0384001893f0a9a0b3c322896d0cd24a2404d81248197153407280e3047a08bc01392df0f264d2406589ab02b90396071822f004e4eac1338e7504fe0372071c0db12764adcb65807f12124b7c3c995b7004e0d9c1b5817f02660a5a06ec0270899020e016807f01060372012cd3b0049031e0b684ab076902b63b782d68153030c09d4085866a05d2015c015010a00ac933409982ca059c3eb407b873e0cec19c8cc5063101de1c9810e80a3058401a805105125a92028cdb11d5100d61ac8fc2805b009c757811b2122005c097803500ee4404013800301ea111c016842f015218043ef8e36805b0614013811b088e187409780350a9a424400b8077005a44040658237018e014403d878310d213cc23891e50862279c432808080f7061409780270236111c01a854d2122005c03b802d019608dcae580cd000601fc295807b05e6487c0e98cde80f718740638e1900a210c412180ef039d01466ff8be0805b009c9d590910a9a032c066800300a211bc07391e5002a038405680c701fa01fc0168535010101de2a680cb019a009c001807f2c9e04c4b518505088e0f1403b4035825e06142a69091002e046c88080350196000c071807b000e06bc3d0841510de209c0898fdb085e0d540ef94b080f7038c0978185023644040138003005202640d7807a81334244013807f0c0a1ae4a4e80392836054c04c88f081c704bc2a69091002e009c9d5807f01c60544014949d11e24e7c072407ba93a01ea0a8c0e3025e0614848811b000e146c0df40e3825e06148488017004e4eacae5811b2202000c07a920b23ca08b413f80e301ce582ca0d8007035e054443484f3085e13bc22a41518a560bca097c1c1004e06140d495dd02a218fc2a69091002e4eac08d80cb019a000c0e18447078a04bcb339267059e026c15f948483873f54001811b035e009c0c281a92bba09c4880854d08aa17d4098886480f703d403d8d8d0fca3cc47ee886f0c1107060c28027035209c408d910101ea527403d87c9103e101c7ea4185841e046e8488fd50006450c207817101ea17ec34b963b00ae06148a040e5806e039408d8211017e01fc5648adf15ca4e0c22f8add090e23020dfc53b010106a60038206833b19dca864195855e018a0c2c43d224d06061ab81bf1a5d05c6848817122023f548488443051645020bad37b06d1057e14d824282bb4eac90482d082b7001c2274151804e0c1400382a4827b3bbc9ef92428277132c9c74045843a05a46e48044822f035c18189dc80570c8c3ab92770055010602091c4821b02ec16b40e980fe1862067d289059d031e4d184b48163135c3ef4083822e34ac0ff403b8d02035c26c81ca800f0a443028737000e01fc1cf80bb02c200e2003c6050e6e001c01d86490c3a02c201dc007019e00441388082800f033c0088443007609c48508fa31d1a424400380c71dd900ee01d9235002a1cdc30283ad06660a140fc939c819f00ec9cf82c100220a4406384470c3a02fc00a80cf16d2026a067c7370076033c2be923506de1b24316804f1d861c7c39488fd101e200c6eb82832cf207ac6fd40cf802209e400b40c7807651b418980ba81070fd42ea403b802a004414886cf00760a8c14f8083009614cc0678333087a572c9d59635263204f44b64083807618fc14f82a300220b3c39b8605088e020c19993ab093609c400a8011070e03a437a894103321dac69484991b25020e01d82a3088e18fc1388011059e005439b836f0c0a1b24316833707320e1c37089410136198c15f80e90ed6364c0418499063d020e6c9810d0eee1bdc216857d010500ee01d80110d9e0a4400a873706de1814364862d1a421924ad888690e8a186c031872911fa23dc46392190276012c063833302e9031e01d8745084e004416782b1075a0ccc0ad920b27ae031c0a8415b8d9e0b3c65d82c882a3057c53792471a2a2e9209dc03b0e6e181401c40b18582111a056c0b1015903a613c83608107020c9fb813b04a65364678407780ee09cc01b40df82a203a426484d707022a6a056c413243d015605686030ba61744ad984ad00aa0a7c16b82cf0d9e33b4149815b01bd01560ae86030ef215f405686070ba217b430f82d7059e1b3c0b08ced05b20cec19f836f027e077499880f5248a48dc15581810eaa16640e0805507ea316c12084930da20a2402980631b1a14f4b2b418183ba353c054826a82bb180c25680ad0ba61744a64829305ae0b3c3678ced04c6037eacf829b12e502b63018987047a17442e9818523ee08344998603130e08f42e885d3030a037c98740758b1e28a2023c77d0f0e1a9a005c07518d202b4110804706de002c00b839f07420e1c0008c9b186e1ecc4ec40ad808e002c1d0800b1552011c0138207002e01d4634807f00021b2464d8579192a)))) (q (q (ReplayFast.packedGroup 6 0x1f401c416b8dea375c00887790b3212b40b780490096010c0d5853b07360e2419f81ad28d205e411b921702d505be008824282d7083c848416982de0c2418380cc82830044051410b970a2db42028b868173163c05c410381aa042a051c049048500a61c281830e2a058490b820f0051024e3db840a810b02143bc402d812600b40488bbf00e6061c0bd40918132008c0488c6b00fa024c0b580a3115e20140c38141005a040c6eb800b1bf636e40d18c0304ce06c40da9543188d040e011807d18e2028c45588e722ea1ebc0a0802d002e319c11680d92d9e04243368c74814701f4638809118d6024c04c86fd2842137405181ef18da040c6eb800a814702640fb80a3297e002a051c1f7012231ac049807d18e2026437e8103197e31b2049c18f000102460488099005a005c12393dd18ce107c0b48c7101260004102822d177e028ca2e4093812202649ee841f048e319c0168093100e222ca2e4093812605a46388099048e319c01681c515822efa049c0990126002c00880230b0e095463641c58126002c0118149012255bc0118141188e001494b416981221c541c585428123008c61780990f7a024c005807d012231c463687af0b2e4a14000847500221b2414340939bae0262048c023005a024460180d7185e01f40c783db000236e40b484108123024c1168017004600b4048814118ce03640848197802231d2049c247013102460488099012631b40cb95a10001065e01181410fd6486461783db013200b40b4824718ce036419581b50389024e01181410126002c3f688090fd630bc1ed802d0b0e06dc0c7800102d2052419581db01b200149dc8c66831f082c04c40938132008c04985c10001024e04c818f18da06dc0a087eb185e0f6c01681690656036413f4091985e0264016801704d20004048827b043605a40cb880122ea024c13fc24718cd09a6617809904d257ac6384269977e09a404c8023028200b412385b918cd09a604c801700da53041b783a3048e31c4633822d195618dc251409998de03141344079865a0cac3fd8099105900be017807909761f820e2cc470ec2071401694a907964d7c601427d991a152213cc63704eb1f9ca9a878b0831087626c86fd068a07c410e427384a60012128c591140509267ba8174833f2adc098410f841a043a054c215015100ee181803a811f0e1c0cf40558c0a015200cc019011d077e03281de846b00446e74091812200b2115c4510ac1087626c82b5141907fe26c88852d29074627f89d7067d06fe8d981ed1451057e367815e825b2cc49d8815c815f02bc17e80af060604b411581d1246a087403281ff0492070c0df8011070a17e411a89251a8e0b6c12884d329ae287a124c1bf00220744003806510d20b3c367889f05910726acf91f68387004408641bfa73607420cdc1c305ad02be05781d1246a066c1848130833702bc18480af00ca07fc09680ef033605440be81d0833718dc64b827d1a8d04b695781d0815f02bc5d2817500ca018c0e884d9255e08ac16d817d1e7502be91a81d080cb019459481d0812f51a40df4065812e00441c5812d165202bc3dd86e90ad6349c25695b313b61d4419f8da900ca066c13992a0825b02bc04b801105360722032c7ef0c3a0924032812d0a5507261218432815f072404b8007002202bc16b41c9802215aa04bcac3012e058e14d812b8022090c1484097812e058c1a0409784ea0d0430287350dba025c4af82cf02560722087ca31021d09d6374833a82df05bc1858b3a84e70464040426b806e2efa133c3dd01ae0a3a131c657091a11ec804425f85d6260a0a3c011028e1bd4916815a84af5a9422a907884a7323c217400380060bc2126c0031e890436001810c8487000c93540df8006037a10bc003042d026e0018294802b005404d405b8006016a120c015068d067e00a819e847f000c150423d80060b0a05dc003017508de001834284130054104423580063cf2117c01506d9013e001804e826f000c09b40c580060312116c00306b508ae00183f2843b000c2eb42138006295a059c003016508460018df2841f000c44e420d800621c2096c0150259081e001870683ff000c58641f980064cc20efc00316cd0776001839683a7000c44b41d1800624120e7c0030505072e0018d188387000ca3f41c180061c7a0dec00329b106be0018ec2835300544cf4199800621fa0c2c003148505fe0018a7482eb000c52f416f8006292a0b6c00314c9059e001916e82cb000c51d415d802a17aa0a9c003149905460018a728277000c53c4133800629da098c003150104be0018a7a824b000c520412180062a6a08dc0031539044e0018ab0821f000c53740fd800628d207ac00314fd03be0018a3681cf000c54140e58006291a071c003147103860018a4881bb000c54240cd80062942065c0031465021e0018a3c8107000c54f407f80062a8a02fc003154900b60018a98804f000c522401d9542000e01680270006048400e402d8006009c00e81a90379007600e80270642017c01393ab2b9601fc0019245005a0eb42a68011000e02bc43482cf19da09d4479405f800601fc922802d075a248400e80270642000c1ab80272b9600540038055050900b600e854d0006009c1c5802d000e02bc02f87ef0e89017e0138446805b000c00e838b22ae) (q (ReplayFast.packedGroup 6 0x7c01780930c6e021c054801d004e07745859393014a00b200ec01f000a00bc0498087015218dc563803d07060d2ca7d81392bce048445f80dd010619fc2a8888b27ba4eec05e841f003a12bc1908453087a10a2054c07f16262b0463b4087812600bc002801f010e01fc6ea8b131302036c64196030759021e0498005005e2b1c01e801f010e18dc1c1834b0272579c06e96030105021e016800501261ebc00f8637005e2b1c01e8027014a117c7be9361010e2bb2052c02f0b1e2b3a043c02f03ba009c016800501261ebc00f8637158e00f400980872c0610b456d83ad0ef61144567858f002e030c6dd81ed1e021e1c5c18b10810f00bc3378671129e07744a58027000a024c3d7801f0c6e2b1c01e8b0f2d2a044404396b70dfa230c462867d018e22a48ba858f002e01ac061806f03e2034c038827d037d024e002802f003e077c02f8b1500e600b402ccc8900be01ac5ba402f80b201dc643800519121ed402f8a0113fa077c01e801100262dd41468473005e22fc4608c0d109620240168077190e06dc02f806b044e01b409f924b2706313437a833f0e9e0b5418782b10619016602c803d003e103c0b84059805a007c31b80110126016405793d7002601540f14059805a004402c859900c3004c24e4059802600b4008806100b1015602a8ea2813f48840b84093805a00f4008801f02e2004c78f83b103c61664434846c80d3088c05c403d818a00f202bcde51de500f6002807f09ae00b2018c14b0125007e00f80051791007e1358b3b005a007c5da81b507b205b492188c1101222fc00884d9044602943d78211044e00c45e080d90cfe04f4a528f1b12d20cac22880bb00ae062401e82528063007c5da81b502da490c4608809044e04fc2048b9b042200c45e38887118622a426c84c108a2119c250840f013e5ae49fa841f00d1027e078809f1b4e05740ce805527ad00c600f8bb502da490c45f88b111164c742288031015e2efc2d684c1178100c6016899102da26540178b9b003e2ed492188bf11624c742289587036a23148ba88c11012230c45484d9014a1ebc054806b002e089c22c8bc100620354091877b124e107c2168dec803f00441678991132a05b415d801e814b01f4031401f803e2e6a043c4d92c5a2b7c13c8b14809713646068aed06960b6c5cd838717dd009e00280e50f6a004400080a5004e021c02584c1024a19fc0f3898702c9021e06780870196001409b80010182039422f88cb10c2134c0e08dd3019201f41b7823d03260592067c0cf0f7e56440098290819f061406580050f7e2ca407280e11de6230cac888f901fa01d40be80e28183029401380cb0b06001407240a5818203bc065800501ca04dc00084d30b1e117c46288e7014a1efc59480e103ea564407e40a5800a039400084d3014a061403e80c10382021c06581cd1eb6072c4ff81648183000400894a902ca030404387bf07ee0a440a389da8183032c002813701ca163c22f88c11012004435240b581521fcc65540b18afa0bd2049c1430f9d01be037810280f706fc06980d501f2051449340758dfe0de431b8d90809319343a488dc804710b45c44017818601d2005c2330a950016008820b062e01ec3b2859b0092002c011807d0afa02d43de800103a648d40028093002e08a4a6f8099828e0a4200bc02d0f6e002c0008149002e36e409a8c38812700b40a486f30dc21b2400b838119ca1ecc678885f10ae11d40f986f70f16203c90c81f103d6364c0ec81a9138602fc16982b1299a0b9ca9f8bf0800b008c0a48017000901ee18b859b0092002c00b802300fa15f405a846b041600040a49235000b00b4002874d0226318c049404980920264086807a81331ef43b98753016a353c22d407b8f7a01243b98751062e166c05a8f170332140412980b1013201ea058d4f50499026612983cf067e0d049508357048a033c0588652809301f418b859b016a1ef43708049021a3c5c0cc81470a02094c1fc87d30416466412681fb00f6037c104918680f744047ab903909d101de5ba80b51912026410b80a518fe162c22f88c110121ed402f84d90022030c2048c0d295231340da91b32cf204fc58a80c103be0b5c1cf807700f60d040cc9654818302d4644858b00be030c10b845f118220240da96790f6a13648d9814d028a102446288e722ea221c46188a90ab628044fe81091caa02a40f880d301aa01b463c87cb0fae00344398837018219c433782b704621284207882b01ae1a9c3168d310a8e358c64240d7917e212c46188a9140227f43c587870cfa15241e0881b190a0c4421693dd1869030622f88c1110e387433d82310949029600885088077038c01d8ae8812b1c6407f8383156501e664081c680a7030c71c809501a6035407c8926805f13643da8473118a239c8ba88bf2432232c0db858304460f74340840901ae099c17492470402045c9b093e31b66014c05280c10bde01e401740cf8cae098c23040ad8ed61d943b786f30dc202b40d080ce815b02b40fe843a8097353c10140499a9e1dbc16740438c1a4b1201cc72105320652009c0110a1205bc024851702d605bc024804b0026375c008807d0a0a00e42e885d30de247d429d860f0a06015402183ad2ab2580c107910121d221241394043802256cc44f8d152c3d00e60b7804b0086) (ReplayFast.packedGroup 6 0x4a6c750865121de3ee487980150066010c056864b1c460ca2015c02b007f00443678003003e0e7c016c34103f20a42015c003003e0274001801f006200ecae28003003e0e7c19a802d108200ac0eb8159054a098400a402d8f621bd402e803d0b1a04fc19a86f309b2000c00f839f002200fc5fc8167005a06fc5f680bf0252023416982c502b100feb4a88c11012000c00f83cd036a089c048403d8de6000c00f839f0022013c5a7802d169605dc094809d054a097401e8159010a0cd416280ad045d00f6001801f013a571201dc0032a26007a018c0e70006007ca89813302a608643d780110006007c16b80bf0d9e00c40bf808f02a21bfc1ba803b00ba3bcc02b88c30c5a08ecb3b80268077000c00f86f503f204ec1a084d3073e0b6c013403180220f340da803f0ff215f4017c5dd00b900b611280110dfe0dd467880b11c4900a60019599003d008e31696768007008c1388003165200a41388003005a48d4615402d84e200bc1388029005a2be403980af00d62d62016c02901ce09c4016402984e200bc01480230c6e09c4057803b004e0e0c002819f0062163c22b811c807709c40578029004618dc00184d7000a4e6c0cf836f016609d2011c271004500a6138802300921ebc31b804700522bdc0988981184e580c01e8af6805301541a5894509b202cc02484a90c6e011c1388003015e5a54b5b87e703fe09d446188c50f1619ec33e81f101aa00ec45488e70d4617dc0148af5068a092c2a44055816601243d78637004e0e0c64b91a502a2580c07a40498c6e011c13880af009202cc02a834b0aa204ba02acc0f004e0454578404995ee04c45608c1c807709c404a838306f200ea023c271246a000a01ec13117ea086ca8d403182a601cc565402f800a305c09d801f004600041a58c19005b2ca40014023a55e000e0028023005a305c26c8002805b01f401184d700161edc008801f015e00b40178b5705ba467c02e857d00c100be005802304421edc057801f005a0fc426b8dd3125a30aa016c37106fe391c5fb8c2b16b20284061858f2b823002011c00b003e02bc09d80050262054c2698dd306de0dfc0dd80e6803f007c0028ba4803f05d405784d9003e002c03e8063166a008c978919f079a0dbc1ba8b9903262e5a011c0371739007e00f805d00fa018c59a80110f6a05d426c80af255e177456c8b9d049215f416d8069037e2e5c0c6838501b5007e00f92af15b1007e0ba84d90f6a2cd42c680af029209240df401d8022026c1a0824100220b3c2908340801b064c56e400b80fa0014006807f001608545b9400b800a00345b9800d000a008c00f8c89003a31f44fa807f041a00f40178c830dfa00c425480470842392433d867d009223f445687f100de00b433880c303ca042427081f100150126002800d003e322401e801d18fa008c0178c83008e07d4605820d084219f433d8e490dfa2c4c3d7863713f227d400880752b021c8c619836f0d921b3436588dd2482016c25681d10b3a4c54055805504ca0ffc2348467053a05640ae841b0eb1011e37e87af0c6e01fc10688e511d623e440787f110aa01d4ac0872318660dbc364819300b6312c2be81b5160600b40618e39044e07940388066806301fc1068c77016a00b2017c00d000a322403f801f005e239447588f9111e01d4619960327ba3b8c63b402f801a00140118b131912007c106801d007a004465581f518ee302c9e2842d0ef61e4c3cd8235015a1dda011c01d000a003463e8c8900fe007c106803d00e605240aa8801020a00b2006c01d007a007c006802307060d2c08d80cd032e03ea011c03d001a087c00e80052a6a23148ba88c30ffe007c0ef807713fa280402f8c7f00de321c03985590afe016408381f101a60a9c0188190801b1ed400e803d003e003401781df00ee27f4500805f042e31fc643857f248622fc9b0888b1162303402386350c62008c0368c8509be151420f804918f21dec228856316e9012626f857f248623148ba806f11ce22fc458888b0f6a4844a12813d0b5a5b3c03880a700920b2c2b281b90f9d01b602f960327ba3b8c63c4023803e00f4006802f03be007463f82170f6a017c03b8c870afe490c9b08c0d008e18c431a88c511ce22fc458888b118622a450089fd186a0f6c2638c8502f2008c63c867f28ba16b420f85572d9e01240d3402380ee321c00e80f1278a008c0418793049e07843a78d4f03ee497c626404780be01dc643857f2486231447388bf1162230c4549393008e31e4078806d186a020c2638c8481074f14011824f09ba08aa036c077190e580c64282cb16e900be017801f007a007408d800d00da245446288e703ea04cc46188f900ea0374008838924820b3c00c82bd057e053c98a897300aa0c6c20d819c80db1634066402f805a0074017858b0b1e2dba017c223003e0c2431b803d08be3df446286710cde45d4037802f017e027a017c01f0c6e0c24111803d04ea007c006801d007a001431b83092d6e0de41b78e5500da1ed401786370a4619f418493930446042c4b88b6f16ba1b2cb018233043a2dc2017d681037d00363da801d007a001400f8ac7162a009c4a581dd129e1954b4a8637118a1f9cb5b917511ce19ec33e86cb0d9a01bc724881b11ba162c567801700d6030c0698071037e0514006401d800a))) (q (ReplayFast.packedGroup 5 0x2da40ae40138682003c0b082a504b2005a004c01f0002004c008833107120e6c1998009046e127c04b4013803e00040078161035650d419a800b0e8200940098169079a005200fc161055203ac157401b8002061ca34832f0a76146c08f8bb91682517c1e68f54801f003c0b083330662006c05796a500120724424823904ad0026b528161109226fc03c81e91e8641f400481870001006e007801106660cc413883870732006c12b86cf059e18fc32280231d82046428d81ce80370584699401382c200e2007c011001e066c0af400f801e05841a081ab0025003e9cd8161003e0abc152861f0d7618140ae8011004e09bc010800f003609dc076402782c20cf418e801f054a004436782cf18ca521415580f701e5007e0b082af054a187c00f826f001e04aa011c0b7025a206200fc34102c20a9412e80178022057a009c16100020a0414c8605003a3a8a006d38900050006000800500190006005800100fa018c1c080db000a081c03e81d5006e00040058063070200441d6809905221b3c05f81f9002655640d2801719a203ec0b44017821e2eea00ac8b7047d00060028001001b4e6c3df8291028e004c11a400180fa00540ee800b004e001457284d9000200dc8cf836f12122b241e6800c802b07740058027000a2b9426c92f1006e0002001c0050052000c01d8c0a8007000c00f8023073e538403e8005002e008c00a8b5707ce06f44d989b7026200ac3db800300ba00bc5ff80a117ea0dd4471885f101e1fc460b84d70b22014c0d98145044d00be03e8005002e008c00a813107ce06f45ab805d04424bec42f8c1709ae0942011c005005601f40118af68057001403e818700462d5c03e8187004604c460b84d7002e248c42f880f10b623e442287ff07ce0e040de80110006007c061836303da07c46fd805d0bba15f48fe822717fe04fc136804517e9005e00b8c2a80530044001801f020200a400a8022805301f400bc023030e00c400189b9137a00ac0d7802900ba2d6460c858d09b21ed4061806b00f6005a014c029004500ae0118003024e007a011c023005600c401d804b01b5008e015802300620044001801f06de544c6068b4f15da022c3d7969505ae064c46080bf17f220240da80330afa16340174033acf246cc02e813f0a2d00ae1f3802b035e2d64019836f0116064c60083cd123e3062019c3e7005606bc0118934805700c40688acb0062008c1f380d10382522421a83cd06de24440c98aea804713640184015807e1bd402e86c90006007c01d8031007a16340159335002a302437e80230111005637a805d0076000c00f802b007a1634008839f013a) (q (ReplayFast.packedGroup 4 0x26c0178007038600540048011059e191431f829f04e20e1c19f8ec10a76062c0118025004e002c109800505f6003a00ac02f000e070c00a871900ca006400f86d7002d00560178007002a00042f28744802b00bc00381c3001221a4008838905220054040801a802b14fc29d8f7928ee08dc00a80192142007c00b848106f5000e0108002805f00441d7400384be000a015c2d90391002600480348053002455a4027a7ae000a012c9870005008e16c81ce80430b640e0401f80123e6a00dc0091f4500660048f2e802f00247d3401580123e7a009c39907360002007c0091fa9002e7dc80098022026c00580090671002e00781410015003e0b081c302b6002419f400b838610ca004c1c30026003c004800b06660cc4028816100220f3c020882510da09c416789871de208e430f94c905da060475187911c31004e0078009001609c40b09157244e112a005c27102c20a64140861f00221b3c16b82cf0016055c5f0400b83f20d02004c0090026000400a801106620ccc1d1838907360f3c2f0800b003608dc705401580260004004800f02c206ac19a8011003a057c4c385e100320a4a009c013066600440078009053e4f5c1c38331130e51a428d8455000a0cc4199851b0a7605cc88040138012003c0b082a504b6004c35d86050022) (ReplayFast.packedGroup 2 0x4002939a80030584008829101460014003802f003a0024302804d00020a9400882cf0006006a004c00500221b3c0164003867200a435d8002800f03a4002c161000a0e740b18005002600bc3a28007067e0e640158d21001a5322002c1610022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36489 : (runProg 6 (evenMask 217) (s36489,get4 s36489 0) p36489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h44 h56 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,(R Z7321 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4547,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5452,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z173,Z3665,(R Z7530 u88 88),Z173⟩,⟨Z978,Z4809,Z978,Z978⟩,⟨Z1930,Z5738,Z1930,Z1930⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6788 u44 44) u108 108),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨Z372,Z3866,(R (R (R Z7749 u44 44) u104 104) u108 108),Z372⟩,⟨(R u56 Z1191 56),Z4987,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2134,Z6026,Z2134,Z2134⟩,⟨(R u63 Z3031 63),Z6978,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4172 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,(R (R Z5163 u78 78) u102 102),Z1413,Z1413⟩,⟨Z2350,(R (R Z6274 u44 44) u108 108),Z2350,Z2350⟩,⟨(R u63 Z3234 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7382 u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4674,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1782,Z5489,Z1782,Z1782⟩,⟨(R u113 Z2632 113),Z6666,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3708,(R (R (R Z7559 u44 44) u88 88) u108 108),Z194⟩,⟨Z1006,Z4854,Z1006,Z1006⟩,⟨Z1946,(R Z5807 u102 102),Z1946,Z1946⟩,⟨(R u56 Z2881 56),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3992,Z7766,(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R Z5027 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2167,(R (R Z6083 u44 44) u108 108),Z2167,Z2167⟩,⟨Z3086,(R Z7021 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z605,Z4238,Z605,Z605⟩,⟨(R u90 Z1435 90),Z5215,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6374 u88 88) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,(R (R (R Z7469 u44 44) u104 104) u108 108),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4743,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1854 100),Z5639,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2687 100),Z6691,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z258,Z3759,(R Z7653 u104 104),Z258⟩,⟨(R u86 Z1057 86),Z4889,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),Z5864,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),Z6882,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,Z4054,(R (R (R Z7824 u44 44) u104 104) u108 108),Z460⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5066 u78 78),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2189,Z6147,Z2189,Z2189⟩,⟨(R Z3121 u108 108),(R (R Z7084 u88 88) u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4428,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1473,Z5260,Z1473,Z1473⟩,⟨(R Z2503 u108 108),(R Z6466 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3296 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z7510 u88 88),(R u65 Z118 65)⟩,⟨Z953,Z4771,Z953,Z953⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6738,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R (R (R Z7692 u44 44) u94 94) u108 108),(R u79 Z328 79)⟩,⟨Z1141,(R Z4928 u102 102),Z1141,Z1141⟩,⟨Z2086,Z5982,Z2086,Z2086⟩,⟨(R u126 (R u90 Z2998 90) 126),(R Z6947 u88 88),(R u126 (R u90 Z2998 90) 126),(R u126 (R u90 Z2998 90) 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4116,(R (R Z7847 u44 44) u108 108),(R Z507 u78 78)⟩,⟨Z1381,(R Z5125 u78 78),Z1381,Z1381⟩,⟨Z2316,(R Z6198 u82 82),Z2316,Z2316⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R Z4518 u102 102),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5298,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6558,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7354,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z4598 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5458,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6619,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3677,(R Z7542 u88 88),(R u100 Z177 100)⟩,⟨Z982,Z4831,Z982,Z982⟩,⟨Z1934,Z5748,Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R Z6798 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z377,Z3881,(R Z7753 u104 104),Z377⟩,⟨(R u56 Z1201 56),(R Z5003 u102 102),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2142,(R Z6035 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3050 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4194,Z567,Z567⟩,⟨(R u90 Z1423 90),(R Z5173 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2357,Z6310,Z2357,Z2357⟩,⟨(R u63 Z3239 63),(R Z7178 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7389 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z790 79),Z4694,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1788 u36 36),Z5499,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R (R (R Z7613 u44 44) u104 104) u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4869 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u56 Z2885 56),(R (R Z6843 u44 44) u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u1 Z426 1),Z4006,(R Z7797 u104 104),(R u1 Z426 1)⟩,⟨Z1274,Z5038,Z1274,Z1274⟩,⟨Z2171,Z6091,Z2171,Z2171⟩,⟨(R Z3095 u44 44),(R (R Z7029 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z614 u108 108),Z4322,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1439,Z5235,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R (R Z7490 u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R Z888 u26 26),Z4749,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5656,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2695 u120 120),Z6706,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z272 u22 22),Z3763,(R (R Z7662 u44 44) u108 108),(R Z272 u22 22)⟩,⟨Z1075,(R Z4904 u78 78),Z1075,Z1075⟩,⟨(R u56 Z2033 56),(R (R Z5935 u44 44) u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2965,(R Z6901 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z472,Z4072,(R Z7829 u104 104),Z472⟩,⟨Z1350,(R Z5071 u78 78),Z1350,Z1350⟩,⟨(R Z2212 u44 44),Z6155,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3136 63),(R Z7091 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z676,Z4464,Z676,Z676⟩,⟨(R Z1496 u94 94),Z5264,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2511 49),Z6490,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z7256 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u65 Z130 65)⟩,⟨Z965,Z4776,Z965,Z965⟩,⟨Z1912,(R Z5718 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3830,(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),(R u79 Z340 79)⟩,⟨Z1154,Z4953,Z1154,Z1154⟩,⟨Z2112,Z5998,Z2112,Z2112⟩,⟨(R u126 (R u90 Z3004 90) 126),(R (R Z6952 u88 88) u104 104),(R u126 (R u90 Z3004 90) 126),(R u126 (R u90 Z3004 90) 126)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4124 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,(R Z5136 u78 78),Z1390,Z1390⟩,⟨Z2326,(R Z6210 u82 82),Z2326,Z2326⟩,⟨(R u126 Z3214 126),(R Z7152 u104 104),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u15 Z730 15),Z4525,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1617,Z5305,Z1617,Z1617⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7290 u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z7360,(R u65 Z20 65)⟩,⟨Z758,(R Z4614 u102 102),Z758,Z758⟩,⟨(R Z1733 u36 36),(R Z5474 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2594,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2594,Z2594⟩⟩,⟨⟨Z181,Z3688,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z181⟩,⟨Z986,(R Z4840 u102 102),Z986,Z986⟩,⟨Z1938,(R Z5792 u102 102),Z1938,Z1938⟩,⟨(R u56 Z2860 56),(R Z6805 u88 88),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z390,Z3885,Z7758,Z390⟩,⟨Z1248,Z5007,Z1248,Z1248⟩,⟨Z2146,(R Z6059 u94 94),Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z7009 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4209,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1427,(R Z5181 u78 78),Z1427,Z1427⟩,⟨Z2366,(R (R Z6331 u44 44) u108 108),Z2366,Z2366⟩,⟨(R u127 Z3248 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z7400 u88 88) u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z4716,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1798 100),Z5601,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u56 Z2654 56),(R (R Z6679 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R (R Z7638 u44 44) u94 94) u108 108),(R u65 Z227 65)⟩,⟨Z1023,(R Z4874 u102 102),Z1023,Z1023⟩,⟨Z2001,Z5833,Z2001,Z2001⟩,⟨(R u49 Z2929 49),(R Z6865 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4024,(R Z7802 u104 104),(R u65 Z441 65)⟩,⟨(R u90 Z1317 90),Z5047,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2181,(R Z6114 u88 88),Z2181,Z2181⟩,⟨Z3101,(R (R Z7046 u82 82) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z618,Z4342,Z618,Z618⟩,⟨Z1452,Z5243,Z1452,Z1452⟩,⟨Z2454,(R Z6398 u88 88),Z2454,Z2454⟩,⟨(R u63 Z3270 63),(R Z7235 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z7502 u88 88),Z88⟩,⟨Z934,(R Z4757 u78 78),Z934,Z934⟩,⟨Z1871,(R Z5673 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6719,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3769,(R (R (R Z7668 u44 44) u104 104) u108 108),Z300⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4912 u78 78) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u56 Z2040 56),Z5958,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R Z2988 u26 26) u62 62),(R Z6907 u82 82),(R (R Z2988 u26 26) u62 62),(R (R Z2988 u26 26) u62 62)⟩⟩,⟨⟨(R Z484 u26 26),Z4080,(R (R Z7836 u44 44) u108 108),(R Z484 u26 26)⟩,⟨Z1363,(R (R Z5093 u78 78) u102 102),Z1363,Z1363⟩,⟨(R Z2236 u108 108),Z6163,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7116,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z689,(R Z4478 u102 102),Z689,Z689⟩,⟨(R (R (R Z1525 u22 22) u26 26) u62 62),(R Z5279 u102 102),(R (R (R Z1525 u22 22) u26 26) u62 62),(R (R (R Z1525 u22 22) u26 26) u62 62)⟩,⟨(R u113 Z2526 113),(R Z6519 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R Z7270 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z153,Z3642,(R Z7522 u88 88),Z153⟩,⟨Z970,Z4782,Z970,Z970⟩,⟨(R Z1920 u102 102),(R Z5723 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u56 Z2765 56),(R (R Z6757 u82 82) u104 104),(R u56 Z2765 56),(R u56 Z2765 56)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z4958,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,(R (R Z6010 u44 44) u108 108),Z2119,Z2119⟩,⟨(R u126 Z3008 126),(R Z6957 u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4145 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,(R Z5142 u78 78),Z1399,Z1399⟩,⟨Z2339,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2339,Z2339⟩,⟨(R u126 Z3224 126),(R Z7157 u104 104),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u15 Z735 15),Z4532,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1631,(R Z5434 u102 102),Z1631,Z1631⟩,⟨(R u49 Z2543 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7308 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7375,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1753 100),(R Z5479 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2621 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3697,(R (R Z7551 u88 88) u104 104),(R u100 Z185 100)⟩,⟨Z990,(R Z4850 u102 102),Z990,Z990⟩,⟨Z1942,(R Z5798 u102 102),Z1942,Z1942⟩,⟨(R u56 Z2875 56),Z6826,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z3980 u78 78),(R (R Z7762 u44 44) u108 108),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),(R Z5022 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨Z3071,(R Z7016 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z591 u44 44),(R Z4220 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1431 90),Z5210,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u126 Z2380 126),(R Z6354 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 Z3252 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R Z7410 u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4738,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z5623 u102 102),Z1808,Z1808⟩,⟨(R Z2671 u36 36),(R (R Z6684 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R Z7645 u104 104),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),Z4881,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,Z5848,Z2019,Z2019⟩,⟨(R u113 Z2946 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4036,(R (R Z7810 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5061 u78 78),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R Z2185 u108 108),Z6131,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3115,Z7062,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z631 15),Z4361,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1465,Z5251,Z1465,Z1465⟩,⟨Z2478,(R (R Z6430 u44 44) u108 108),Z2478,Z2478⟩,⟨(R u63 Z3274 63),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7506 u88 88),(R u1 Z104 1)⟩,⟨Z949,(R Z4762 u78 78),Z949,Z949⟩,⟨Z1880,(R Z5678 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2727 113),Z6727,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,(R (R Z7678 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1129,Z4922,Z1129,Z1129⟩,⟨(R u56 Z2050 56),Z5970,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u126 Z2992 126),(R Z6914 u82 82),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4088 u102 102),(R (R Z7843 u44 44) u108 108),(R u90 Z499 90)⟩,⟨Z1371,(R Z5100 u78 78),Z1371,Z1371⟩,⟨Z2241,(R Z6182 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z7131,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4496,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5290,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R (R Z7275 u82 82) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3649,(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z165 u36 36)⟩,⟨Z974,(R Z4804 u102 102),Z974,Z974⟩,⟨Z1926,Z5730,Z1926,Z1926⟩,⟨Z2806,Z6769,Z2806,Z2806⟩⟩,⟨⟨Z359,Z3860,(R (R Z7736 u44 44) u108 108),Z359⟩,⟨Z1187,Z4964,Z1187,Z1187⟩,⟨Z2128,Z6015,Z2128,Z2128⟩,⟨(R u63 Z3019 63),Z6973,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4154 u78 78) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1403,(R (R Z5158 u78 78) u102 102),Z1403,Z1403⟩,⟨Z2345,(R Z6226 u82 82),Z2345,Z2345⟩,⟨(R u126 (R Z3228 u94 94) 126),Z7162,(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u79 Z743 79),Z4539,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1655 u94 94),Z5443,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2547 49),Z6595,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7312 u88 88),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R (R Z7338 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4548,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3668,(R (R Z7532 u88 88) u104 104),(R u100 Z174 100)⟩,⟨Z979,Z4811,Z979,Z979⟩,⟨Z1931,Z5739,Z1931,Z1931⟩,⟨(R u63 Z2826 63),(R Z6794 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z374,Z3868,(R Z7750 u104 104),Z374⟩,⟨(R u56 Z1192 56),Z4989,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4174 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R Z5167 u78 78),Z1414,Z1414⟩,⟨Z2352,(R (R Z6275 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z7169,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R (R Z7383 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1785,Z5490,Z1785,Z1785⟩,⟨(R u113 Z2633 113),Z6667,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z195 1)⟩,⟨Z1016,Z4855,Z1016,Z1016⟩,⟨Z1947,(R Z5812 u102 102),Z1947,Z1947⟩,⟨(R u56 Z2882 56),(R Z6835 u94 94),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u1 Z415 1),Z4000,Z7767,(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),Z5031,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2168,(R (R Z6084 u44 44) u108 108),Z2168,Z2168⟩,⟨(R Z3092 u44 44),Z7023,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z608,Z4240,Z608,Z608⟩,⟨(R u90 Z1436 90),Z5216,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R Z7470 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4744,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u100 Z1860 100),Z5643,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2688,Z6694,Z2688,Z2688⟩⟩,⟨⟨Z262,Z3760,(R (R Z7655 u44 44) u108 108),Z262⟩,⟨(R u86 Z1058 86),Z4890,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),(R Z5887 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6884 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z463,Z4056,(R (R (R Z7825 u44 44) u104 104) u108 108),Z463⟩,⟨Z1341,(R Z5067 u78 78),Z1341,Z1341⟩,⟨Z2204,(R (R Z6150 u44 44) u108 108),Z2204,Z2204⟩,⟨(R Z3122 u108 108),(R Z7085 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4434 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,Z5261,Z1490,Z1490⟩,⟨(R Z2504 u104 104),(R (R Z6474 u44 44) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3297 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7511 u88 88),(R u65 Z126 65)⟩,⟨Z960,Z4772,Z960,Z960⟩,⟨Z1896,Z5700,Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7694 u94 94),(R u79 Z331 79)⟩,⟨Z1142,Z4930,Z1142,Z1142⟩,⟨Z2104,Z5983,Z2104,Z2104⟩,⟨(R u90 Z3001 90),(R (R Z6948 u88 88) u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z512,(R Z4121 u78 78),(R (R Z7848 u44 44) u108 108),Z512⟩,⟨Z1382,(R Z5127 u78 78),Z1382,Z1382⟩,⟨Z2317,(R Z6199 u82 82),Z2317,Z2317⟩,⟨(R u126 Z3208 126),(R Z7138 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4519 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5299,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6559,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R Z7355 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4600 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6622,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z178,Z3680,(R Z7544 u88 88),Z178⟩,⟨Z983,Z4834,Z983,Z983⟩,⟨Z1935,(R Z5789 u102 102),Z1935,Z1935⟩,⟨(R u127 Z2850 127),(R (R Z6799 u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z378,Z3882,(R (R Z7754 u44 44) u108 108),Z378⟩,⟨(R u56 Z1202 56),Z5004,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2143,Z6042,Z2143,Z2143⟩,⟨(R u127 Z3051 127),Z6997,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z576,Z4196,Z576,Z576⟩,⟨(R u90 Z1424 90),(R Z5174 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2359,Z6314,Z2359,Z2359⟩,⟨(R u63 Z3241 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R (R Z7390 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z791 79),Z4696,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1789 u36 36),Z5504,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,(R (R Z6676 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3721,(R Z7633 u94 94),(R u65 Z221 65)⟩,⟨(R Z1020 u82 82),(R Z4870 u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1978,Z5824,Z1978,Z1978⟩,⟨Z2912,Z6845,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z4008,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z434 65)⟩,⟨Z1277,Z5040,Z1277,Z1277⟩,⟨Z2172,Z6095,Z2172,Z2172⟩,⟨(R Z3096 u44 44),Z7032,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z615 u108 108),Z4326,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1440,Z5236,Z1440,Z1440⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6386 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R (R Z7494 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4751 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5659,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2700,Z6710,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z276 86),Z3764,Z7663,(R u86 Z276 86)⟩,⟨(R u86 Z1112 86),(R Z4906 u78 78),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2034,Z5943,Z2034,Z2034⟩,⟨Z2968,(R (R Z6903 u82 82) u88 88),Z2968,Z2968⟩⟩,⟨⟨Z474,Z4077,(R Z7832 u104 104),Z474⟩,⟨Z1355,(R Z5089 u78 78),Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z6158,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z677,Z4470,Z677,Z677⟩,⟨(R Z1497 u94 94),Z5266,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6494 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R (R Z7518 u88 88) u94 94),Z139⟩,⟨Z966,Z4777,Z966,Z966⟩,⟨Z1917,(R Z5719 u102 102),Z1917,Z1917⟩,⟨Z2750,(R Z6752 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3831,(R (R Z7714 u94 94) u104 104),(R u79 Z341 79)⟩,⟨Z1167,Z4954,Z1167,Z1167⟩,⟨Z2113,Z5999,Z2113,Z2113⟩,⟨Z3005,(R Z6953 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z519 15),(R Z4130 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,(R (R Z5139 u78 78) u102 102),Z1392,Z1392⟩,⟨Z2329,(R Z6211 u82 82),Z2329,Z2329⟩,⟨(R u126 Z3215 126),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u15 Z731 15),Z4527,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1627,Z5308,Z1627,Z1627⟩,⟨(R u113 Z2540 113),Z6570,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R Z7291 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7361,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4616 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1735 u36 36),(R Z5475 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3689,(R (R Z7548 u88 88) u104 104),(R u100 Z182 100)⟩,⟨Z987,Z4841,Z987,Z987⟩,⟨Z1939,(R Z5794 u102 102),Z1939,Z1939⟩,⟨(R u56 Z2865 56),(R Z6818 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z400 u88 88),Z3886,(R (R Z7759 u44 44) u108 108),(R Z400 u88 88)⟩,⟨Z1251,Z5008,Z1251,Z1251⟩,⟨Z2153,Z6062,Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4210,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1428,(R Z5183 u78 78),Z1428,Z1428⟩,⟨(R Z2369 u62 62),(R (R Z6332 u44 44) u108 108),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u127 Z3249 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7401 u88 88),(R u1 Z38 1)⟩,⟨(R Z810 u78 78),(R Z4733 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u100 Z1799 100),Z5604,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u56 Z2658 56),(R (R Z6680 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R Z7641 u94 94),(R u65 Z232 65)⟩,⟨(R Z1044 u22 22),Z4877,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2002,Z5838,Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z6866 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4028,(R (R Z7803 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u90 Z1318 90),Z5052,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2182,(R Z6115 u88 88),Z2182,Z2182⟩,⟨Z3106,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z619 15),Z4353,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1454,Z5245,Z1454,Z1454⟩,⟨(R Z2475 u44 44),Z6402,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3271 63),(R Z7236 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R Z7503 u88 88),(R u1 Z90 1)⟩,⟨Z940,(R (R Z4759 u78 78) u102 102),Z940,Z940⟩,⟨Z1873,(R Z5674 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2713 49),(R Z6720 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3771,(R Z7669 u104 104),(R u15 Z302 15)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4914 u78 78),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u56 Z2044 56),Z5959,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2989 u26 26),(R Z6909 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4085 u102 102),Z7837,(R u90 Z488 90)⟩,⟨Z1364,(R Z5094 u78 78),Z1364,Z1364⟩,⟨(R Z2237 u108 108),(R Z6174 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7121 u94 94) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z690,(R Z4479 u102 102),Z690,Z690⟩,⟨(R (R (R Z1526 u22 22) u26 26) u62 62),(R Z5281 u102 102),(R (R (R Z1526 u22 22) u26 26) u62 62),(R (R (R Z1526 u22 22) u26 26) u62 62)⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,(R (R Z7272 u82 82) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z158,Z3644,(R Z7523 u88 88),Z158⟩,⟨Z971,Z4800,Z971,Z971⟩,⟨(R Z1922 u102 102),Z5725,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2778 u22 22) u62 62),(R (R (R Z6759 u44 44) u82 82) u108 108),(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩⟩,⟨⟨Z349,Z3849,(R (R (R Z7725 u44 44) u94 94) u108 108),Z349⟩,⟨(R Z1179 u88 88),Z4959,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R (R Z6011 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u126 (R u90 Z3009 90) 126),(R Z6958 u88 88),(R u126 (R u90 Z3009 90) 126),(R u126 (R u90 Z3009 90) 126)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4146 u78 78),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1400,(R Z5144 u78 78),Z1400,Z1400⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u126 (R Z3225 u94 94) 126),(R (R Z7158 u44 44) u108 108),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u15 Z737 15),Z4536,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1651,Z5436,Z1651,Z1651⟩,⟨(R u49 Z2544 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R (R Z7309 u88 88) u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4644,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1754 100),Z5481,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2622 113),Z6658,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3699,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u100 Z186 100)⟩,⟨Z995,Z4851,Z995,Z995⟩,⟨Z1943,(R Z5800 u102 102),Z1943,Z1943⟩,⟨(R u56 Z2878 56),Z6827,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3982,Z7763,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R Z5023 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2158 u44 44),Z6071,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3073,(R (R (R Z7017 u44 44) u104 104) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z593,Z4224,Z593,Z593⟩,⟨(R u90 Z1432 90),Z5211,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u126 Z2386 126),(R (R Z6358 u88 88) u94 94),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u127 Z3253 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7412 u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4739,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,Z5627,Z1817,Z1817⟩,⟨(R u100 Z2681 100),(R (R Z6686 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R (R Z7647 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u86 Z1051 86),Z4883,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,Z5853,Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4042,(R (R (R Z7818 u44 44) u104 104) u108 108),(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5062 u78 78),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R Z2186 u108 108),Z6134,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3118 u108 108),Z7067,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4362,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,Z5254,Z1468,Z1468⟩,⟨(R Z2479 u44 44),Z6438,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7245 u82 82) u94 94),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u65 Z115 65)⟩,⟨Z950,(R Z4764 u78 78),Z950,Z950⟩,⟨Z1885,Z5683,Z1885,Z1885⟩,⟨(R u113 Z2731 113),(R Z6731 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3800,(R (R Z7679 u44 44) u108 108),(R u15 Z315 15)⟩,⟨Z1130,Z4924,Z1130,Z1130⟩,⟨(R Z2052 u36 36),(R Z5973 u88 88),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2994,Z6922,Z2994,Z2994⟩⟩,⟨⟨Z500,Z4104,(R (R Z7844 u44 44) u108 108),Z500⟩,⟨Z1375,(R Z5115 u78 78),Z1375,Z1375⟩,⟨Z2295,(R Z6186 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4498,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5293,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R (R Z7276 u82 82) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3651,(R Z7527 u88 88),(R Z166 u36 36)⟩,⟨Z975,Z4805,Z975,Z975⟩,⟨Z1927,Z5732,Z1927,Z1927⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R Z6774 u44 44) u108 108),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨Z365,Z3861,(R Z7741 u104 104),Z365⟩,⟨Z1188,Z4980,Z1188,Z1188⟩,⟨Z2130,Z6018,Z2130,Z2130⟩,⟨(R u63 Z3023 63),Z6974,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4155 u78 78) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5159 u78 78) u102 102),Z1404,Z1404⟩,⟨Z2347,(R Z6227 u82 82),Z2347,Z2347⟩,⟨(R u126 (R Z3229 u94 94) 126),(R (R Z7163 u44 44) u108 108),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u79 Z744 79),Z4540,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5445 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2548 49),Z6598,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z7313 u88 88) u104 104),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,Z7340,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R Z4592 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5456,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z175,Z3670,(R (R Z7539 u88 88) u104 104),Z175⟩,⟨Z980,Z4827,Z980,Z980⟩,⟨Z1932,Z5741,Z1932,Z1932⟩,⟨(R u127 Z2846 127),(R (R Z6795 u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z375,Z3875,(R Z7751 u104 104),Z375⟩,⟨Z1199,(R Z4993 u102 102),Z1199,Z1199⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6993,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z562,(R Z4176 u78 78),Z562,Z562⟩,⟨(R u90 Z1421 90),(R Z5168 u78 78),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2353,(R (R Z6276 u44 44) u108 108),Z2353,Z2353⟩,⟨(R u63 Z3237 63),Z7171,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7387,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4678,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),Z5492,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z6670,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,(R Z7565 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4857,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1948,Z5818,Z1948,Z1948⟩,⟨(R u56 Z2883 56),(R Z6837 u94 94),(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4002,Z7768,(R u1 Z420 1)⟩,⟨(R u90 Z1268 90),Z5032,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2169,Z6087,Z2169,Z2169⟩,⟨Z3093,(R (R Z7027 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z612,Z4246,Z612,Z612⟩,⟨Z1437,Z5218,Z1437,Z1437⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7481 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4746,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5648,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2689 100),Z6695,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z265,Z3761,Z7658,Z265⟩,⟨(R u86 Z1059 86),Z4894,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,Z5915,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6887 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z466,Z4061,(R (R (R Z7826 u44 44) u104 104) u108 108),Z466⟩,⟨Z1343,(R Z5068 u78 78),Z1343,Z1343⟩,⟨(R Z2210 u44 44),(R (R Z6151 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3123 u108 108),(R (R Z7088 u88 88) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4436 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1494 u94 94),Z5262,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6476 u44 44) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),(R Z7254 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R (R Z7512 u88 88) u94 94),(R u65 Z127 65)⟩,⟨Z961,Z4773,Z961,Z961⟩,⟨Z1897,Z5703,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6744,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3828,(R Z7695 u94 94),(R u79 Z334 79)⟩,⟨Z1151,Z4933,Z1151,Z1151⟩,⟨Z2108,Z5990,Z2108,Z2108⟩,⟨(R u126 Z3002 126),(R Z6949 u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4122 u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1388,(R (R Z5129 u78 78) u102 102),Z1388,Z1388⟩,⟨Z2318,(R Z6202 u82 82),Z2318,Z2318⟩,⟨(R u126 Z3209 126),(R Z7145 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4520 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5301,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6562,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7356,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R Z4606 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6623,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z179,Z3684,(R Z7545 u88 88),Z179⟩,⟨Z984,Z4836,Z984,Z984⟩,⟨Z1936,(R Z5790 u102 102),Z1936,Z1936⟩,⟨(R u127 Z2852 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z379,Z3883,Z7755,Z379⟩,⟨(R Z1203 u22 22),Z5005,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2144,(R Z6046 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z6999,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4204,Z579,Z579⟩,⟨Z1425,(R Z5178 u78 78),Z1425,Z1425⟩,⟨Z2361,Z6318,Z2361,Z2361⟩,⟨(R u63 Z3242 63),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R (R Z7391 u44 44) u108 108),Z35⟩,⟨(R u79 Z792 79),Z4704,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1796 100),(R Z5589 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2647,(R (R Z6677 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R (R Z7636 u94 94) u104 104),(R u65 Z225 65)⟩,⟨(R Z1021 u88 88),(R Z4871 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1989,Z5828,Z1989,Z1989⟩,⟨(R u49 Z2920 49),(R (R Z6858 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4014 u102 102),(R Z7799 u104 104),(R u65 Z437 65)⟩,⟨Z1280,Z5042,Z1280,Z1280⟩,⟨Z2179,(R Z6102 u82 82),Z2179,Z2179⟩,⟨(R Z3097 u44 44),Z7033,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z616 u108 108),Z4328,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1445,(R Z5238 u102 102),Z1445,Z1445⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6387 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R (R Z7231 u82 82) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z70 65)⟩,⟨Z917,(R Z4753 u78 78),Z917,Z917⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5661,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u49 Z2705 49),Z6713,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3765,Z7665,(R u86 Z285 86)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4908 u78 78),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u56 Z2038 56),Z5947,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2979,(R Z6905 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z477,Z4078,(R (R Z7833 u44 44) u108 108),Z477⟩,⟨Z1356,(R Z5090 u78 78),Z1356,Z1356⟩,⟨Z2229,Z6159,Z2229,Z2229⟩,⟨(R u63 Z3139 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z685,Z4472,Z685,Z685⟩,⟨Z1503,(R Z5277 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6498 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7265 u82 82) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R (R Z7519 u88 88) u94 94),Z141⟩,⟨Z967,Z4778,Z967,Z967⟩,⟨(R Z1918 u102 102),(R Z5720 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R (R Z6753 u82 82) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3832,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u79 Z343 79)⟩,⟨Z1168,Z4955,Z1168,Z1168⟩,⟨Z2115,Z6006,Z2115,Z2115⟩,⟨(R u90 Z3006 90),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4138 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1393,(R Z5140 u78 78),Z1393,Z1393⟩,⟨Z2330,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2330,Z2330⟩,⟨(R u126 Z3217 126),(R Z7154 u104 104),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u15 Z732 15),Z4528,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,Z5431,Z1629,Z1629⟩,⟨Z2541,Z6578,Z2541,Z2541⟩,⟨Z3393,(R Z7292 u82 82),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7363 u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4630,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u36 36),(R Z5476 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3690,(R (R Z7549 u88 88) u104 104),(R u100 Z183 100)⟩,⟨Z988,Z4842,Z988,Z988⟩,⟨Z1940,(R Z5796 u102 102),Z1940,Z1940⟩,⟨(R u56 Z2871 56),(R Z6822 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z401 u104 104),Z3976,(R (R Z7760 u44 44) u108 108),(R Z401 u104 104)⟩,⟨Z1254,Z5010,Z1254,Z1254⟩,⟨Z2154,Z6063,Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z7012,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4211,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1429,(R Z5188 u78 78),Z1429,Z1429⟩,⟨Z2375,Z6343,Z2375,Z2375⟩,⟨(R u127 Z3250 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,(R (R Z7404 u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4734,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1800 100),Z5606,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u56 Z2660 56),(R (R Z6682 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R Z7642 u94 94),(R u65 Z233 65)⟩,⟨(R Z1045 u22 22),Z4878,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2015,Z5839,Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z6867 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R (R Z7808 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),(R Z5058 u78 78),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2183 u108 108),Z6123,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3108,Z7058,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),Z4354,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1456,Z5247,Z1456,Z1456⟩,⟨(R Z2476 u44 44),Z6414,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R Z7238 u82 82) u94 94),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7504 u88 88),(R u1 Z91 1)⟩,⟨Z941,(R Z4760 u78 78),Z941,Z941⟩,⟨Z1874,(R Z5675 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2718 49),Z6721,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R Z7671 u104 104),(R u15 Z305 15)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4917 u78 78),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2045,(R Z5962 u82 82),Z2045,Z2045⟩,⟨(R (R Z2990 u26 26) u62 62),(R (R Z6910 u82 82) u104 104),(R (R Z2990 u26 26) u62 62),(R (R Z2990 u26 26) u62 62)⟩⟩,⟨⟨Z489,(R Z4086 u102 102),Z7839,Z489⟩,⟨Z1366,(R Z5095 u78 78),Z1366,Z1366⟩,⟨(R Z2238 u108 108),(R (R Z6178 u82 82) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z691,(R Z4480 u102 102),Z691,Z691⟩,⟨Z1553,(R Z5283 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z162,Z3645,(R (R Z7524 u88 88) u104 104),Z162⟩,⟨Z972,Z4801,Z972,Z972⟩,⟨Z1923,Z5727,Z1923,Z1923⟩,⟨(R u126 (R u86 Z2788 86) 126),(R Z6761 u82 82),(R u126 (R u86 Z2788 86) 126),(R u126 (R u86 Z2788 86) 126)⟩⟩,⟨⟨Z353,Z3854,(R (R (R Z7726 u44 44) u94 94) u108 108),Z353⟩,⟨(R Z1180 u88 88),Z4960,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,(R (R Z6012 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u126 (R u90 Z3010 90) 126),(R Z6960 u94 94),(R u126 (R u90 Z3010 90) 126),(R u126 (R u90 Z3010 90) 126)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4148 u78 78),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1401,(R Z5146 u78 78),Z1401,Z1401⟩,⟨Z2343,(R Z6222 u82 82),Z2343,Z2343⟩,⟨(R u126 (R Z3226 u94 94) 126),Z7159,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u15 Z741 15),Z4537,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5439,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2545 49),Z6586,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R Z7310 u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7379 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4658,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1763 u102 102),Z5484,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2623 113),Z6662,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3703,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u100 Z187 100)⟩,⟨Z1004,Z4852,Z1004,Z1004⟩,⟨Z1944,(R Z5802 u102 102),Z1944,Z1944⟩,⟨(R u56 Z2879 56),(R Z6829 u94 94),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3984,Z7764,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),(R Z5024 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2159 u44 44),(R Z6073 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3075,(R Z7018 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z599,Z4226,Z599,Z599⟩,⟨(R u90 Z1433 90),(R Z5213 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6362 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R (R Z7429 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4740,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1847 100),Z5628,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2682,(R (R Z6687 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z244,Z3756,Z7648,Z244⟩,⟨(R u86 Z1052 86),Z4885,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),Z5855,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z4044,(R Z7821 u104 104),Z455⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5064 u78 78) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3119,(R (R Z7077 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),Z4363,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,Z5256,Z1470,Z1470⟩,⟨(R (R Z2501 u104 104) u108 108),Z6442,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7246 u82 82) u94 94),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7508 u88 88),(R u65 Z116 65)⟩,⟨Z951,(R Z4766 u78 78),Z951,Z951⟩,⟨Z1892,Z5685,Z1892,Z1892⟩,⟨(R u113 Z2732 113),(R Z6734 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3810,(R (R Z7680 u44 44) u108 108),(R u15 Z318 15)⟩,⟨Z1132,Z4925,Z1132,Z1132⟩,⟨Z2083,(R Z5974 u88 88),Z2083,Z2083⟩,⟨(R u90 Z2995 90),(R Z6925 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z501 90),Z4106,(R (R Z7845 u44 44) u108 108),(R u90 Z501 90)⟩,⟨Z1376,(R Z5116 u78 78),Z1376,Z1376⟩,⟨Z2300,(R (R Z6190 u82 82) u94 94),Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7133,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,Z4508,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5294,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R (R Z7277 u82 82) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3661,(R Z7528 u88 88),(R Z167 u36 36)⟩,⟨Z976,Z4806,Z976,Z976⟩,⟨Z1928,Z5734,Z1928,Z1928⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6776,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨Z366,Z3863,(R (R Z7743 u44 44) u108 108),Z366⟩,⟨(R u56 Z1189 56),(R Z4982 u102 102),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2131,Z6022,Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R Z6975 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4156 u78 78) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,(R (R Z5160 u78 78) u102 102),Z1411,Z1411⟩,⟨Z2348,(R Z6230 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4545,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z5447,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2549 49),(R Z6602 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R (R (R Z7348 u44 44) u94 94) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4594 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5457,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6615,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3672,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u100 Z176 100)⟩,⟨Z981,(R Z4829 u102 102),Z981,Z981⟩,⟨Z1933,Z5745,Z1933,Z1933⟩,⟨(R u127 Z2847 127),(R Z6796 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z376,Z3880,(R Z7752 u104 104),Z376⟩,⟨(R u56 Z1200 56),Z5000,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2141,(R Z6034 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3049 127),(R Z6994 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,(R Z4184 u78 78),Z565,Z565⟩,⟨(R u90 Z1422 90),(R Z5170 u78 78),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2355,(R Z6294 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R (R Z7388 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z4680,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1787 u36 36),Z5495,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,(R (R Z7592 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4868 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1950,Z5819,Z1950,Z1950⟩,⟨(R u56 Z2884 56),(R Z6841 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u1 Z423 1),Z4004,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u1 Z423 1)⟩,⟨(R u90 Z1271 90),Z5034,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2170,Z6090,Z2170,Z2170⟩,⟨(R Z3094 u44 44),(R (R Z7028 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z613 u108 108),Z4248,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1438,Z5220,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R Z7489 u88 88),(R u65 Z65 65)⟩,⟨(R Z887 u22 22),Z4747,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5654 u102 102),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2693 100),Z6703,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z270 u22 22),Z3762,(R Z7660 u104 104),(R Z270 u22 22)⟩,⟨Z1063,Z4899,Z1063,Z1063⟩,⟨Z2032,Z5919,Z2032,Z2032⟩,⟨Z2961,(R Z6894 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z470,Z4062,(R Z7828 u104 104),Z470⟩,⟨Z1345,(R Z5069 u78 78),Z1345,Z1345⟩,⟨(R Z2211 u44 44),(R (R Z6152 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3124,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z669 u78 78),Z4454,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1495 u94 94),Z5263,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2510 49),Z6486,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z7255 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R (R (R Z7515 u88 88) u94 94) u104 104),(R u65 Z128 65)⟩,⟨Z964,(R Z4775 u102 102),Z964,Z964⟩,⟨Z1911,(R Z5717 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R Z6748 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u79 Z335 79)⟩,⟨Z1153,Z4935,Z1153,Z1153⟩,⟨Z2110,Z5994,Z2110,Z2110⟩,⟨(R u126 Z3003 126),(R Z6951 u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4123 u78 78),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1389,(R Z5134 u78 78),Z1389,Z1389⟩,⟨Z2319,(R Z6203 u82 82),Z2319,Z2319⟩,⟨(R u126 Z3211 126),(R (R Z7147 u44 44) u108 108),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z728 15),Z4524,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z5303,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6563,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R (R Z7357 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4608 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1712,(R Z5473 u102 102),Z1712,Z1712⟩,⟨(R Z2593 u82 82),(R (R (R Z6634 u44 44) u104 104) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u100 Z180 100),Z3686,(R (R Z7546 u88 88) u104 104),(R u100 Z180 100)⟩,⟨Z985,Z4838,Z985,Z985⟩,⟨Z1937,(R Z5791 u102 102),Z1937,Z1937⟩,⟨(R Z2855 u120 120),(R Z6803 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z380,Z3884,Z7756,Z380⟩,⟨Z1235,Z5006,Z1235,Z1235⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨(R u127 Z3057 127),(R Z7002 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z586,Z4206,Z586,Z586⟩,⟨Z1426,(R Z5179 u78 78),Z1426,Z1426⟩,⟨Z2363,(R (R Z6330 u44 44) u108 108),Z2363,Z2363⟩,⟨(R u63 Z3247 63),(R Z7185 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,(R Z7399 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4714,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1797 100),(R Z5599 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u56 Z2652 56),(R (R Z6678 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R Z7637 u94 94),(R u65 Z226 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4872 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1998,Z5830,Z1998,Z1998⟩,⟨(R u49 Z2921 49),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4020,(R Z7801 u104 104),(R u65 Z440 65)⟩,⟨Z1287,Z5043,Z1287,Z1287⟩,⟨Z2180,Z6110,Z2180,Z2180⟩,⟨Z3099,(R (R Z7039 u82 82) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z617 u108 108),(R Z4334 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6395 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3595,(R (R Z7501 u88 88) u94 94),(R Z87 u82 82)⟩,⟨Z922,(R Z4755 u78 78),Z922,Z922⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5672 u102 102),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u49 Z2706 49),(R Z6714 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3767,(R Z7667 u104 104),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z4910 u78 78),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨(R (R Z2987 u26 26) u62 62),(R (R Z6906 u82 82) u94 94),(R (R Z2987 u26 26) u62 62),(R (R Z2987 u26 26) u62 62)⟩⟩,⟨⟨(R Z483 u26 26),Z4079,(R (R Z7834 u44 44) u108 108),(R Z483 u26 26)⟩,⟨Z1362,(R Z5091 u78 78),Z1362,Z1362⟩,⟨Z2230,Z6162,Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z7115,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z4477 u102 102),Z688,Z688⟩,⟨(R (R (R Z1522 u22 22) u26 26) u62 62),(R Z5278 u102 102),(R (R (R Z1522 u22 22) u26 26) u62 62),(R (R (R Z1522 u22 22) u26 26) u62 62)⟩,⟨(R u113 Z2525 113),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z147,Z3641,(R (R Z7520 u88 88) u94 94),Z147⟩,⟨Z969,Z4780,Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z5721 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u56 Z2756 56),(R Z6754 u82 82),(R u56 Z2756 56),(R u56 Z2756 56)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R (R (R Z7723 u44 44) u94 94) u108 108),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),(R Z4957 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,Z6007,Z2116,Z2116⟩,⟨(R u90 Z3007 90),(R Z6955 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4142 u78 78),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1394,(R Z5141 u78 78),Z1394,Z1394⟩,⟨Z2338,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2338,Z2338⟩,⟨(R u126 Z3220 126),(R Z7156 u104 104),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u15 Z734 15),Z4530,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1630,Z5432,Z1630,Z1630⟩,⟨(R u49 Z2542 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7307 u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z7370 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4634,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1737,(R Z5477 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2610 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z184,Z3691,(R (R Z7550 u88 88) u104 104),Z184⟩,⟨Z989,Z4847,Z989,Z989⟩,⟨Z1941,(R Z5797 u102 102),Z1941,Z1941⟩,⟨(R u56 Z2872 56),(R (R Z6824 u44 44) u108 108),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3978 u78 78),(R (R Z7761 u44 44) u108 108),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),(R Z5021 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2155,Z6066,Z2155,Z2155⟩,⟨Z3068,Z7014,Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),(R Z4218 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1430,Z5209,Z1430,Z1430⟩,⟨(R u126 Z2377 126),(R Z6350 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3251 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4736,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1801 100),(R Z5618 u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u56 Z2665 56),(R (R Z6683 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3738,Z7644,(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),Z4879,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,Z5843,Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z6868 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4034,(R (R Z7809 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R u90 Z1330 90),(R Z5060 u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2184 u108 108),Z6130,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3112,(R Z7061 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),Z4355,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,(R Z5249 u102 102),Z1464,Z1464⟩,⟨(R Z2477 u44 44),Z6418,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R (R Z7505 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z948,(R Z4761 u78 78),Z948,Z948⟩,⟨Z1875,(R Z5676 u102 102),Z1875,Z1875⟩,⟨(R u49 Z2719 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R (R Z7673 u44 44) u108 108),(R u15 Z308 15)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z4919 u78 78),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R u56 Z2046 56),(R Z5963 u82 82),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2991 u26 26) u62 62),(R Z6913 u82 82),(R (R Z2991 u26 26) u62 62),(R (R Z2991 u26 26) u62 62)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4087 u102 102),Z7841,(R u90 Z495 90)⟩,⟨Z1369,(R Z5098 u78 78),Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R (R Z6179 u82 82) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7130 u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z692,Z4484,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5288,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R (R Z7274 u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3647,(R Z7525 u88 88),(R Z164 u36 36)⟩,⟨Z973,Z4802,Z973,Z973⟩,⟨Z1925,Z5728,Z1925,Z1925⟩,⟨(R u126 (R u86 Z2797 86) 126),(R Z6763 u82 82),(R u126 (R u86 Z2797 86) 126),(R u126 (R u86 Z2797 86) 126)⟩⟩,⟨⟨Z356,Z3858,(R Z7730 u94 94),Z356⟩,⟨Z1181,Z4962,Z1181,Z1181⟩,⟨Z2125,Z6014,Z2125,Z2125⟩,⟨Z3018,Z6972,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4153 u78 78) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1402,(R (R Z5157 u78 78) u102 102),Z1402,Z1402⟩,⟨Z2344,(R Z6223 u82 82),Z2344,Z2344⟩,⟨(R u126 (R Z3227 u94 94) 126),Z7160,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u79 Z742 79),Z4538,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5441,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2546 49),Z6591,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z7311 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7381 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4668,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z6663,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z188,Z3706,(R (R (R Z7558 u44 44) u88 88) u108 108),Z188⟩,⟨Z1005,Z4853,Z1005,Z1005⟩,⟨Z1945,(R Z5803 u102 102),Z1945,Z1945⟩,⟨(R u56 Z2880 56),(R (R Z6832 u94 94) u104 104),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z406,Z3990,Z7765,Z406⟩,⟨(R u90 Z1264 90),(R Z5025 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2162 u44 44),(R (R Z6082 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3082,(R Z7020 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z602,Z4230,Z602,Z602⟩,⟨(R u90 Z1434 90),Z5214,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2401,(R Z6370 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R (R Z7448 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4742 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1848 100),Z5636,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2683 100),(R (R Z6688 u44 44) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z247,Z3758,Z7650,Z247⟩,⟨(R u86 Z1053 86),Z4887,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),Z5858,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4052 u78 78),(R (R (R Z7823 u44 44) u104 104) u108 108),Z459⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5065 u78 78),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2188 u108 108),Z6139,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7083 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4426,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,(R Z5259 u102 102),Z1471,Z1471⟩,⟨(R (R Z2502 u104 104) u108 108),Z6454,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7249 u82 82),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7509 u88 88),(R u65 Z117 65)⟩,⟨Z952,Z4769,Z952,Z952⟩,⟨Z1893,Z5689,Z1893,Z1893⟩,⟨(R u113 Z2733 113),(R Z6737 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R (R Z7681 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1135,Z4926,Z1135,Z1135⟩,⟨Z2084,Z5978,Z2084,Z2084⟩,⟨(R u126 Z2997 126),Z6929,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u90 Z505 90),Z4114,(R (R Z7846 u44 44) u108 108),(R u90 Z505 90)⟩,⟨Z1377,(R (R Z5118 u78 78) u102 102),Z1377,Z1377⟩,⟨Z2301,(R Z6194 u82 82),Z2301,Z2301⟩,⟨(R u127 Z3165 127),Z7134,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R Z4517 u102 102),Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5296,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6555,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z172,Z3663,(R Z7529 u88 88),Z172⟩,⟨Z977,Z4807,Z977,Z977⟩,⟨Z1929,Z5736,Z1929,Z1929⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6779 u88 88),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨Z369,Z3864,Z7746,Z369⟩,⟨Z1190,Z4984,Z1190,Z1190⟩,⟨Z2133,Z6023,Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4160 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R (R Z5161 u78 78) u102 102),Z1412,Z1412⟩,⟨Z2349,Z6247,Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4546,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5450,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6607,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z7317 u88 88),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36489 ok36489)
