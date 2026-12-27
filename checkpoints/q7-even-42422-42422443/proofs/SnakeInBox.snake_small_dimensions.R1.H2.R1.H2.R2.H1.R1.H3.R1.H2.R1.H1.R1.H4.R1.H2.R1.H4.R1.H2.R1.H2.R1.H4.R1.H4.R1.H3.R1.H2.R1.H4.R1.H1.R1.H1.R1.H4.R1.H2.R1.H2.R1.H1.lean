import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s35476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 97863783038988) (lf 57349)) (node (lf 188431) (lf 9297978747454954586128) (lf 188431) (lf 188431)) (node (lf 15369609413) (lf 131954818023464) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860044900) (lf 122606686879756) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 110510650499205) (lf 3211591) (lf 7231970434992514236436) (lf 110510650499205)) (node (lf 1333122668064743432) (lf 1116976278524985368) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1071978770998051014) (lf 1080983764853276716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 846774592856358962) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 3482023) (lf 7453331375972059414570) (lf 3422724115)) (node (lf 64325255864341) (lf 8855401009271242670104) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843401) (lf 1080976072969682998) (lf 1843401) (lf 1843401)) (node (lf 16577880247) (lf 1044946171204460618) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345582600) (lf 900803498021683216) (lf 990893080339775544) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 8265069172313467502620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1008926176989413466) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 801715507710803976) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1204363) (lf 3473695) (lf 103361341259788) (lf 1204363)) (node (lf 2214830105) (lf 927853683088670736) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 1008926169741606952) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664621465800) (lf 14966161420) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5033385995) (lf 3162451) (lf 990873289130475540) (lf 5033385995)) (node (lf 59927477723179) (lf 918829991696121880) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 927853685101936686) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 1004413779926663224) (lf 8255348851) (lf 8255348851))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 1098971775352274986) (lf 7748434236364146507923)) (node (lf 16443154581) (lf 109961632088092) (lf 16443154581) (lf 16443154581)) (node (lf 50033349713947) (lf 1135019268766662714) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130793) (lf 120953527591004) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107144219) (lf 918820095554453520) (lf 909830486070214716) (lf 6107144219)) (node (lf 33539064504365) (lf 102258474057768) (lf 33539064504365) (lf 33539064504365)) (node (lf 843843) (lf 9150666037728258162766) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 846751503984590856) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 6272640663966070390804) (lf 1543577607)) (node (lf 352291) (lf 9298140877041540218896) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 1116991671687872556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 81371108990996) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3244381) (lf 8560118003799113007142) (lf 9887652997285959254020)) (node (lf 16040452267) (lf 900819991233216536) (lf 16040452267) (lf 16040452267)) (node (lf 14832787605) (lf 1117002670831239220) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867123) (lf 1044938474622804028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537345173) (lf 1008885487810928656) (lf 8560172053591711318066) (lf 10537345173)) (node (lf 828762948696850582) (lf 1116978477548273692) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956382669815962) (lf 123158994157664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 882780298318807048) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025429) (lf 1116971880478474256) (lf 990899677409542212) (lf 33537051025429)) (node (lf 103916399665309) (lf 1135002771930857512) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258181) (lf 9298276029010826690656) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 801722100888010764) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 6789203541226405904404) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 8264843990133075312664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 123158724870188) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211047) (lf 122606687453222) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3178857) (lf 7453286339975785627690) (lf 13892968591)) (node (lf 102816619602099) (lf 1008916277895102488) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248672326) (lf 8855446060660679245876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549861) (lf 107759387836479) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 136347495456812) (lf 8117414170323392626744) (lf 14429642899)) (node (lf 12416639157) (lf 9297996768450533867548) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766861) (lf 1135026966287581274) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329366077) (lf 6789149491433807593480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186389) (lf 8264925050528321617936) (lf 103914386186389) (lf 103914386186389)) (node (lf 140750106329248) (lf 1008906378532012072) (lf 140750106329248) (lf 140750106329248)) (node (lf 7986798631) (lf 1004403881100640264) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 1098969576328445964) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3473689) (lf 891813885987192844) (lf 155655)) (node (lf 1319067) (lf 8043618164838932889616) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 123158993305640) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 103360468844556) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7379382255801213173892) (lf 3162443) (lf 9002857866071852417044) (lf 7379382255801213173892)) (node (lf 32438613270539) (lf 837753097467297816) (lf 32438613270539) (lf 32438613270539)) (node (lf 8781650092016033906830) (lf 1117024657037197356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1004413779524010034) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 3228021) (lf 9002857878166480322602) (lf 3422773267)) (node (lf 134702591025331) (lf 9298140881439586730008) (lf 134702591025331) (lf 134702591025331)) (node (lf 1646745) (lf 8265105215404137693238) (lf 1646745) (lf 1646745)) (node (lf 2039929) (lf 1099000918181838922) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 8043465042451602014224) (lf 1098979471933669432) (lf 12416393367)) (node (lf 138001394393267) (lf 8265105201110486532124) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1080987069562355808) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 7305739390291907379208) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 945863679390810124) (lf 1409359877)) (node (lf 6509830169) (lf 1080976070419546128) (lf 6509830169) (lf 6509830169)) (node (lf 13490512069) (lf 1080987063388209192) (lf 13490512069) (lf 13490512069)) (node (lf 8255283307) (lf 1004396185324437524) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 3293523) (lf 6789167522324991524902) (lf 11476885643)) (node (lf 1351139265865949226) (lf 9150368770466037219352) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12470512451469747699730) (lf 9150512897748741242926) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332403) (lf 101162318028856) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004497941) (lf 3441021) (lf 828760195219259442) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 1008892084880736284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 8855401027962940342330) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114361) (lf 127550597431391) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361555) (lf 8264843985735028801552) (lf 8560280145480326545468) (lf 10537361555)) (node (lf 68723570860077) (lf 117653515894824) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 8855419057754612645974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8117450172732132589576) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 7231871355800711905300) (lf 4764852231)) (node (lf 1867956) (lf 9150666003643397701648) (lf 1867956) (lf 1867956)) (node (lf 120410416455883) (lf 963870381587218476) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792478765) (lf 1099000914557960212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301739535) (lf 3375457) (lf 8560136018197622521894) (lf 5301739535)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810629) (lf 1008918478797406260) (lf 1810629) (lf 1810629)) (node (lf 112434676557187077582389300) (lf 122608163848252) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626117) (lf 112160655302684) (lf 9002902918560800620594) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 900818891990007836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 963883583377424462) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1044909887320064008) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537319477269) (lf 837748699420786704) (lf 1098987168515063878) (lf 33537319477269)) (node (lf 16980091037) (lf 112162266054696) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 122607895044152) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 891794094777597964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 3522875) (lf 8560090972305744085012) (lf 13745036271621)) (node (lf 127005875364007) (lf 83565836828696) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 113263388508204) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 1004406082405629994) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973581) (lf 3391851) (lf 9002812842170206535722) (lf 1140973581)) (node (lf 837769598330101906) (lf 927853683625541656) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16577650887) (lf 900822192269770806) (lf 16577650887) (lf 16577650887)) (node (lf 9298276040563618513076) (lf 1099000917779185732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7896026202252887867526) (lf 123158994116704) (lf 7305793459875714990136) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 1008916278163537948) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304989) (lf 1117024662405972080) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 6789167505832317108232) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 900818891184701456) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 109963645501480) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 882780300131205128) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 882798990016725004) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 1044936275599491084) (lf 286739)) (node (lf 1269911) (lf 9297996761853464100880) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 981897974504865832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 122608700391436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 900803498022609028) (lf 3293515) (lf 8560172037099036901396) (lf 900803498022609028)) (node (lf 102816082649227) (lf 1008889885857513496) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096273) (lf 900819992709611566) (lf 7584096273) (lf 7584096273)) (node (lf 7584194665) (lf 1044957721042681906) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403094675) (lf 3375481) (lf 882798992701292586) (lf 10403094675)) (node (lf 12148170901) (lf 9150666008041444212760) (lf 12148170901) (lf 12148170901)) (node (lf 16711753881) (lf 9150666024534118629430) (lf 16711753881) (lf 16711753881)) (node (lf 70926621122617) (lf 1044957723190165586) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 101715631349897) (lf 9297843639466133225488) (lf 8117450201319434911804) (lf 101715631349897)) (node (lf 138001260109995) (lf 9150593952646429409308) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 1135039061183922288) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 828737105475076104) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 1098986069003108364) (lf 4630683653)) (node (lf 1319069) (lf 8043708236831480463376) (lf 1319069) (lf 1319069)) (node (lf 13490512009) (lf 1135039055815114792) (lf 13490512009) (lf 13490512009)) (node (lf 7449960491) (lf 846758100181942292) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944059559947) (lf 3424599) (lf 8560054953404329705510) (lf 15944059559947)) (node (lf 61026049810447) (lf 918833290231054360) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698569875) (lf 900819993112264756) (lf 14698569875) (lf 14698569875)) (node (lf 16443662547) (lf 882808887433527356) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931263069331474) (lf 3359103) (lf 7748479285549995622450) (lf 10182836931263069331474)) (node (lf 101717107957927) (lf 783712100156801052) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 9150593969139103825978) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 134148204101727) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 79167790317584) (lf 1098981670956924988) (lf 12550627475)) (node (lf 68723570810909) (lf 138546786959400) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 9150666042126304673878) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 9002956938666584981512) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3227955) (lf 6567806583544469602324) (lf 9597689991)) (node (lf 1368103) (lf 702645107706527768) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1135007169977434156) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 1004406082137194534) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301985295) (lf 3490145) (lf 882796793678037030) (lf 5301985295)) (node (lf 1974417) (lf 900822190256504856) (lf 1974417) (lf 1974417)) (node (lf 1613973) (lf 7896134304032744914996) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250566708) (lf 909834883244310596) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1237015) (lf 2953117731) (lf 8560280139982768406578) (lf 1237015)) (node (lf 66524279136309) (lf 9150395794262824747036) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846287716380) (lf 1117005970708299854) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846119099) (lf 6789068426640514777096) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 963849490866208784) (lf 1099005860212736104) (lf 33537050976269)) (node (lf 516151) (lf 1080962874132037672) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 122609640030271) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 1098959680723648524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 7231952420594004721684) (lf 9740061023700435124228)) (node (lf 126456052375686) (lf 837753097467265048) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302181903) (lf 131955086458924) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 1004418177033715754) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 3309933) (lf 7453313361573549899818) (lf 2214731789)) (node (lf 1482805) (lf 1117004867975446552) (lf 1482805) (lf 1482805)) (node (lf 1843415) (lf 112163609296950) (lf 1843415) (lf 1843415)) (node (lf 8121147447) (lf 1004423676470984774) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301641) (lf 1008923977362178134) (lf 882806689282687032) (lf 31337759301641)) (node (lf 1116994424628740248) (lf 927853683893977116) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832738461) (lf 981897982155374670) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719037) (lf 8560054936911655288840) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282853224602) (lf 8043591143241168617488) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1728707) (lf 1008908577555300392) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004418174752014344) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 1098971775351734284) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 891816085010481164) (lf 1204357)) (node (lf 1826967) (lf 1008916277358231568) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 1135020364117164072) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150666052579048063176) (lf 120952453586956) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885787659) (lf 3244369) (lf 891794097328144404) (lf 2885787659)) (node (lf 128654538793098) (lf 6641611576436974796824) (lf 128654538793098) (lf 128654538793098)) (node (lf 1513271053890732048) (lf 9150422825756193669166) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 17248952553) (lf 1004406083345154104) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 3473785) (lf 909820590465564714) (lf 14161207443)) (node (lf 16443187381) (lf 783712100156768284) (lf 16443187381) (lf 16443187381)) (node (lf 67626206978131) (lf 1080973874214862906) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259515448) (lf 1099000918718709842) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6789122479188201341064) (lf 6641530507245635469328) (lf 8560181066288524214332) (lf 6789122479188201341064)) (node (lf 1126003273486450842) (lf 9298275991627431346204) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876645) (lf 8855401038958056620110) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 7453331357280361742344) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1220741) (lf 3244331) (lf 1044956066809085964) (lf 1220741)) (node (lf 1319057) (lf 8265105194513416765456) (lf 1319057) (lf 1319057)) (node (lf 1044945627757707400) (lf 1080959575597105196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261412394) (lf 1004413777510744084) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 801732000385220646) (lf 80999653353768227677749252)) (node (lf 11142328850567594852366) (lf 8855247886883911794712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2007251) (lf 112163609280564) (lf 2007251) (lf 2007251)) (node (lf 16846315731) (lf 945859282216828988) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516071190675) (lf 3506559) (lf 9002857882564526833714) (lf 99516071190675)) (node (lf 135802102669479) (lf 963856087935975452) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 9298276008120105762874) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 765686706262343688) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 927820693310341136) (lf 891820485607211076) (lf 14698373275)) (node (lf 95509714816837451367415836) (lf 927837185984806952) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1089999768121016514) (lf 9298239996915272777818) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050849) (lf 9003056017858387312648) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 7453250299084138692628) (lf 11208351879)) (node (lf 56628540153895) (lf 6862891440528599253016) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 1116994970222805036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788191944845590572) (lf 1004413778718703654) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222795) (lf 3195235) (lf 1098969576329019430) (lf 11745222795)) (node (lf 63225878454323) (lf 8855274908481676066840) (lf 63225878454323) (lf 63225878454323)) (node (lf 1098999269451923604) (lf 8265105214304626065460) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662517) (lf 990899676537126980) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838659591) (lf 13690568739) (lf 1098976173398786098) (lf 5838659591)) (node (lf 31339638497305) (lf 9150404801462079504412) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890977949) (lf 1080981571735781462) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084797) (lf 8559955857719852957704) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85835946946058649289785356) (lf 1116971880478507024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 109963377033256) (lf 2105533) (lf 2105533)) (node (lf 7047274535) (lf 1004393985495842824) (lf 7047274535) (lf 7047274535)) (node (lf 3408135) (lf 846767993437601804) (lf 3408135) (lf 3408135)))) (node (node (node (lf 84122371432583) (lf 3260741) (lf 8117396136133673811988) (lf 84122371432583)) (node (lf 57727112241161) (lf 963853888912687128) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 1080977167783411756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 122606955888682) (lf 16175194287) (lf 16175194287))) (node (node (lf 87970662170760) (lf 3375473) (lf 828755797172748330) (lf 87970662170760)) (node (lf 64325524299827) (lf 8855364980474223640600) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101255881) (lf 1135017069474971702) (lf 15101255881) (lf 15101255881)) (node (lf 7986667575) (lf 1098987168514957382) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330320810210796666888) (lf 6420151563962208682000) (lf 8560199078488010473528) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 1080976071224852508) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1135020369486250062) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 6936777487219280986120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 516129) (lf 9297969740255699828752) (lf 516129) (lf 516129)) (node (lf 1459221259480481796) (lf 13691846696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243881) (lf 122604674187272) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195157) (lf 891810587452260364) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 1098976173398310924) (lf 90117)) (node (lf 778263) (lf 918836588229115920) (lf 778263) (lf 778263)) (node (lf 13758931077) (lf 136352864600104) (lf 13758931077) (lf 13758931077)) (node (lf 13282160193960349040680) (lf 97860763140108) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110511187370117) (lf 3227975) (lf 7453331363877431509012) (lf 110511187370117)) (node (lf 1400875) (lf 1134990677302902808) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1080987063388209196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 1004406082942500914) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 3506545) (lf 8117414162626811232298) (lf 5570207763)) (node (lf 64325524299797) (lf 8265123213309972791320) (lf 64325524299797) (lf 64325524299797)) (node (lf 2040033) (lf 1117004869988712502) (lf 2040033) (lf 2040033)) (node (lf 16577781943) (lf 1044957722653294666) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 918817896531165200) (lf 9003002001051137835064) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 8855364982673246896156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 1080983771027472474) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 9002812823478508863496) (lf 1056887) (lf 1056887)))) (node (node (node (lf 873778601320824964) (lf 3490079) (lf 1098981670956531724) (lf 873778601320824964)) (node (lf 2214830097) (lf 963882480107700240) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 1080983764853276712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621449416) (lf 134148203995148) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5033517067) (lf 3195219) (lf 1044916484659019796) (lf 5033517067)) (node (lf 59926403964941) (lf 8043564126041450856472) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026183699) (lf 1008918478394753070) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 1004418177973239864) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 3375485) (lf 6936804531906789441586) (lf 1220629)) (node (lf 9002857885867424759956) (lf 112160655343644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357961290) (lf 8855364999165921312826) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 122610311331932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127819) (lf 7600761199080276983824) (lf 9002920938456868274236) (lf 6107127819)) (node (lf 33539064504349) (lf 13422133288) (lf 33539064504349) (lf 33539064504349)) (node (lf 843811) (lf 9298239990318203011150) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 9002857859474782650376) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 6567788569145960087572) (lf 2617319431)) (node (lf 417827) (lf 8855446040869469945872) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 109963377033260) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 122605479493652) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3277149) (lf 828753598149492774) (lf 9887652997286160605188)) (node (lf 11745419407) (lf 918834389742698520) (lf 11745419407) (lf 11745419407)) (node (lf 16443400389) (lf 1135017069340753972) (lf 16443400389) (lf 16443400389)) (node (lf 68727597867109) (lf 1044957721713770556) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99516071190661) (lf 83565836787736) (lf 882803390747803698) (lf 99516071190661)) (node (lf 1107986675685277862) (lf 918829991964557340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810525) (lf 131955087179888) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 909801896485683208) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 1134986279256391696) (lf 1044942872938086468) (lf 51129237069845)) (node (lf 139100906021021) (lf 819754091852234792) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117)) (node (lf 2105585) (lf 828743699054886924) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1122313) (lf 3440955) (lf 6936777493816350752788) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 8855139800492854706200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758972100) (lf 131954818023468) (lf 13758972100) (lf 13758972100)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 7748434245155675324458) (lf 7600842263877932630150)) (node (lf 100617462112403) (lf 1080973871933161496) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672278) (lf 9150593965840568942644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 107759388057668) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 1116991671687872547) (lf 8560136028093227171896) (lf 12282159239)) (node (lf 101717107974297) (lf 112163609083932) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733389981) (lf 1080987069293920352) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727329235005) (lf 6936723444023752441864) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 8855220860888101011472) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 1080963973643681832) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 846751500964691976) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 801734195516096524) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286727) (lf 3490073) (lf 909828284765110284) (lf 286727)) (node (lf 1319063) (lf 8264979093723850162192) (lf 1319063) (lf 1319063)) (node (lf 56630687883271) (lf 131955086458920) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803303) (lf 122608163454988) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900799099506311300) (lf 3195211) (lf 7305793440084505690132) (lf 900799099506311300)) (node (lf 58827831877675) (lf 109961363685400) (lf 58827831877675) (lf 58827831877675)) (node (lf 7584096335) (lf 1135039055815114796) (lf 7584096335) (lf 7584096335)) (node (lf 7584211053) (lf 1004418177570586674) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570256915) (lf 3277173) (lf 7305793452179133595690) (lf 5570256915)) (node (lf 12685058227) (lf 8855446045267516456984) (lf 12685058227) (lf 12685058227)) (node (lf 2039961) (lf 8855401025763917086774) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 990907373118521426) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805780629) (lf 8264825971336519286800) (lf 7305793462074738245692) (lf 10805780629)) (node (lf 103916399583387) (lf 8855401011470265925660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 1117015866581385312) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 7453313342881852227592) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 990899676335603724) (lf 4630585349)) (node (lf 6509830161) (lf 1117004867438575632) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147973) (lf 1117015860944044072) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 1004400583371014164) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3342675) (lf 6936741474914936373286) (lf 13624369291)) (node (lf 1351139265865949196) (lf 6715425574329711493144) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12470512453668770955282) (lf 8265105211006091182126) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 122607895412792) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004465157) (lf 3473789) (lf 9002839868166017318962) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 1080949679992406044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 8855419042361449857082) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018089) (lf 127558314983528) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361547) (lf 8855139796094808195088) (lf 990895279363031100) (lf 10537361547)) (node (lf 68723570860061) (lf 123151745122344) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 8855446079352376918102) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 8560172030501967134728) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 8560036929110215540756) (lf 4764917767)) (node (lf 1867908) (lf 9298239956233342550032) (lf 1867908) (lf 1867908)) (node (lf 129206509478091) (lf 1008906378532012076) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930661) (lf 1004396186532397094) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723147) (lf 3408225) (lf 846767996659007526) (lf 5301723147)) (node (lf 1071952929991475342) (lf 8855256894083166552088) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2007261) (lf 1080976072835465268) (lf 2007261) (lf 2007261)) (node (lf 13724936103172250681396) (lf 1099000917242314812) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312389) (lf 112160655564828) (lf 9002920932959310135346) (lf 10537312389)) (node (lf 1515577) (lf 918833290499489820) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 981897981886939214) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 74774038544392) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521685) (lf 109960826814480) (lf 1098989367538319434) (lf 51129505521685)) (node (lf 139100905971869) (lf 927840484519739432) (lf 139100905971869) (lf 139100905971869)) (node (lf 1908965) (lf 122608163479612) (lf 1908965) (lf 1908965)) (node (lf 3195139) (lf 909808493555515404) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 801722104780570644) (lf 22541666230281)) (node (lf 100067236438150) (lf 783709901133512728) (lf 100067236438150) (lf 100067236438150)) (node (lf 5302214727) (lf 117661435084844) (lf 5302214727) (lf 5302214727)) (node (lf 7449927759) (lf 882798991828877354) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973577) (lf 3178861) (lf 6936804527508742930474) (lf 1140973577)) (node (lf 1089971177462849682) (lf 981896879154085912) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430036119) (lf 918836590779252790) (lf 14430036119) (lf 14430036119)) (node (lf 2023543) (lf 1004413780866187334) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 136353133035587) (lf 7453367412465659838520) (lf 1253401)) (node (lf 12416622745) (lf 1080973872201596956) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 1135039060915486832) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672121417788) (lf 6936741458422261956616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 846764701413228692) (lf 918833289694183440) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1614019) (lf 112162668757032) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1004410478170505224) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 909820588183601164) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 101162317971468) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 112163608985616) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1008919572671741992) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388489) (lf 122608834625548) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1138699) (lf 3490127) (lf 882786898073387028) (lf 1138699)) (node (lf 129205167055019) (lf 1080947480969183256) (lf 129205167055019) (lf 129205167055019)) (node (lf 184725470445646) (lf 918834391219093550) (lf 184725470445646) (lf 184725470445646)) (node (lf 8657969261) (lf 97863783145522) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013707411) (lf 3408249) (lf 9002893906963499352106) (lf 12013707411)) (node (lf 16443154611) (lf 9298239960631389061144) (lf 16443154611) (lf 16443154611)) (node (lf 1117015867253129368) (lf 9298276005921082507318) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 66528306077753) (lf 115455969452114) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805780617) (lf 702640709391581200) (lf 8560172059089269456956) (lf 10805780617)) (node (lf 138001260109979) (lf 9298167905236374257692) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 1135043459230433400) (lf 17248821469) (lf 17248821469)) (node (lf 2105595) (lf 9002839845076273135624) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000343173) (lf 3506473) (lf 1098987168514752524) (lf 10000343173)) (node (lf 15100813469) (lf 8855364976076177129488) (lf 15100813469) (lf 15100813469)) (node (lf 15638012101) (lf 1135043453861691432) (lf 15638012101) (lf 15638012101)) (node (lf 8255266891) (lf 1004406080929234964) (lf 8255266891) (lf 8255266891))) (node (node (lf 24740152582155) (lf 3490135) (lf 765703203366191142) (lf 24740152582155)) (node (lf 61026049777679) (lf 7600869289869380583448) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 918834391621746740) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 1004410481660166204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 8117414167024857743410) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 109961632120860) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 9298167921729048674362) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 134155384815724) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 819734300642836496) (lf 7453376426261984362564) (lf 14698111123)) (node (lf 68723570745373) (lf 810743593928343592) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 8855446081551400173658) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 990866692060708872) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 6789167512429386874900) (lf 10134560903)) (node (lf 30239724216359) (lf 6420169582758764707864) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 109963645501484) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630956) (lf 882796792805621798) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956875) (lf 3514795) (lf 9002893904764476096550) (lf 9731956875)) (node (lf 16107552912) (lf 918836588765986840) (lf 16107552912) (lf 16107552912)) (node (lf 2007189) (lf 8265069185507607035956) (lf 2007189) (lf 2007189)) (node (lf 16712114419) (lf 1004413780731969604) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 4496654376) (lf 990889781804892210) (lf 3691192343)) (node (lf 31339772715033) (lf 900819991501651996) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567320846489067548) (lf 1135020369217814606) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9298289549712696230074) (lf 6936642379230459625480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 981863889644126224) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 1116991671687872552) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 127558314950719) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 765703198936973324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 7305739396888977145876) (lf 9740061028098481635332)) (node (lf 1035927981531652230) (lf 109961363652632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61028197556295) (lf 136353133035564) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1004423674591936554) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 7748461266753439596586) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 1135019266484961304) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761481) (lf 1008916279908368438) (lf 1761481) (lf 1761481)) (node (lf 7986896983) (lf 1044957722384859206) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143619751945) (lf 5756068777307456864272) (lf 9002893914660080746552) (lf 18143619751945)) (node (lf 1531963) (lf 963882480913006620) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 1008919579919646798) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 765686710691774472) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873428) (lf 8264952072126085890064) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 1080966172666970152) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1004423672310235144) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 828760191729549324) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 945859281344233484) (lf 1597573)) (node (lf 1826959) (lf 1080973871396290576) (lf 1826959) (lf 1826959)) (node (lf 127008023060679) (lf 1008923970718318632) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465828) (lf 122610311200780) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3260753) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 128655344099466) (lf 6715398552731947221016) (lf 128655344099466) (lf 128655344099466)) (node (lf 184725470445584) (lf 112163609231406) (lf 184725470445584) (lf 184725470445584)) (node (lf 140753663541480) (lf 882806688410271800) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 3506553) (lf 9002920928561263624234) (lf 12013756563)) (node (lf 134702591025301) (lf 810733698323644444) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278171) (lf 1135017069743407162) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466164280) (lf 1044956066809110620) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 6715317483540607893520) (lf 891816087560699964) (lf 1269787)) (node (lf 1126003273486385306) (lf 95660598984744) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942181) (lf 8265123242996786741326) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 7748479262460251439112) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1613957) (lf 3309867) (lf 127550597431308) (lf 1613957)) (node (lf 15100813457) (lf 8855401004873196158992) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 819754091852234796) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1004418175557320724) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3440987) (lf 9002812839971183280166) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 9150395792063801491480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728661) (lf 927851486481334324) (lf 1728661) (lf 1728661)) (node (lf 16846315699) (lf 1004418178241675324) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876947) (lf 3539327) (lf 7453367409167124955186) (lf 10268876947)) (node (lf 100617327796375) (lf 981870486713892892) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 113263389507662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 801715503818178568) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 981863889644093456) (lf 909834884116725828) (lf 8043618171440365453450)) (node (lf 12685107381) (lf 1008901980485435432) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 9298276025712291807322) (lf 1876069) (lf 1876069)) (node (lf 2105597) (lf 1098953083654602760) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 8560054943508725055508) (lf 13355835527)) (node (lf 56628003266567) (lf 900805697581842456) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058124478159274122) (lf 13691846700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 1004418176765280294) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706443) (lf 3260771) (lf 6789203553321033809962) (lf 13892706443)) (node (lf 92487031319406406334308386) (lf 9150422813661565763608) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 8855401024664405458996) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 1004423676336767044) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838921751) (lf 13690757164) (lf 7231970454783723536440) (lf 5838921751)) (node (lf 66524279119913) (lf 900822190524940316) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853197) (lf 1135024767264325718) (lf 14832853197) (lf 14832853197)) (node (lf 70926889558125) (lf 666607518889443336) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 1134986279256424464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 112162400288808) (lf 1515681) (lf 1515681)) (node (lf 7449927751) (lf 1004396184519131144) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 882796790993436684) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110510650499207) (lf 3293509) (lf 8560117993903508357140) (lf 110510650499207)) (node (lf 57728185999369) (lf 981868287690604568) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 1117005965339246636) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 1099000916034355242) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3408241) (lf 9002839863767970807850) (lf 1204243)) (node (lf 64324987412501) (lf 9150512885654113337368) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950551) (lf 927853685638807606) (lf 16711950551) (lf 16711950551)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598996) (lf 6641512492847125954576) (lf 909828287046959160) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 1117004868243882012) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 981902380201885782) (lf 794719) (lf 794719)) (node (lf 1153060609606779068) (lf 7231925392399170682888) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778273) (lf 6863008529720864587792) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 113263120072744) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 1098953083654496264) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227925) (lf 945853783786012684) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 846777889042399244) (lf 155653)) (node (lf 516111) (lf 7600896307069098344464) (lf 516111) (lf 516111)) (node (lf 8412634141899923931268) (lf 138551887888424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757368004648) (lf 122607492284428) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 110511187435657) (lf 3293511) (lf 8560136008302017871892) (lf 110511187435657)) (node (lf 32438747504683) (lf 810731499300421656) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 1117015860944044076) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 1004410480989077554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422740499) (lf 3178869) (lf 8560136020396645777450) (lf 3422740499)) (node (lf 12416622771) (lf 8855419023669752184856) (lf 12416622771) (lf 12416622771)) (node (lf 1843353) (lf 1135019268498227254) (lf 1843353) (lf 1843353)) (node (lf 16577650871) (lf 111057922941002) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462601) (lf 7600743184681767469072) (lf 1044936275868319800) (lf 101715094462601)) (node (lf 103916399648939) (lf 9150512887853136592924) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1117012568046501978) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 6936804508817045258248) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1089541) (lf 3522847) (lf 891820483057057804) (lf 1089541)) (node (lf 6509830173) (lf 981896878617214992) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 1117012562409111592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 134155384815628) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3227987) (lf 9003056024455457079316) (lf 11476787339)) (node (lf 59927477723149) (lf 8264925054926368129048) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512453668972421186) (lf 1080976072432812078) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679219) (lf 1004423675531460664) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 3391869) (lf 7231952437086679138354) (lf 15944596496403)) (node (lf 1499191) (lf 927827290380107804) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 9150512904345811009594) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018101) (lf 1098999263142862940) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 7895909104260166680592) (lf 8560235109484052758588) (lf 6107389979)) (node (lf 68723570860085) (lf 13690568744) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 9298276019115222040654) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 7453367386077380771848) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 6789149498030877360148) (lf 4764803079)) (node (lf 15369412741) (lf 9150593946049359642640) (lf 15369412741) (lf 15369412741)) (node (lf 12175328513094792527882) (lf 112162400288812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498567338) (lf 1098959680724000788) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1171471) (lf 3293533) (lf 7231970444888118886438) (lf 1171471)) (node (lf 16040452263) (lf 7600878297068635340824) (lf 16040452263) (lf 16040452263)) (node (lf 14161584277) (lf 927853685504589876) (lf 14161584277) (lf 14161584277)) (node (lf 68727597867061) (lf 103361341284412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268876933) (lf 83567380365336) (lf 9002893911361545863218) (lf 10268876933)) (node (lf 1107986675685277846) (lf 8855220867485170778140) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057755) (lf 136353133691000) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 945830694041518088) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 810727101253910544) (lf 9003056050843736145988) (lf 33537051025421)) (node (lf 12685058205) (lf 837768490630152232) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 122605479125012) (lf 7315693637) (lf 7315693637)) (node (lf 2105569) (lf 846758097832804364) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13745036271623) (lf 3473723) (lf 7231925398996240449556) (lf 13745036271623)) (node (lf 88859811120685952352403462) (lf 9150287705672744402968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960038027460) (lf 136352864600108) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584210991) (lf 828755794152849450) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3228009) (lf 8560090984400371990570) (lf 1187857)) (node (lf 133602945179827) (lf 1117002668952191000) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248573974) (lf 9150666023434607001652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549813) (lf 122608700719172) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 1116991671687995444) (lf 846777892263657528) (lf 14429642887)) (node (lf 12416639129) (lf 927851484870721564) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 1117015866312949856) (lf 15101305037) (lf 15101305037)) (node (lf 68726792364093) (lf 747672312182259720) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730843) (lf 9297942718657935556624) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 1116992771199516712) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 846751503112175624) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 828755793682972684) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 945857082320945164) (lf 155659)) (node (lf 1319055) (lf 8855274904083629555728) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 136353133035560) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404873) (lf 107756703440908) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900803497552822404) (lf 3244363) (lf 7453367392674450538516) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 112160386940952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510206993) (lf 1135043453861691436) (lf 6510206993) (lf 6510206993)) (node (lf 7584211049) (lf 1004423675128807474) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570453523) (lf 3309941) (lf 7453367404769078444074) (lf 5570453523)) (node (lf 103915996995733) (lf 9150593950447406153752) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950537) (lf 9150548930943806783542) (lf 16711950537) (lf 16711950537)) (node (lf 66528440295481) (lf 1004423677276291154) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876937) (lf 8855121781696298680336) (lf 7453367414664683094076) (lf 10268876937)) (node (lf 138001394393259) (lf 8855419025868775440412) (lf 138001394393259) (lf 138001394393259)) (node (lf 8657838173) (lf 1135030265090900064) (lf 8657838173) (lf 8657838173)) (node (lf 974943) (lf 8117396129536604045320) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1044942872669356044) (lf 1409392645)) (node (lf 10805813401) (lf 1135019265948090384) (lf 10805813401) (lf 10805813401)) (node (lf 110514274869385) (lf 1135030259721961512) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 1004403881905946644) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3359063) (lf 7231889380094826070054) (lf 13624500363)) (node (lf 1433647) (lf 6862999526919656341528) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 9150593962542034059310) (lf 14698602707) (lf 14698602707)) (node (lf 16577896691) (lf 1099000916973879352) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 7231970451485188653106) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 1116978477548240924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 9150566947541339553850) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 1099005860212703327) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 9150287701274697891856) (lf 1044938474891575356) (lf 12550643867)) (node (lf 33538661785629) (lf 131948911886376) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 9150593984532266614870) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 882780301003620360) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 747678909252026388) (lf 4765048839)) (node (lf 15302295684) (lf 9298275985030361579536) (lf 15302295684) (lf 15302295684)) (node (lf 113813212455051) (lf 1080963973643681836) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 1004400584578973734) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154239495) (lf 3440993) (lf 9002857875967457067046) (lf 3154239495)) (node (lf 1433745) (lf 9150404799263056248856) (lf 1433745) (lf 1433745)) (node (lf 1810581) (lf 1117004869854494772) (lf 1810581) (lf 1810581)) (node (lf 13724918087124272316468) (lf 891820484734795844) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12147990677) (lf 1008892084880695324) (lf 8560235103986494619698) (lf 12147990677)) (node (lf 31339772813353) (lf 8264952078723155656732) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846489067610) (lf 1008919579651211342) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250203) (lf 1098953083653816328) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477261) (lf 112159850070032) (lf 1098993765584830546) (lf 33537319477261)) (node (lf 1135011022429913244) (lf 981883680853491752) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 2007269) (lf 122608834625599) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 1044916484389896204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 3326269) (lf 9002812830075578630164) (lf 79790579942186610048679940)) (node (lf 126456052433063) (lf 810731499300388888) (lf 126456052433063) (lf 126456052433063)) (node (lf 5302214671) (lf 119860458373164) (lf 5302214671) (lf 5302214671)) (node (lf 7449927727) (lf 1004410480452206634) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143082815497) (lf 3244397) (lf 7231952432688632627242) (lf 18143082815497)) (node (lf 1089973376486105234) (lf 1008918476918358040) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804116066455) (lf 8043618185729653817398) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 945864779774967878) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 138552156323875) (lf 7748515317645549535288) (lf 13745439023113)) (node (lf 16711622837) (lf 1117002669220626460) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 1135043458961997944) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 7231889363602151653384) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084564) (lf 7600869285471334072336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 927843783054671912) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004411577682149384) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 1044928579017981964) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 1098979471933243404) (lf 1106053)) (node (lf 1826971) (lf 927851484065415184) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 1080977167783411752) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 122609103093772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3178833) (lf 9002893894868871446548) (lf 1006739467)) (node (lf 102266259726474) (lf 1116976278525018136) (lf 102266259726474) (lf 102266259726474)) (node (lf 184724396556304) (lf 9150404811357684154414) (lf 184724396556304) (lf 184724396556304)) (node (lf 13577380161132323242088) (lf 122607492759602) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3424633) (lf 7453376411968333201450) (lf 14161191059)) (node (lf 12685090997) (lf 9298275989428408090648) (lf 12685090997) (lf 12685090997)) (node (lf 1794139) (lf 112163609329722) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 122609640243282) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416458905) (lf 702640709660016656) (lf 882808888305942588) (lf 12416458905)) (node (lf 846779546229620890) (lf 9150666010240467468316) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1153045214564941984) (lf 8043744299713359953998) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 7231970428395444469768) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122437) (lf 3522857) (lf 1098989367538040844) (lf 1122437)) (node (lf 10805780625) (lf 9150512881256066826256) (lf 10805780625) (lf 10805780625)) (node (lf 13490495625) (lf 109962840096812) (lf 13490495625) (lf 13490495625)) (node (lf 8255266859) (lf 1004410478975811604) (lf 8255266859) (lf 8255266859))) (node (node (lf 24740957888523) (lf 3539287) (lf 9002776811174164250662) (lf 24740957888523)) (node (lf 11142112669538808283150) (lf 8043591147639215128600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1810643) (lf 900822192135553076) (lf 1810643) (lf 1810643)) (node (lf 16577880275) (lf 1004411581171810364) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931262867980292) (lf 3408255) (lf 8560136024794692288562) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 112160655376412) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 9150666026733141884986) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615731) (lf 666607512983797768) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 109960826781712) (lf 7748524331441874059332) (lf 12550627467)) (node (lf 11658900734477227950124) (lf 109962840096808) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990887) (lf 9150593986731289870426) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 9003001974662858768392) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 6936741465019331723284) (lf 11208302727)) (node (lf 56628003282983) (lf 6641530511643681980440) (lf 56628003282983) (lf 56628003282983)) (node (lf 8043708269824413548682) (lf 112162668757036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429734148749317144620) (lf 1004410480183771174) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 3539297) (lf 891803992932794406) (lf 9731956871)) (node (lf 1466419) (lf 8043618169236979400728) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 8855364995867386429492) (lf 14832672917) (lf 14832672917)) (node (lf 16980549875) (lf 945863680263340100) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 131948911853603) (lf 1044932977333436466) (lf 5838675991)) (node (lf 66524279136297) (lf 918834390011133980) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 981902379933450326) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 7231790284410349322248) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 1008885487811002384) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548473) (lf 1135006070465789992) (lf 1548473) (lf 1548473)) (node (lf 7986815079) (lf 122604673400840) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 801731996492808204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098951421958) (lf 3195205) (lf 7453313349478921994260) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 112160386908184) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 138552156323884) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 1044928579018416170) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956873) (lf 3211631) (lf 8117396148228301717546) (lf 9731956873)) (node (lf 64325255864371) (lf 7896134288639582126104) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040023) (lf 1080973873946427446) (lf 2040023) (lf 2040023)) (node (lf 7986798679) (lf 108858899685446) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759285257) (lf 684626310882066448) (lf 8560181064089500958776) (lf 31337759285257)) (node (lf 33539064487979) (lf 981896879422521372) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053652125) (lf 1080977173957705806) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975708) (lf 9002776794681489833992) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990895282853224596) (lf 8855247882485865283600) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 178127595151426) (lf 1116994970222805032) (lf 178127595151426) (lf 178127595151426)) (node (lf 15503777959) (lf 1044909887320743944) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 846774590507466764) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 990895278289027084) (lf 1138823)) (node (lf 999887088542466190) (lf 1117002668415320080) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 127008023109831) (lf 1080981565829988392) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 127558314950668) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885804043) (lf 3293521) (lf 909808495837659156) (lf 2885804043)) (node (lf 1053944579064422538) (lf 6862972505321892069400) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1728595) (lf 1080973873409556526) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 1004410481391730744) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3539321) (lf 1044928579286925354) (lf 14161240211)) (node (lf 12685058197) (lf 819740897712603164) (lf 12685058197) (lf 12685058197)) (node (lf 67626206978123) (lf 1080976073238118458) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259417144) (lf 1044957723861254236) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 6862891436130552741904) (lf 9002902924058358759484) (lf 1946378259)) (node (lf 1126002723126591642) (lf 98959536521256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 9150593980134220103758) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 8117414143935113560072) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1099005860212703244) (lf 1105927)) (node (lf 1843361) (lf 9298122862643030704144) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 109963242799148) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 6936804525309719674918) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 9297969744653746339864) (lf 11745452199) (lf 11745452199)) (node (lf 14832787653) (lf 1008916279774150708) (lf 14832787653) (lf 14832787653)) (node (lf 16309182643) (lf 990895278490615868) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 79169333854224) (lf 7748515314347014651954) (lf 99516339626131)) (node (lf 135801968418983) (lf 1008892084880769052) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 117661436018774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266907) (lf 828737101985054728) (lf 8255266907) (lf 8255266907))) (node (node (lf 1286173) (lf 1008885487810969616) (lf 945863681135755332) (lf 1286173)) (node (lf 12685107357) (lf 1080959575597105192) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 9150666047623862812768) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 747678904554258444) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 765693307761541140) (lf 11208417415)) (node (lf 56628540137479) (lf 918820096091324440) (lf 56628540137479) (lf 56628540137479)) (node (lf 121509793849541) (lf 113263120072748) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 1004423674323501094) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3309923) (lf 6936777505910978658346) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 112163609051160) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 9150548929844295155764) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 1044942872669577284) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282175639) (lf 131948911886371) (lf 7305757431078695960632) (lf 12282175639)) (node (lf 66524279119897) (lf 8855274910680699322396) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353243) (lf 1008926176720978010) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558077) (lf 9002677715489687502856) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280076) (lf 6641611572038928285712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 927841584031383592) (lf 2105529) (lf 2105529)) (node (lf 7449927719) (lf 1004400582565707784) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 1044926379994693644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 828743702544842772) (lf 110511187370119)) (node (lf 1333096278779019272) (lf 1008889885857480728) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 113813078204559) (lf 1008923970718318636) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 1004403883919212594) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 3441009) (lf 7231970447087142141994) (lf 1543675923)) (node (lf 33538930286613) (lf 9298086838244058185752) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101255833) (lf 963882482657837110) (lf 15101255833) (lf 15101255833)) (node (lf 16712130743) (lf 1004418179181199434) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428896601853558792) (lf 6715299469142098378768) (lf 8560235107285029503032) (lf 10330428896601853558792)) (node (lf 94905178124558541550665770) (lf 1135019266753396764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 1008923977966157910) (lf 778331) (lf 778331)) (node (lf 1139548161054572732) (lf 7748434226463977652232) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221207) (lf 900819990696345616) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 119860189937704) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738601) (lf 1099000913752653832) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277077) (lf 990889780730806284) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 882806686598234124) (lf 90119)) (node (lf 86441664369572614215221262) (lf 7896044212248988041232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 113263388508200) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 122607894986764) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 684626317392527492) (lf 3342663) (lf 846758101054357524) (lf 684626317392527492)) (node (lf 58827026571307) (lf 819738698689380376) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998018190) (lf 1135030259721961516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 1004411580500721714) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 3195253) (lf 846770195682263082) (lf 5570224147)) (node (lf 101716973740181) (lf 9150566928849641881624) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040009) (lf 9150512902146787754038) (lf 2040009) (lf 2040009)) (node (lf 9150697582724241866934) (lf 122609103372362) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 7895891089861657165840) (lf 9003056044246666379320) (lf 10268893321)) (node (lf 103916399648923) (lf 9298086840443081441308) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 1135026966556016730) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 7231952413996934955016) (lf 1007735) (lf 1007735)))) (node (node (node (lf 872488965) (lf 3162407) (lf 909834881834975244) (lf 872488965)) (node (lf 2214797329) (lf 1008918476381487120) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 1135026961187029032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1004393986301149204) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3277139) (lf 1098959680724369428) (lf 13624270987)) (node (lf 1351112876580225036) (lf 8855220865286147522584) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12470404365078690807826) (lf 1117004869451841582) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332435) (lf 1044957721445335096) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944596496389) (lf 3416479) (lf 7748461271151486107698) (lf 15944596496389)) (node (lf 31339772796967) (lf 981870486713860124) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 8265105217603160948794) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 1099000919389798492) (lf 16712114409) (lf 16712114409))) (node (node (lf 85232590957988797898440714) (lf 8043483056850111528976) (lf 945859283089244220) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 113254932512808) (lf 33539064438813) (lf 33539064438813)) (node (lf 876579) (lf 8265123247394833252438) (lf 876579) (lf 876579)) (node (lf 1153058960071049438) (lf 7748515291257270468616) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 2617368583) (lf 3440943) (lf 6936723450620822208532) (lf 2617368583)) (node (lf 1474692) (lf 9298167898639304491024) (lf 1474692) (lf 1474692)) (node (lf 12175328519691862294538) (lf 927841584031383596) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722712109) (lf 1098959680724262932) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3154255887) (lf 3318163) (lf 7748479278952925855782) (lf 3154255887)) (node (lf 131403384971407) (lf 7896026202248525037592) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443400341) (lf 981896881033134132) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681444) (lf 103361341546556) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12147957909) (lf 85764591607836) (lf 891810590002561074) (lf 12147957909)) (node (lf 1107986675685179542) (lf 9150368772665060474908) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555816989) (lf 138552156946556) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 990866690986311688) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888187405) (lf 819734300642869264) (lf 1098986069003436100) (lf 18143888187405)) (node (lf 16980091061) (lf 109963242799144) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 122606687084582) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 882786895388639244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666164743) (lf 3506491) (lf 7748434233061047418900) (lf 22541666164743)) (node (lf 100617059360903) (lf 9297861658262689251352) (lf 100617059360903) (lf 100617059360903)) (node (lf 14765629636) (lf 138551887888428) (lf 14765629636) (lf 14765629636)) (node (lf 7449960527) (lf 1004403883382341674) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3309929) (lf 801734199408476202) (lf 9346855575561)) (node (lf 133603213615283) (lf 1135017067461705752) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430134471) (lf 9298276004821570879540) (lf 14430134471) (lf 14430134471)) (node (lf 16443547829) (lf 1098986069003329604) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429905047) (lf 1116999922052169780) (lf 9002857885863061717048) (lf 14429905047)) (node (lf 16711622839) (lf 981894680399265820) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 1135030264822464608) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 6567806576947399835656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 6862999522521609830416) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 1135007169977434152) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1004406080123928584) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 846770192460890124) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3326235) (lf 990893079265738764) (lf 548875)) (node (lf 1826977) (lf 9150422809263519252496) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 138552156323880) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915977) (lf 107758515421196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900803498022609030) (lf 3260747) (lf 8117450179329202356244) (lf 900803498022609030)) (node (lf 90068884532266470469812234) (lf 927825091356885016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583948817) (lf 9150395804158429397038) (lf 7583948817) (lf 7583948817)) (node (lf 70926084186217) (lf 1044932977064665138) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3252619) (lf 8560172049193664806954) (lf 10134659219)) (node (lf 134702859460787) (lf 9298167903037351002136) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101141145) (lf 9150593966940080570422) (lf 15101141145) (lf 15101141145)) (node (lf 70926621122665) (lf 1044950569250971730) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416393365) (lf 9150269686876188377104) (lf 7748515319844572790844) (lf 12416393365)) (node (lf 102816351084699) (lf 8855446047466539712540) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321697) (lf 1117024662674407536) (lf 6510321697) (lf 6510321697)) (node (lf 974911) (lf 8560117987306438590472) (lf 974911) (lf 974911)))) (node (node (node (lf 4630618117) (lf 3375401) (lf 107759387836428) (lf 4630618117)) (node (lf 10805813393) (lf 7896134284241535614992) (lf 10805813393) (lf 10805813393)) (node (lf 15638012103) (lf 1117024657037197352) (lf 15638012103) (lf 15638012103)) (node (lf 7449960523) (lf 846758098034458644) (lf 7449960523) (lf 7449960523))) (node (node (lf 909820593553129611) (lf 3408215) (lf 7453250308979743342630) (lf 909820593553129611)) (node (lf 25841409253391) (lf 900818891721572376) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309248211) (lf 9150666020136072118318) (lf 16309248211) (lf 16309248211)) (node (lf 16846332147) (lf 882808885621547068) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 3539325) (lf 7305757427780161077298) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 1134992876326158364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 9298140900131284402234) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 1099005867393450088) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698127515) (lf 9297861653864642740240) (lf 9003056046445689634876) (lf 14698127515)) (node (lf 68723570810925) (lf 136347495268392) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 9298167937122211463254) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 9002893888271801679880) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79187223900077411688054791) (lf 3162419) (lf 9002758786880050085908) (lf 79187223900077411688054791)) (node (lf 15302295684) (lf 702645107438092312) (lf 15302295684) (lf 15302295684)) (node (lf 120410282221707) (lf 1116992771199516716) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792429613) (lf 1004403883113906214) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5301723143) (lf 3473761) (lf 7453367402570055188518) (lf 5301723143)) (node (lf 1974447) (lf 9297978751853001097240) (lf 1974447) (lf 1974447)) (node (lf 2007237) (lf 1135019268364009524) (lf 2007237) (lf 2007237)) (node (lf 13724936101522781798452) (lf 1004411581708681284) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6641530511650192507012) (lf 1134992876326117404) (lf 945853785531105330) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 8855247889082935050268) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567305453124927516) (lf 1080977173689270350) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846250171) (lf 6567707497755597504520) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521677) (lf 927820693310373904) (lf 1098999263142969436) (lf 51129505521677)) (node (lf 516155) (lf 1008905279020367912) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 122609103093823) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 81371108376588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 6936804515414115024916) (lf 9739988966106397196292)) (node (lf 126455515504774) (lf 819738698689347608) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449731143) (lf 123158993305644) (lf 7449731143) (lf 7449731143)) (node (lf 7449731119) (lf 1004411579963850794) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 3260781) (lf 7305739408983605051434) (lf 1140957193)) (node (lf 1089973376620322962) (lf 1080976070956417048) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 9150422830154240180278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1004418178912763974) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301653) (lf 1080977167783411747) (lf 8560172056890246201400) (lf 31337759301653)) (node (lf 16711622809) (lf 1135017067730141212) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 963883583645859918) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245757) (lf 7453250292487068925960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939732) (lf 7896017190651223769104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 981886979388424232) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004413776705437704) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 93465736462348) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 882808885621522444) (lf 1138821)) (node (lf 1237135) (lf 981894679593959440) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 1117005965339246632) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 122609640030220) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812045835) (lf 3211601) (lf 8560181044298291658772) (lf 1812045835)) (node (lf 128655344124075) (lf 1134990677302935576) (lf 128655344124075) (lf 128655344124075)) (node (lf 184725470298128) (lf 918836590242381870) (lf 184725470298128) (lf 184725470298128)) (node (lf 16175194345) (lf 1099000916571226162) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 3449251) (lf 8560199070791429079082) (lf 12013723795)) (node (lf 12416622741) (lf 85764860084252) (lf 12416622741) (lf 12416622741)) (node (lf 51133398278219) (lf 981894682412531770) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 1098993765584724050) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393353) (lf 6420169578360718196752) (lf 9002893916859104002108) (lf 12416393353)) (node (lf 1126003273486450858) (lf 9298239962830412316700) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843877) (lf 8265105228598277226574) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 7305757404690416893960) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 1098993765584617484) (lf 13221568645)) (node (lf 1319065) (lf 9298086833846011674640) (lf 1319065) (lf 1319065)) (node (lf 15638012041) (lf 112161863352364) (lf 15638012041) (lf 15638012041)) (node (lf 7181262891) (lf 1004411578487455764) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 3359067) (lf 6936777503711955402790) (lf 24740957921293)) (node (lf 11142328850567594852390) (lf 8264952076524132401176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728709) (lf 9150422829054728552500) (lf 1728709) (lf 1728709)) (node (lf 16577880243) (lf 1004413780195098684) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931263069331460) (lf 3441023) (lf 846774593728774194) (lf 10182836931263069331460)) (node (lf 101717107859607) (lf 927827290380140572) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 9298239979323086733370) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615723) (lf 747672307484426248) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111115) (lf 112159850037264) (lf 8117459212916736180292) (lf 14698111115)) (node (lf 11658900734477227950108) (lf 112161863352360) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990891) (lf 9298167939321234718810) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 1044909887589253128) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 7231889370199221420052) (lf 13355786375)) (node (lf 30239321546759) (lf 6715317487938654404632) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634004080183119200394) (lf 1080966172666970156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314407980) (lf 1004411579695415334) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892722831) (lf 3162467) (lf 1044926380263669798) (lf 13892722831)) (node (lf 32439284441139) (lf 8264979098121896673304) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443285653) (lf 9150512901047276126260) (lf 16443285653) (lf 16443285653)) (node (lf 139104664576181) (lf 1004418178778546244) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691175955) (lf 131948912074792) (lf 9003056040948131495986) (lf 3691175955)) (node (lf 66524279136281) (lf 8264961085922410414108) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977997) (lf 1008923977697722454) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727732084845) (lf 8117233999950018412552) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 1080943082922672144) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548449) (lf 837769590141796392) (lf 1548449) (lf 1548449)) (node (lf 7047274567) (lf 1004384089891045384) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 828753594659684364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098951421956) (lf 3227973) (lf 7748461254658811691028) (lf 9740061028098951421956)) (node (lf 57728185999399) (lf 927825091356852248) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197556239) (lf 1008919572671741996) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194319) (lf 1044957720505810986) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 3285391) (lf 8560118005998136262698) (lf 10805715081)) (node (lf 33538661834773) (lf 8265069170114444247064) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761433) (lf 1117002670965456950) (lf 1761433) (lf 1761433)) (node (lf 7986798647) (lf 122608834936902) (lf 7986798647) (lf 7986798647))) (node (node (lf 84626873552489231146975240) (lf 684626311150501904) (lf 891813888537444408) (lf 84626873552489231146975240)) (node (lf 67624059232307) (lf 1008918477186793500) (lf 67624059232307) (lf 67624059232307)) (node (lf 9298167940976811278492) (lf 1117005970976735310) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609606975676) (lf 6789203534629336137736) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270359) (lf 9150395787665754980368) (lf 270359) (lf 270359)) (node (lf 178125514752004) (lf 1135009369000722472) (lf 178125514752004) (lf 178125514752004)) (node (lf 1908841) (lf 1044957718224109576) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 882803388063301644) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1044938474622779404) (lf 1204359)) (node (lf 1318945) (lf 1135017066924834832) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 1135024762163740712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117020816129425608) (lf 7248535564) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033287691) (lf 3342673) (lf 9002920916466635718676) (lf 5033287691)) (node (lf 33538124898317) (lf 900815593186639896) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 1117002670428586030) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986913395) (lf 1004411580903374904) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 3187075) (lf 9003056036550084984874) (lf 14161436819)) (node (lf 16443220149) (lf 837755296490520604) (lf 16443220149) (lf 16443220149)) (node (lf 51133398212635) (lf 1117004870257147962) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710125199416) (lf 120953527566399) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959660571) (lf 900805697044971536) (lf 8560199080687033729084) (lf 3959660571)) (node (lf 1548349) (lf 100059182366760) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 9298167932724164952142) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 8560136001704948105224) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 134148204101644) (lf 1006706695)) (node (lf 319523) (lf 9150566924451595370512) (lf 319523) (lf 319523)) (node (lf 58829174300683) (lf 1080962874132037676) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250187) (lf 1044957719029415956) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997286160605194) (lf 3539291) (lf 7231952430489609371686) (lf 9887652997286160605194)) (node (lf 11745452175) (lf 6863008534118911098904) (lf 11745452175) (lf 11745452175)) (node (lf 16443482323) (lf 1080973873812209716) (lf 16443482323) (lf 16443482323)) (node (lf 2007157) (lf 1004423675799896124) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 109960826740752) (lf 8117450195821876772914) (lf 10537312403)) (node (lf 135801968320663) (lf 1080949679992438812) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 119860459274330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 846751500762972168) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944730714125) (lf 1080943082922639376) (lf 9002956971651933814852) (lf 15944730714125)) (node (lf 16980091067) (lf 1116988373152940072) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 9298240000213807661152) (lf 7852597349) (lf 7852597349)) (node (lf 2105593) (lf 765693303332175884) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 9002776801278559600660) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 8043483061248158040088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960038027460) (lf 119860189937708) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211051) (lf 1044957720237375526) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 3342691) (lf 7231925411090868355114) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 927851484602286104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 47834326425623) (lf 9150566944242804670516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114405) (lf 1044957722250641476) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159251) (lf 136347495268387) (lf 7453331383668640809016) (lf 12282159251)) (node (lf 66524279021593) (lf 9150422815860589019164) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853149) (lf 1080983770759037018) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 6272640657369000624136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 918829991159250960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105505) (lf 963870381587218472) (lf 2105505) (lf 2105505)) (node (lf 7986798663) (lf 828737102455177224) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 91266713174028) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432581) (lf 3162439) (lf 9002839851673342902292) (lf 84122371432581)) (node (lf 1333122668064743462) (lf 1080947480969150488) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 131405532717199) (lf 1080981565829988396) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 846774590708875314) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 3457393) (lf 7305757423382114566186) (lf 1812111379)) (node (lf 64325524332597) (lf 8265105198911463276568) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430052505) (lf 1008918478931623990) (lf 14430052505) (lf 14430052505)) (node (lf 16577880279) (lf 1004423676739420234) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598984) (lf 6862873421732043227152) (lf 945857084065988664) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 7896134290838605381660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1080981572004216918) (lf 778327) (lf 778327)) (node (lf 1153060609204125884) (lf 8560090965708674318344) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 221199) (lf 918834389205827600) (lf 221199) (lf 221199)) (node (lf 13758963909) (lf 123158724870184) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642281) (lf 122605478772748) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 1044932977064558604) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p35476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe061e783808a4b15f429244e18afe1382271c57f09c513962bf84e488f3160423c444387ce110a223c3e7088d11061f3844089570fa425545918af616423e9c5850fa54af63ce92bca5570dac95552898c6e4a2292ac6bd24a9483e1f1920ea4830f3c920523787ca48da8f7c03923dd10161f584048a73161429c445b87de116a22ac3ef08a9114e1f784528907162424144818b121202243c589090d12ce1f884b2884b0fb421244ef8b0e13ba213c3ed084d108e1f68422883f0fb420f442187da108222bc3ef08ad11661f78458a3c319dc8f045418b0a150229ec5850a7914ee2c2853a8a7f161429f51db87de476a2cac5830b2903761f680dca4db173493653158d461da2989c10105ba498c09a5311919a201e48b8806a61f088c05b91dd03fe0762986cfd721860a8c854481d903a081a985c03107f94c2609a9307a4fe0ff2982c10307f54c0e2e4861b0dd316d4374530190b622ce46988b290b3245c42c52ff8a96338a97ec1ad03d50936135826d002a16ac12652fb8d9a4be61fe92f790f6243297ac10107f54bce16889f6a5e30afc977c0a505314bb6421882ea5d71ffc48645b18be617ac39842c98f4e0b2410e40dd80c217d421340d981ba0364011401b803616c412552e982ba0d12973c03525764b962d5824aa5c706dc069821c903321c440c52e1846a066296fc747072d4b762f5861ea5b719d433985b8a5b305741a052d5919a245648b89149eb33e7c7a481d11eb13d5e96a8f5703aa075c79a4f579eae07447a352d78bd6186a96acf531e7e074c7ce52d380aa00cc04352d194ca2b6c1d38a94a4fb173c93e52cf909e21ca966c7950f361dd21fdc3e3006204cc93f83faa5972b940358a1ca5930fbc32185b8a58f08241088198a58b00d402a8086907b18b404c85a9051a237c437883ca5870d4c5ac52c1841e08640cc52bf803e021a95ec7970ef54aee02a8270a57317cc2f787a685bb090c16e52b78e8e0e6295ac62d04820a8491552b38f760f82958c8e70fc7231c3f152af8066063404652ad8bd609b2955c23725530f1c1f052a78e8e0e6a952c1ad03e14a8e32180ad05354a863d486c50ed14a7e2e68313049d4a7604c862d01724a4494d46818b82181233ec6810cfa16e294dc24101320a3a94cca1316c602dc62d47c985461f2294bca65131e02dc54a52958b820fea949c62d04820264934828f252347d43f3528f8072053a946cd831b2215146c4528b8f561da21fcc02f07f14a2612080a3051d1f262e2862d07c6090404c802f0f9121ee463887aa50f173c01d824c8fff231c3ff52858d321a5c3d3528386be1b32940c3e303a6483c91d927f90fa20064378800a4fb00ec125527b8b6616d43a952798b5a16bc3a951e38bea478a93bc79d0f3609a41a49275842e0b2a939c7c5047a0f82938c7c50b2949be3dd877a91f7249449388faa4db0c8492d526b87c60fe62e283f8a4d3026491852678b861d8432c52658d4a040409982dd24c7213c3fb52618e821ed43d3472d87da16242c384268e471c8c39687a6909f247c427525f98de19346c6525d862e496e01c824ca4b308d492bc0d701f1495608f84b286570f44195525380560fe403792518fba21d2927c02b07f14936248848b1441210e4998842a497232c409c9271025490e37892428e831d0c3a085b8a49318ec34252478342149a922c66504a60aea242c58901c21212468c8d311a1490e1e882530cca0aec100832ca4831cfc0d2837ea47f1d3c33987a6a47b16143a887a683eb1b6c3bc41f383e608240fa522b8b5248ac32c523b85f648e60808134a46f178c02684128fbb24843ee5235915a24cc40152338ebe1962918c027245f03bc05e43f587c60fd2916c5a9245723ac48f88d6a45318ac32a43fd87c60ff2913c62d05461952912c7610b31488e1c5821ca4430fe490fc659243b21dc476c90f11d9486e34382d2a43316b414c52138ec21b3a41bd213106d1f3e3e7890b0d9d1f2614788370f9221cc1fe52178e0a059c1a252158b5e0c2c1c282ec91132224909c91f10e548460e980c0a41f171c01883fca41b040c09a520b844a081c2c8881b12662322904c3e90d46040c25547fd91ee1ff2903c1d3018548160aa86ef02fe1c74901c80b11a6246a900c3d102a61bc419691ff8e3a215c49989108fa71d1429e40918b960922047c091002a023a32dc7210e561e9a32bc3ef0fa5166632d85990cad47f631586588fa7190c05684568f9b16fc3ee87e30f9a1f4c48388e70d9a167c302477f8efe422418c906e8eff0c7c18a907e82230c7c185906c821f0444087821c890b1a0c24244898b121a0c244477d8efa1e4c3bf482d8b1212123ebc7d7105920ae4158885918e22128fdc91f111147e619091f78b9a093a43fc7c910fd47d648f8836a3e7220444548a78f9e229a8f8c5d70821238e3e688e291031f3444051ef862e091a8f6c5cb049520a64908828a3d7172c2e791c291231f4c44851e98f5e1c62413c91f104d20e64878838a3cf176430247f58b96173c816416592021fd20b0c16102ca008a8f2c16302be008a8f1c06104e147862c284490909081610281ff0e760e043b591df90be24cc49151dd816e03ca8edc1ab035e11628ecc20d042607c28ebd1630d2245928eacd410922284a8e9c05900ba08721fbc3e307ed) (ReplayFast.packedGroup 6 0x31041d980b70446330466687f303be31041d980b717a64a0479f539389224b8e9718ce2a66708f43e29332a64315a49524559835e15640f847b984761ee499053918ade1dea9c7c5cd04914d6614c82950c864d629c6c2470492005c90c538b8832121a3a1c74305354e2611e9332a70f07cc3be84d708cd4e1645c88caa70715bc233536b833e4daa9c0c1a90356008a9b5c3ab26d54dfe10e833b05954df60d4813f03dd4dee3ca879b0ef54de632c93778fe223ca9bac6b70f4d4dce33782b8a6e308c4952536f805e030266fc1df0a86151466f81f08cdb0eac336536d833e4dae39d8380a6d31f042ca5367850a0e029b2c8d9116213922b6c7b90ad94ce60d79338a6c74c440bf5361829607b29afc2130fa54d7610b8198a3e31be40ad84e48cdb1cec0cf83cf0a961eb4112857b1192232c42f881311d20e041bf81db03ba1dac3b491f1013218b435281010caa23ac8fa884f10460a3416e86f70cda235a9adc8b710214d660dc853ea6af204c40e492f8ed6206640c892e8dab1b543ba5355834a149a9a9c57126354d461ff8462a69f05741a3534d8bd6494a9a5c44908bd494e02a826e8fe7018c49087f31026494c0ee528180d64a029a4c6790d354d1e2f5826ea68b065c047534382aa05fa0efc3d903bd4d062fa8424a67f084c07c533d8342152439c8526a67715bc98d5339889214fa99bc44909094c5647c884310be4c5415c42058e761dac102892310860ae299ac23b266715942ca533183721d4429f5207a40e24b2997c80d117d4c6e1ff84668adb15b498d532d806a093a995d24b03b94ca62678466a64f172430f5325833e07720efc1df199a4a1c23341df83be15bc66653238f8e21ca990c5670b294a4e01a9292a63f204c402531d845a05040f6531b8466165298ac1ff07013376932808a957719bc15d4965914e21e20efc1df19820e7c1de8c41196e4a1c124809112ca091a39ac8e911b9077e0ef8abb0a1233020efcce716a24b8c67182250a961eb40ef873519820e7c279859119ba233446581550de622c4474931509c54c662c8876b262f23a446552e38a02330291dc12303d9478633b91e1247620b294ec87b103d4a5601c92938b96093a0efc3d51982339c1cf928703be0ef462082490122091c65b89658b5a005c01c89652503142455d527191ae23224b2c23119ce140467189650a8615140f68cdf835e337a4b2c2290f5a1cec2c888cb11d233343b5846708c619342b18ce52486116a0efccc103be2d42143c7d51191077e5e9839f048e00d42808ce30f5a152c11285911196233c409884111d223d40ef8abb050e27dc0358964a4d3109c21c526580a2014c10e42ab835e0aac07c81ed01a603540a5813f00451f463e8881e855706bc1ff807b010207b4230813f089e008a0efc225046e0e7c93289f7188202dc0ef81dd0556048c0d0864d0332337c6668ce5042e12348f08cd6a4cb0b44672848b24b2335a929c1a10ab6337a927c20711b5491e33b848692cb08841cf850119c61eb42c888cb119e204c42088e902ca23d414389f7188202dc49081ff03b9258e00e80868bf3171c97d428792ca258c16682d1191e339462086650c9a0aa43b68695050e16fc36685f911be16a2921c6770d3548ee66f843b0e72234a919c035048d48863d6920b8a961642903c8d10b21480643488d4823f047c35e82eca3e31da42e1876a907b090441e51dd8af6482a49dc3e3244124e61219264926f0f8c929493586aa490a499c2a3253924c60169206924f170c919492586ae4802490c22323b9247e2c292e2922f0a8c949490f80564a52485c58324e124061f1924e91ff00c494048f7854649a2469c57d248d231e1f291f0917b00c491d41f58f6a07d2088c31d02210ae61e982b8851f0904147428d84820a32206c3e50819104e1f28412865b0f441964263847e098a130c23f04c1097e11f825e84cb08fc13242bb87a60aea15ac3d3056911161f38444865f0f44197432987a20ca21bec3cf06f90ade1e982b685bf090c16f42db84860b6a438c03107ed12a61f484a8881f0f94207441187ca1042252c3e90949129e1f484a68a4f15f429345238afa148a407c871101d21a6438886890bb21c442e484d90e2213241ac87110692036438880c840f234c103481791a6205a449c8d3112521be46988bc9017234c40541a790de069a009c86f002521b6437886c8fe321bc3f847e590de1f9242ac86f10a91f4646387d0918b231c462489d918e22723f7c8c70fdd22a646388a891eb240447f484992022122418c901106122c648b88b08c73249c31c48e9924e249245cc9271171218649388609083249c42048d79266235a3eac9330fa922de49988b6915b24cc456485f9266217a42bc93310ad237e47b890a918723dc46148c1921e230244cc90f11312236487888c8fd7243c3f54671924219c244bc921112d208e48f88228f8f247c3e348a1923e22823c8c93b0f21237649a879091b724e43c848d9926e1e4246bc9310f2119c647a86708c7323a431c45a991b616a2412c8d90b51208e46b85a89043237c2d4481f91ba16a2103c823040d206e4108206901f209410347d9903e081a3eac81b040d069e40781a6809f1f6402740138faa004a3e8c7d100251f2e3e580128f8f1f1c0094383879e0e0a1bfc3cf06fd)) (q (ReplayFast.packedGroup 6 0x4d43fe87eca9730bb4a5bc5b7053524c61c292a291df12342a748c5924e1d7c0e985c30d46040c47588f111de22843ff87ef118a237c254920d025e24c42a986c7060203c42c69204a96b1e7429c48a99152214aa59c7a10d3552c62548009082552be916949ea95b0c0c0e8920ca9571d1429c54a98c861162a53c0ef018506560ca8189043952969c9832ca9470af414c54a18c56527e3488654a93b026c3158444a937175c0228410a9330c0ca3481d1121a1ffc90654978c5a0a8c94d5495866209c2a49c7470eed52462ec93ae8f9720a43e5548f9156523640081328dc71b8c3bb548b815602b41cd53d78e0a4f5aa44c8df290f0b7c45e948587561b3aa41c431011152063ad871d122a218aa3fc10d0d5612aa699d43311b534be00682de96c334bc699854716c151f646f88eea8f70b7c42a882090d7213c4354047847e02740238012a8f3145c25547d78fae21f2a3bc7c70fed51d62d7824ea8e7209c130547182ea0feaa37c62d0ca951b61fe921d0ca951ae43d83fc80db010c0ba806ca8d31a8c90954678e261b32997d32f02fd51963168926a8c7145c22354618bae517e3488602a8bb01c4958d2b10c05516e2358444a8b323c43f7943ca3e747cc2225457a83220ec3f7941aa8ab1c9c30c5453a4a20ff2a28c02b07fa4944038544f896a14fa442c885103d513643983fca89709ec015887d10ea1f94471807306ae1a02a24c0150495511e42c87d8a88b05549e89443a40605eaa20c04500e502e63f380b8a87f01140ba8072a87b026405e543b8c8602b414e54399166236aa1bc62d104550d608186a3095150ce2c080d1040d50c62eb840ca85f015c212542d813648c2a15c4330c4150a60e88134a84f00dc20254259092206aa11c5cd0495508614b82950b5a005c125541f8d4a0404a0f82dd10a6213c3ff890525074a0c099541f86a60d54a0ec13325d61b32a0dc099018147de01c91f6a8330dd4316929aa82f175ca0ac0450825504e273842f0bd21092a08c6ab021a12a2a07c8df0d99503600c824ea8171a943665301a602139265ac03523ed28661e7873b11ad285665a8a151a9a123c50c4a158922122c50a4cb59436353c2468d6296932d2466183ab19694dd635d9374a8131cec3b55407814e118aa02c043005601cca01d25107ed500637781550f6208a40bd8803101622b448d84e50e3a101c2fb8438a7ff06e43a8853ca62f1eb498b53fd81a6035401153fb835606a49fcc07f00f2008a9fbc19f0e760dfa9fac23d12154fce3818348a7e30ffc26c53ef8df2056c19653ed87660a149b653eb8a9607729f4c1550dde138a9f3c85910c54f962458a8ea7c70ea42a291aa925f0eac497485d90ba23529f0d1e500460b8c1a24d519ad2122c6a853df89162daa9eec2250342151c995d32b0b2132de1128cb6a7b70d5c0a986f10659497e92f8d88a7b317fc8c253d782ce13ba9eac54514cd4f4e114817ea7a31bbc38c4c4982a605546244119823a046410e53cf95e6152c52e53cd829a07aa9e5c15302aa33f29e4c1ad078207aa9c5c0df0cee4e2a9e3c1ad07354e6e58a8545160d4d862b893612736008a9e2c7b30c9a1ce42a2876aa5ff0a6433d92fe946b28d46de8a49091a368251aca3509224f0e2478d9c946b29142458a34a7831a0c0708486a77f4bdc36352af82b64aba9dec4911ac94eee188925a92cf259c1fe53558e7e4d529dcd3b914554ade0d692b6a773362c2488d8ea76f084c978839a996f067c39f8547070232dc0ee462387fe15bc9a546218c4216ac31153b58b5a005c22d8464a767056c37c820710b60caa9d8c13b028a008a9d7c04304c54eb6320829aa75707f41c053a9825208840ed53a78e721daa9d2c86110094e8e65b81daa743362c2a58b7aa73f00cc044539d82be0d029cdc1a9027e07b29ccc2d706fd0ba608982e8a62f164498b8768a72f0cac9c9c85d0f214da625984d8840b0a14102531f85d20b5c89952f3895a1e6c29e52e3835a07ba957c6f90655338e2248ce2a54b323c0bf51d9a63e0762673c15b0df2493a672c1b30439338e3c9879719bf14fc66bc2131059333639d87391a59330640c81dc996f205c433492f833e1cec49781dc991f201c3ec4c41a6ae076a5e9c02f07fa2d4605e89f78fe221f24b3c6050fe7238c43a41df96a24bcc3f98c8f19ce08c43f98ccd03be259c9528cb692cf259c1d48c4092cf259c1688b5092cf1fcc6668b5119ca338c4fb896717a6339a4b3c7f3046227dc5a887f3199a3394671848d19ae19dc66081df12ce07cc8ec81f119be407424381a9035603bc20c802300663e72672c23326d12d46672939313ee2d44671850125c6335c06b87f3045e33345a88ce30b2a1e5c24381df24ae07cc02b92aea5c7122c9714ccd999a15c43f95395806649940115391a4ca021a97fc64310594a062f8842497a71edc5e951e18832120a3f9d2e30fe60b446728b51998208e42458cd724ae020412347f396a227dc64787f319cd323e9c98ce50f862f4c671823d272633943e18bd319c616542b58ccc97a7077c4b3848d1982335c66686770d361834309874127211fce9c98ce504461fcc106823d19c612343d6854b19ae33348f088b7119216423f9d39319ca1f0c0ef8c41016e0ecc3f9859525fe40723f9c543272633941678c8f018e) (q (ReplayFast.packedGroup 6 0x49aa761d4d712623b7c0958f1d145e3c4416c8f031e5618ac018926b10e647ec0ac8e1c945f04ac78e8f2b12623b7c2c3858507e2495474884bb1c7e00c4080926b10fa200409781d31c3904ae16c8f030256026c70e44c18b5a0a6a095ca2f10e647ec79582d91e0618ac22384cd1c7e13040958f109697161c2c480dd0842397c01e823f002513064988edf006228bc43e88010b0e16141f89255097e3a442608f2e9463015c3964a2f9e5624c476f926b00624ca2095cf2b12623b7c0958a2f0942127c5188df7169621cc9358031031a38fa5a5cf2b12623b7c2e282d91e0618ac1f385870b1247ec222846b1de6037402b8e5f0e5a08fc2e8882294633cac4988edf0b8a0b64781862b07ce161c2c4802b120221cc8fd844508d63bcc06e8e5f047e010c3e34931896e3c442678f2f05b23c0c795812b0f3e1e642c284c90a123c743ba85170ebe35821f7c5870b120fba493c7cf10f1131e6648b4b0a8e331a260c10105f604ca1f7c057085a1082174c0ef08d628c216cd21f1cee0ba478883ef05b238fc26284c1098e3b7c78e8f2f0b8e387401783fd10ee23b479587ed854651921f7c5870b0a162422a8453004216dc25942d99e563874016921f1cee02642c3858507de0ba478892551d22040415182d91dbe117478e81d301821fb43fe812e85b3387401685870b0a0fbc1748f1124aa3a44080858907c60b6422d802109661ac479783f905f6102ea46887c85b317141f1921f1cee18b470e802d0132161c2c283ef05d23c4492a8e910202090451785b30b6e12cc00f83f90f921cb4439887d1de61f1c400840b02660b6441142e99c3a487c09589311c7e3cac9df8f1d29aa39dc3cf87990b06083c10a8585028e05044938ec307361d945b083751d220ba41b283e0924f05040a382a30c5a49b4797892711d647d4a4b8373079953564988e3f29aa4efe4989329899a38fa90fc5850b123546056864308b52ad635982ec92633cac0168103024612744988ab51dbe133c09787fb1182132479787a50f3e1e6410782150b123c740f687750ebe154c5be93f116cb1a6c5b24ab5805a040c1f48af507f124c60e98f1d1262132c797493183a63c740de802d02062ad40e98f1d1262487c2648ede9263074476181d31e3a04ac22e8edf2652483c18082fb10fa3a9c74887f1032e37dc47b89311ced2ad609587a50f32160c2c285890eaa15dc22e8edf0d36483c284850b10fa200409986c51aa23592095ca2f0b062ad42a1812b0eaa133426484b50996538c71f8edf1e223cbc08180310d46483c439887d1142200425581330e720bc418082fb1d4e4efc46988bb116e3cac70e885911921d6c0e392af0b222b241b394da88eb137c26e847508e6493a9dfcab509924efc21d8462a9c7133426484b5099638fc76f8f111e5e00c4907810315e904ae09593bf8f4a1e642c1869b277e2bb4a70c48b15dd4efe2c48ae882572ad4265812a819f032c06787c68257160c55a856f161e15c453382250b0a2c24a718e3f1e5628bc79785c329ca1c2426484b529c23b7c788812b24d6127c9df54e58b062c3c55a8543145e2c5437787b10b2253844668301122a1c72a71c4cd1569538626484b51dbe3c4401885c702061a8c97553298b0e161401885c7241e21f443c880111be04cc36780fb02061a742598f10a4771d7c7954ab5a47638fc8f78ab4a477083c78e85830b0a4ca49ea821524754ca63cf87990eea535471f8f1d041e085470e81ed03a64ca452e54df8b0e1614a6554dd8a8e2baaa6ac79f0f324e6e9368774a5d704cc8fbd2eb0d9d2ad68fb879f0f321dd43cc87a323ee1cc47978f1d0b061614a6a94db273653742a286c5156953767538abd06b62a0aa6dcb0f156e1b1458654d59e3a160c2c294db27a947de78e85830b0a47dca6a94dd0dca4f569ea94df1606152c58454df8a8e152458754dda3ee5354a6dc20f042a53661e2814d03dd535678e8583041e08542c28ab7156a151c52a94d189a607b28fbcf1d29aa5364a6882f123ed536617885830b0a4f542e68e1d03a6496c71f54d59e3a534ca6a54d789a638faa6acea705e238748fb8e3f03a61b6c532835b149d534e3cf879907921deaa68c20f042a07b290fc5850b12114c32b84551c3a18942d98e77003a3cac39682a31de60f942e2921f07f14dce0689372a99f1e7c3cc8dab8dca1dd26ccc035253d2c0621894c695ff00c48f78e3e95eb49fc0974a2fa99e28ba3efc7eb0fbd28be57a821b0b0e083c2c48b01145e36642468d5915fe28ea517c21b0b0e083c2c4848b0922352457f8a2e9603086c2c18587041e16246cb8dab091e355c51c8aff810a03e257ac5830b0e162457a8aff299e122c58054cf8f4a1e6434d4115822a12caa66c5870b0a03ec08181011c2e381435e84b2a9131a9408083fd10e621f443c884f10025222a65c3f124a9532618a8248a883161c2c49441280a384e70980dd1c01531e02b8420a98b1eb43b654c38ea206e41cd53df8b8a51b2354c6a90e760b7a9a0c06126812d969ef8b64a7ab297c9ea8a60a4c7498c16f54c18fe6180a99fc209267d52fe1b9829aa8c7013413053978e5e187a94dc6f1272d096e15e826e82b3026ca31404f813209048fa929b051a0fa445087c7095612a40ac80cd04b6102c9208861009d52f62f48422a977) (ReplayFast.packedGroup 6 0x6340318dcf0b0615e42c4840d0822137c02484611ae62ba42c78e3f991e05e2580c5870b122c02183c02f0b820ff443c88c311be21f43f88873114216142c4947f09563a2400680fb060e23be2308d70860f063401985830b0a23bc3898ea1060e11840a78d81037a36d624680ba998f068c3158cc71e6523be36682f1029e06f447780ba998f231428b8585198e119469f4cc783462314008802f009e17041fe88731142145c8fd809b088621d447188791186167466386010a0e160c2c2848b1b69374e03580ba998f18ac0278713198e063c7554cc7809e1c4c2d28517095603ec16c85851ba64a3c0de85510d8a11946634dd386220c5c73e40118976013c7698ee91dae16fc3518e1d1ba6145c1f38159111e2244453881f002212aa70ec5870b1217642eb8df79caa03747674287839e03b414380ba9ba718ac772451f8a3e14749274db780aa02325b3ce6101ba3bda5a5c5870b12398c06e8efa822b161c2c2811495ff044c17648c5918a12ec78648c58346013c79388c509a23b6c2df83fd10f2237c3518aff0e2647bc7524aff809e16fc366894f85e2253601c8246918b00bc2688eda917f161c2c485d90bae130e72e80dd1de1068e2698e3d1c72068c72142d98a2e51fa0d1c04f0b0e16142de82d91c76130c3588e35096600bc1fe801910ee23b40d18e33055f173415742d98c560f9c0ac91fb10e60fe42678e34855f0c7c12741a38eca0a948fe404f809e535c45f82af1dbe3874017804f129a3c7425c8f1102060b641fe887310fa47ec45087f1095623142d28e7702b2068a16cc2af05b23b7a4a6c4cb009d24c600c92be918b38741578edf005e074ca0d82a31e5522fe1578edf1c3a00bc02784b90996134c7888f1d1c7e145c0e98f03243e39dc79588698546149ea0d852193ee49aa23bc91511b10b662e28f2a855f133c02742878fbe01c20d1d21f1e0504ae02685e30821027e35191f72419013e0278edf1e5e027c70e820f042a161421a84c9096e134478e8f111c7e07b40e9812b1e06145c5b3412b89a238fc25b8f1109923c74031802d243e39dc79582a30c5a231204fc04f1dbe37dc2648f1d1c3a086c107821509a238fc0f681d301f203bc4d083ff133d013e027809f15fe3a9a04fcf2f009e00c471f84bb1e221a8c2e3812b099a3c741fa887911be3cac3af86cf06ba1b1a027cf2f0b8e0fcc09583fd10f2237c4988869093a1a8c15781230206013c36386cd060204a418184d9013e1d6c795409f87fa21cc45084a910fa150c39c87f107c6068c2b8828705b23c0c70e812b02aa1fc46e985830af2162404f809b129a2e445c087c70a0e10245a58ef2850f14840d28f03243e39dc79587c91c39068e2a18739025605543f88dd30af2387414382290b22027c46581a30a4223a40608f030ed60a8c90f8e76850f160c6c585071a81027e1148591119a232440388b70faa05fc293809f01ce02ea027c12b1e5e21a435185c707fa21cc45082af020612a40aa8123093a24c443e87f107e60f8c6e985830dde13642a1804f06021b1409482d91e0614841438477117708a4376c7b10b224b5438e44779b1a15cc5bb42878a86160c2bc85890ade15c45c98b87129e08a43d88591019e0a1a16cd21f1cee3cac70e82b18546506a027c5430b06161c095816b0e121a8c2e383fd10e6228408184a90a261bbc0aa887911be21f440091fb109e21d41f18dd30af24834367822103421ce43d482d90e3a0d2c0ba83571bee0b742188e911de611dc7818527243e22fc4378e771e56387440788db056218c43b0868b0546013c238867088ef1e642c1820f0b1211ac23b91dd19a6154e18583e088ef027c02484450b4e004a16cc1a112362444437820711ae234c04f84770c5e1112157cf2f10d21a8c2e383fd10f2237c71f82af11761b3a157cdb71c7e3cbc43486a31262171c1fe8879118621cc450882710fe0fcc1f1812b1ba61e7c3cc85830b0e15e41ae86c5099a3c7428b851b1e06487c73b82af0aa6088416c87751b5d0b6612081550dde12840bd8803115a1f54272809d00921f1a157c709025605ac2c1858704521ec428982af05b24812157c58702561ec41148dd30af216242548009020e05ec401880b0faa246c38e86ed0de2104c77980dd1cbe0abc1324db79c7e3cbc43486a30b8e0ff443c88df0d8e22ee91d8db690d324c479785c707fa21e446f8873109e21f40958dd30b0e15e42c28f1107e249547488047097638fa023c6a51002171c1f182fb117a040436786cd0442068435482df05ba152429283ab02a622ec45f885910d2203c9ed804726d924c679785c707fa21e446f887d100221cc42783e30256374c2c3858512623c441f892551d22090c35284b51e3a12ec71f82fb117a0404366822103860b74994854b0d9d4ca62c185870af216142c48da71b36056c9f480cf1d8722c43ec49319e5e171c1fe887311421a8c25581031c7e24c46dbc4cd1e3924c60958f2f0b8e0ff443c88df0d4621cc45084a50956040c4988f2a945f0d7c90249318a86171c1f9816b0f3e1e642c185870b0a1d7c3ba8db70d9e1b1c114835d0e121ec4902851305b3018ca00412b85b23c0c795862b12623b7c0958f1d145e3c4428b888d1d863cbc35184ab001a0014223888924d5223631588a5114e223443c84470006)))) (q (q (ReplayFast.packedGroup 6 0x134c2d3473d899a1cf249dc73d002223be2668dfe918b21fc91b4791848216f4a1b473d8f3e1e642d3939b0b4e004439e8e1b1c421d7c9368e248e7b169c0088e1b0072068c3cc87a3007247e48f78731009e160c10782150b0a389470381f10e2637046dd85471731169e0088dfe8b1f0c5412344a389462e5a26ac03904950046008921f009e13542de858f05d238a4120862d0b4e12d426584c91c76392471a83e90e79169e2c78011243e38a426a804f1c7a083c10a81ed0c5a0a8c17485bd0b4e392425c84cf1c7638d401787910f9224ec35583730eaa1d947158e3306260f322d3c62d0546090426b875f1c6a12dc71d83e90b4d163e00884d5099a163a319c7f30d01163e268804f0b7a487c2c786331ce639b41f184bb1ce20fe443c88df118a1a8c36348c5a43e49b473d48939cde037472546c78ebe1b1a406c7f307f918ce268804f097618cc40684d31dd1203602784d1097618cc40685bd0f221a742698f190d561f2474b837302260c44176480d809e17642eb84d316951e461f1862d048218e2319c62d048216f431983e309ae22fc786873d8d4618e694e83f88c6718b415182410b7a3b5c70e86331db5163e268804f0b7a487c25d84d30b1e39b476b8e1d1db63ba412082a30c5a18ce1f4875f0b4f1a8c915458fa43e163c73d871323de399a2c7c62d054600bc28fc5bd08f1135e1f187ed243a0fe226ac04f1c8613542e085bf09ae3b9226ac04f0022390c25d8f15243e39e428f85850b12163c22986250b5a1354772802f289a0fa412088230d564eec74a44d5a43e13542d3458f8022487c721858f005e3b9422e85a68b1f013c0088e430b1e0ff4772845d243e169e7918e790f3e1e642c1820f042a161493692871e661dd418e831107363b240f88e9506ea1d8c5b044d789ae3cca2c7c87911be390c25d8f150b1e169c9368f330c5f1a8c36645a789a63ccc4a68713062e3aaa2c7c94f1c85147e2c385890bb2175c5b3451d90fa1fc4a1e44a39b72151c6df4479a93e48741fe447388d604aa21ec3a32909012e4fb80c080230044266804a87df1764021827904c10c1e3b092b4850f17041fe41cf8072068e18e824682af27dc1fe404b8022013c71c804b099238d42e0802f07fa21cc8fd846b293a390a025c04b002103c63e384a31045012e02785890b0e38dc06e8e271602375c2648e350096132c724404b8b7e010c13c802707fa21f43f280ef00e100460278587041e08542bc85890346004471e8e391b8a07b472483e7013616fc0788e35005e0ff4439887d10ea209c8fd87e50fe2238c174804b088e169c3178633050e38dc06e8b011c4e375c02181cf04f21f1c340807304c6055c38587130e1e1e440bd42879c9238f471a85bf005e0ff443991fb0136083c10a81ed009611ac221404b85d216fc01783fd10f2237c439887f07ce37142c385790b0a145c28e8e3b07e2495471582430d4a0a1c385870f104618bc21e88db11660c1c27084e300961042183c5830b0e16246cb854716fd0ba62c385890bb2175c71380dd1c6d0a1e35286c70ebe390a083cb6d0a8e3592078c4b71c76145c10d820f0b0a041c1438e3707de375c07c80f0850f16142c4846b1a95041e10d820f0b0a162421484351c6e375c07c82e88023134400840f181de285a008c8c50346013c3cf8799097600441f185c1005e03c40838efd1e121a8c1fe887302b2208c3ba84651e0e1d7c4b641598b0e16242ec85d71cb203747754107805e013c2e083e30976161c2bc8589013605646e88f1908f2243c143887310fa21d443f882723f61f943f888e3088e11140e7851d020e0c1c77780dd1cb61764021949104c2501430286030de219940a9870f0a3d0c1e2eb804508e60c1c2094159805e056426fc88907f911e602785c1097637c458083fd1dde21cc8fd945a81e312ec0788efd0c563c52183c60500e61c2c387943927d10a1e2e0803f01ce5144083c27b23de3a8a078c5a50b3a23140d18011005e013c2e085870af216241fe88731142331c6e78f09060e37bc078947f094a12ac00680090216041c1438e5901ba11e20e7c02f039e03b405d44798436083c077846101f210e4509428790e6209c017827929220984143944b01a24eca083c5850b1223ba078cdcf005e17041fe887511c621cc413887f0b3a161c2bc85890e7a146c078949b1dd6037472c804304f2524413094050c0a514430186f10cca054c38780e701da493a078c51b0e7a373c01785c107fa21d444b887310fa169c1f185830af211e4083858f0942137c067809901e1163e2c1858708c235f226fc5870b12128474480131dd6010c06e8e5881e3199c6e785830af211846a085071b161c2c38788db11ba081c31c80f10d22126a083c8a10b4a041c254815508c235042848aec88f3199c28d873d005e17041fe887911be21f43f88873114221fc2d285450d8e1c2c38788db1126203423c858f09be3a42406c0cb1b690c1e0d18cc71e12373c4628011005e013c2e083fd10f2237c43988a110fe169c2d2859d07c615e4031818d060e1cf428d8b011dd639dc3338e910942137426f80cf08c220342a286c70e1e236c2c7c58f040d20362c185791a822bb42838d8b0e261c3c0be8791901a1e42748c5a50b3a52c2744c4a108121f1a6dac02f0a8e36d273bcb011dd6) (ReplayFast.packedGroup 6 0x2d9a6ddcdd90bee24ec3e683fb06022d9e1818dce8e5337641f180cb1b72243c43c88df10fa21cc2fb893b0f9a00a40208e570e522d2c0e58ef1096a36d43518df7020e36ec1fd82f10602331c198824d16ce1e4415e8e6e9b77395c0658db90bee24ec014816b02ea331c182833106e21c2497d83031b7537de1f1890f10e6228442782fb28e20fec0b68dd083972d2c400884f1bb20f8c3e681231b9a161c2bc85850a8613641f8849d24aa1cb4083824305f6070e45e92fb07f61b3c16e81c30396011c2a593288e53395c6ec83e3019636e4487887511c621f440088730bee24ec01480410b9a12e46da84cb0e523bc46f68175198e0c6412780171bee05ac1b88331020d37de45085850b12090c35582d910463bac312845a9bdb1f346f6812e8e53032c6dc80410e121ca4340827b198d2d9e2c3858916cd37662c385891bed374635582dd09524fbc37c93008f9b040c08087cd1b6a1af40834dcf998e36ee1ea8a318b0e16246e748bf863e32d2449c6911ded1f362c3858501f6040c2598db48e5b161c2c286a30d4a36d492a81068197032c2d585a1806a092a065c5f71462032c08394df0b4236d4663893b1b322d2c18087130e5a49f4767472d8d46170401892fa819728c472b805504321e8c16a80cb068a09c20acc84f0486208c16f8625297d032e5188e572576032c2d18b4b05f6168c5a585bf02b1168e18c8cb482b3395c3528e4f10a621ec744930b1d9d032e2fb8158808317dc2e885d90bae01046dc8a31019624ea2d0ca311ba1032e2ec85d7008236e406582f10ba24cb465a85af16960c0417d8cc7020e395c19882eb003e5252020c5d70bb217dc020815980222dfa020c5d70bb201045a58dd901960bc42e882fb020e0564174c015048d056639694951cad041e2c385891b7501062eb85d90f9a38740158dcd0baa165c2cf85a10b46161c2bc858909a60ba426584b907fa22fc6da88730206228425484ab0a2e146c0ac921f008205cc0b684e5116a203c01f87c7013a224a020c1070bb2175c25c8db5099622fc2cf8dd909a60ba408187cd1c3a00ac2cb83fd10e62284255851b095221f43f288010e5237342ea85830af204bc2a380410bf62c32083c5d90bae12e46da84cb117e167c6ec84d305d2040c3e68e1d0056165c1fe8873114212ac28d84a910fa1f9440087291b9a17542c1857902d6142409781bd008217ec083404180ee01cc1118041007e3b0c2724dd98bae17642fb8cc71cee2d2c4b685d70bb2331c73b8b4b04f61f3470e802b0b2e05d426584b907fa22fc6da887d020620043f2812f03a651023e6c5d70bb21f346638dd91cef032c2fb830112751f362fb8e910ba239dc2eb85d90f9a37662678b4a8f9b032c2eb83031ca1032e2eb85d90ba217dc3e680cb1c3a39dc72b8e891b723764748c4d10b4d3a260cb8435006e36da6ecc0291bb13a1e08184a9026612ac36686cf02aa1c3c39c93649bb3175c2ec80cb1c3a12dc6da85d90bae1f340658e1d0ba239dc7288dd91696165c70984c9117d39de2c385890852107a728ceb5062a4a1a709c1d50ec6027a6ecc0cb099e38723acc319250d032e6ec80310bae17643e6834b1b9a17542cb859f0b42168c2e885870af216243ac8b4b07fa21cc43e88a1100239dc06e872d160200f46dc8e511c9a537c1848db5020612ac25483fb026a1f1c0d0815509ca05cc70980cb1d8539de6ec80310b2e1f342eb85d90eb22d2c1fe8873109e0d2c2ea859f0ba2395c72792bb1b72394474386b306120bac00f82709ca300c41fe88731142213c08083fb05ba05b4196885b097222cc6da84e50951393e19283311d0e389e08082dc8eb3376401885d70bb21f342ea85d30b2e167c2e892fb0e1e17ec3ac8e570e5a2c0401e8db928a203bc5bf475980620ff443c88df0d9e4bec1a58dcd0b0e15e42c480dd0eb2236442c8bcd1d0e0ca4182833117852f3601883fd10e6213c08082dd27b60fea3acc5890b0e03742c287390eb22f3418a8eb49b9b161c2c48dcd01ba371a6ecc5f71275374672b80552929373e75a80dd1ca1371643b88ed0ca136ee74380dd1c991f362ec85d7198e36eca6f8dcf1b721f340148db5020637126dac5870b12396c06e8eee8f9b1f342fb896c8f9b17dc3e68db50b4d1f362ec85d7198e2d2c3898dcf1b7209ec01481751b8a00243e680729b9f17642eb8cc70b2e167c3cc85830b0e1e8c2fb8dcf1ba237645a587310e26144c21a92fb1c3937666dd8db505d2133c70e94df0bae2c046ec8eee9c27160c2c48cd30996151c45f4dd99b9e040c2ec85d7099622fc6ec81351bdb074c5bf4dd98b2e4c1a6e8cdbb29be175c5808eef1b6a0ba46e781030bb2331c2cb816b02661ff43ff8879121a37445a584cf07fa38726e8c5970b3e519a6e7c5f7127600c493e8e1c9b7717642eb8cc70ba208643d183451b6a0ba46dd8e571b9e00a495d8dec9b9f17642eb8cc71b6a0ba46dd8e5704321e8c1a285d1257636d417485d70bb2331c6dd8e87020236e46e2c1750bae17642cb859f28e204cc70e87ff099e2434a338b4a9b7717642cb85d10b0e162406e841f160239346ec8429020205d41fd8e1c9b73161c2c48ded01ba37626dac5f70e7b048c39e4cc78b0e162474f80dd1c9d2dfe2c385891c252d8641387da942f161c2c494c692db)) (q (ReplayFast.packedGroup 6 0x1b8a0bec18103ee05f2a57c1fd03b51fce34087f307e952b666a89f5091a3382a53c7310a2552862a18466937326fc4dc949f891626f2a4cc36f011d524653981291641523618a9232a90b19346a354798ac21dd21cec1b9073951de030826ea4a3494403b54678c9a303aa32c04328a151863628d68a8bf017c2758424a8b70e1c17654578f521b1438c4c3984a630e2a29c299289b005c00e808ca8831bc40a9924ea87f0d745ce47d78fae3bcaa1cc38b053550de1ab835f173d50ce5cf8baf06ae29a2a14c10f029d507e3629188a8331cfc93853f7823212ca061c6f10e3902fe0618003017d31e62468c78a7d7494448053d188ee1c729dfc91511f94eeea3b8134a76708bc0f5539b80621a942fc5387855a0fba9b6c05708454d969518462a6731a9408082dea65353041fe53018fae0fba97dc135001a030295fc10116954aee00e8298a55702a414c528f82b221ca92ac2a528ad4916180941ea47715fc9d952398aea4e1a41ec2a3107948462df94668d8f170c363406d84ea01b28fcc5bd28bd3cbe18194689e57170ca4c4f1d804e529a788c5bd293d3c0e11293ea92730bec49c4dd9844a376265ac54719693bce2e0930a9de300b4a564eef805e0ff2775c5bd28c13b7e2e291fc9d8716f4a504ea787a650ca748c2a128313a261e992449d0f1ec4492428d85460a3273bc279292115661d593f6846708cc2ac4e6f8ac64ce21fcc3e307f1242e11c890a9cc700d48f64e618f764aaa72fc00b1cbd396e2e089009cb3301c2468c08851b0264316828c9caf14a422c4e518bca179c3d3425b8bd6096a727c55f1c9d0cae378832a9c9f12b4726c1af0a79392e31d845a9c3b016c10e4e138922350a702c22f01aa0872700c5d904c137de9ba82ec9bdb162406b821c9bb3151c2c848a5918222926e8c67b0b71373e2ab844919c61654104820d0a7e1e744164dcd815614bc22c4dc78f2e1e743ba4dbb846a247c67293f89b73067c1d187b1044a151c2c888cd1192232c48a885f10261c7c92082fb03b533962c28ce49b6b08c41f04cb5834232d26a5c22503b532d611281dc96ff1ec49e84b6788d635d25b2cf09243e39ea5a5c6a505b928c62c385850a8e35ea487c58716e5231e2a28af28f9b040ca3c472d89163172394c10302023a2a158c5870b0a1ac425941c3899e17dc49d82b1038612e40658ed70206072c6f5802905b23a740ba943f0fc21ff40978e1103a6132c76d42b18386173426781cb1bd609ec1588e9c8387070c39486a70f9a09ec2e085f7127600c408183fd10e621f442788010e5a231c65a8d9905e23a0ca148e048f9b1a9c39481c30b8217dc49d85cd0062040c3e683fd10fa20042d088c79bce375417e94288f9b00ac06585c128a650fa396c1030d560bcc1fd835305b91ca616c81c30b8217dc7038011005a040c1fe887d100217343538e9903a204d417882488d4f173418f8248838712e470b81c305b23a8a1f8c8ad12210b662e682b1863209220e1c5f7002200b406585c107fa21f43f28801056209ec0e142b1805a50fc0e1cdf1196a22fc6cc82f11d763a2c0e8923881431ec49ee400b8bee002c0088e00801739840e18e5b01960fc472a85f705b217041fe8873014239742658e630d460ac472c887f07ca01043158823001611ac46342b181960f94020921f1c961e4473040a181960fc472a85f705b217041fe887d0fe221cc45091fb0386396c3948dc70b0a162415880a11cb2487c22a8e4b0126398470082a3242102862c185790b0a162428b84a71b0212ac6b88d3f0b4a1a9c2848507088e2bac6c280a104521ec423a42b187e217dc72a82d90b820ff443e87f10a8638040e98e011cc2119490f82b11c950fc60e18e5b099e398c35185bf0992397409180cb07ca010410782150b0a16242fb83f11cb2487c7258e0103da09040e9872d08a6189473082a3295d1cb63d287990b0616241ff8b6516d10fc62c2858908d6145c6a593f11ae1070e0e184b71ca9070e06583e50bee170416c83fd10f2237c43e880110e6213c2c3858507e249547268243093a1ca46e38579096a12e472e8e6305f61a940e147298b0e161408181011cb6532c72642d9806224ea0e5c5cd0b41041e014943e8197032c2df8b4b0b82133c6ec40cb819636e42fb893b0052161c2c481cb0b9e00ec16c8b4b099212dc6da810702ea331c39480dd1cba0fac5188315049d1ca67788e5107d70c0c709410783964a1c0e584b71b6a0fac16c8b4b0e5a17dc49d87cd019636e401482f102661fdc3ff884f1142243425486cd0e26331c182810705ba056c6e842d9899e072e16c8db509720b646da85890b0e1ca406e8dd907c6032c6dc890f10f2237c43e88730bee24ec01481cb096a397216ccdd9019636e42fb893b0f9a2d9c08382d91bee2d2a16cc4cb1bb20f8c0658db9121e21cc0208b67020e090c35588230c4a16242c3872901ba21f43f888011142213c2fb893b0f9a00a42c28e5d1bda0b640ba816d1cb2374422d812901262dfc07780ba96cf2d9c189938e96cf1ca41f68dd907c6032c6dc890f10ea225c43c88df10fa200443988a10bee24ec3e680291b9a15e45a581cb0e5a12a42558dbb02e605b45b392fb241a1c3c38581a11d0e139445a88ad101e232434680eb0b22126a5b3c0cb1b7217dc49d8dbb02ea) (q (ReplayFast.packedGroup 6 0x209c9d755e18ec2170c329532da65a16ac92955df8922123c66955dd806a015404555db942635042468d3aabb3547ca1d882c84ff094c061827f106a2472aebc6fd0f4d28be113806b145d52a605694a8aba70184ae943cb87961df28e9c6110c1616e2139d1d304e557560e9809eaba717d421153ad871a4eb2ae8c5b30b5a187a9d1cb2100d6296a35cc19f27464daa35ac6b90d6a1e9aae7c4372689573618a8090ab9717ac13855c98442088c4c155c795ba284c0358bf8ab8b126c357c89910ed1ab635786ad0f4d570e11183b3016e0772a8ac7492a292aee0688abaab831efc1b68614ab7f1bbc38e436986d24d3aa72c15529c9108607086830842121230ac3c51b69183e30786150e8156f620a93c0ab77398c07c48c189ea187a03bc59926ee02fa03ac22f01f1000603b800100e9154690788c10aa156e62e388bd0d4a47daadbc14903e556d62f887a6ab67394430c55b18b5a116a210d2a30595016e02d8420ab5f05740cc55ad8116014402b8486ab57015c04546e384460ecc05b86e2ab5318fc22955a78db61cc2ad2c5730ef9568e3ce87930d35568630686130e81567e2b9959d8dca1df20e1c6110c161d0209bc1c3009d04c609b80050261566e0818101227936ce6d98dbf0a922e3a036c02900d93cbe2e18f2e9e5700b479555078e02541aa74c35729d11c7e380871ea9631c14a5854778bea51da95bc3c3256d03c61f480f088eb160423a42ab8abe0aaaa3dc24328f55666312829aab2f358c6af854716d556563d88590ab2748741fa451d8a3a0ff2ac8c019003e0232ac7cc6918de122c6384185830a0872ac6cc731a3e0e9c5bd558b906220229b6c5ed08f64db2ac4c0552ad523064608876ab0f02ac29981baab0b2c8c5f583a717494be62e3803125f21b42abdd57b1815560e3f888f30b31560611d925697df06840cf8bee8bdf17bc136557f82a60554684557d83a249527dbc34705dd17962f28f718b961872396cc630e5a31827afcf7104ee3d7a7a4cf4904ee3cda7b2d0d71f6e09dc7b250d784f609d486b4cc18b9637425d3cbad19822e9aabdcc090916301a948c8f725220a32abcc23501f15476a8e8ae2aab355646a15577967e55d62458b36aae708e41e392b28fa301343e855718132074c05d556f820655b62e383faaad717bc13755698bde0b14137556790fe11ca7bec6a30d4a3df236bc6a30d9d06063ce87970eee060436b92daaacb3004ab1cbfb09162ffaab0c47b24914946480802b24a14356022804321a9557e01885f8aabb17141fd53798c5a0a8c04c9379017953fea7f85129a2f06840cf8d1690d70d5c435555b90ca21249b94d4b8342151c6a55559891634ea194c6f1065133b60d0819f19d90ade14282b6a77f4efc34a48f591ea1a52aabc6dd0e6155562248482aa83082c10b80f889c31bbc270481990321daa1bfd5411b1d0cae19581fd06fd554e2ae87748ad715ac233411f823e4f5aaa8c04d04c5553e0a681f2aa9b0534a87520b8f52482a8efd1df26d5548e17095230731552e1d28b5a8dab1e743cb86d4aa9307c426681eaaa3b547457052078a96481aa63c229298d4e869d08d92a8330f3ca0c5547825252baaa2c5ed084d513ea2785408ef71ddc265877aaa871acc175515d81ae120a5b3d15f16ce4572aa0c48b1aed54fe1ae950a9a171bbc3788d0aaa7b0084176553b8bda107aa9cc2f72255448e8b3906f05f6448aa9bc1a1033e34b2a9ac5491b01371e3708dc6aa671714a2855318c76115a72cce59136d488e3d2951f25de488aa97c015002e038aa96c63d053154ae16b92aeaa5302a410e552782b653b2a90c7a92a41549616a9240aa4708441a2552187664fb48efd1df281150662bd94191bb1541636287b12a0953b62a381a123b93c0e2a594ed1e05547e31e8296a8871bbc0aa94430e3954762458adeaa37118c63855198bca187238fc3630e3d21ae0a986f119450ee643583b882c70d141a1816304dd4aae1cb92ab0731545e3d681290a9652ba647c155191d542e3d482252a15545625784490a71544e0948ca2aa231f8c429550f8ae207caa86c79d0f2e1ddaa85c3b12a1552be1108591119a232c4038813295e05eaa85c54b0d8a5416a8285909ba3179430d45598ab20eac0cf93a28cff19fc6e855098aca242aa83c2e506891c7e17292e88e371c7c3c1871aaa0b2334465891511d21c643c392a0aa070a1465b5235a46a4f4a40cc81903b51cd639a93a6aa03218440e437d8e760df2903d207281153fe25b84eea9fb173c2e691c69947510c38c4ca199461234650529b82a64a6aa7dc167069153e625a85409cb3162c72c54f784421ea42a594c5a40e5312a7ac7970f420db439854f1892253c25efc15302aa2f7aa79c3670e6153c624589cea9df08a411389bca9db492c2c853ef8f6230ba9c9c3bf078e0bb237cc3d10df24e4c9f754eba46a05faa6dc15306ae536c06154e982a60caaa73c225264b0e9c99254e58dde1392a71c15302f5476611091d902f552fe37883570e39323e647817a90b7216c0a994bea9b7480c0bf51838eca1d848c154d7895a144aa6ac1030951531e3d8817f24061c62a5fc80b02fd52c60b383468113007c04454638bc6518a8ffd1ff27dd516e08d945a9983122c5d546e3834233049d341f78e5e18820c0c79d0f2e) (ReplayFast.packedGroup 6 0x137c2c0857f0af6103425283ed1b2e367c256855d29550fb6252840d0e9a15fc2bd83ed1b5e22043118d7c87db13dc27a859309be13cc25283ed094a1d34a6b840d09be15ec3ce85390ab615746c644a58e9a15f42bf857b0883222c6d3440d8e9a15f42bd84af09e635743a684af09e616042bd8d4d0b26137c257840d07db12041f68748881b164c26f84af09e61104206857d0af21e5c3ce867709ea12b4ad985391e023c3c26484a51dba223479444af8e9a137c2208593081a16042be857f0af625c46d38d971102141c6d686c311321e7433f84af113e15041098482913315fc2bd874d110216046cb857d1b4e137c240842911323c6a440c57f0af61d3426f85811b2e1214655857d1b4e11042c98c7d105a120406d80df084a16cc2f48d7d0ab64cc4693829d110239d263ec57f0af616046cb857d1b4e25c43ce867f095e14e44b2c55b1af92266220840d085e10c444f8edd1c4637d23a6c4f127ea15542be857f0aca35ea3a4c481105a139c20e82130a82153e3a4874d0b71137e2a784f10a9e226426f454f8af615fc2a788991af9153e2a793f49133226422489650a9e15fc2c0857b27ea365a4b2c4f3113213c42bd84490b02353244cc54f113213c42a7889911cf13cc30c48a381ae121a44cc57d0afe15ec9fa8da68a9f15f42bf857b0a9e226445185651b4d228e2c0857f0af6155c2248d96913f10a4218842f1bea3b74787802b1137171c4b248998a9e15f42bf857b1afa15546bd46198afa15ec6ae447b8f4211ec277454f8a9e18642a7857d0af61594445c4f31ab91bfe02b88a4888716042be857b088518662be857b09e236022a7c55b09e2137e27984a78af6350224cc5e70dfe16e2221c4f11b3511062a7840d0886137c707854f094e103422184df0d2216042bd86191da2110444588971a7a126230cc54f094e103422184df0d2216042bd8493113e22743f888e70c3237a447b8e6b0c8602b444c85d92946394a44cd1f904f2394c447c2bd28ed18662df843100ae395c79886010e263a6a2a7c4c90c32110c348840d0b0215ec2a784b71e161294451889709251866206844309be37ea2a7c40d1136110a253c40d0886137c34885810af6153c76684a71106124a2a7c4430d2210342c0857b096e226430c44df8b7e355a221c40d088616fc77183f510e621fc45084a7094a3bd478984e71aaa12d478d444389be10342be857b1c3e223c2218f0508ba3c8426884b71c823c4c0e9854f0949223e206888f114e3b5244cc87f1142129c2528eec910722644414881850a31f226fc4df0b263c944518881094e3bd42148f169e4b3b5420644df881a16fc2be857f1dc6387c01784df12ca0ff47828f1310e63c9443f8f21094e14a477a84e71af53c962df85431e4a0fd226fc02f09be110a72bc03500ae174472b4f31832e2292796c30124213c5e01d84049dcf225c4454ed5894a12dc7894619912a124a2c9c5cf0c32383c2c984630b963b5276cc2a524493b5676e85810af63b8c3488493112a21fc2538ecd113e1fc441385ad0b563b546f488f71cd602b414c82ad057a0fbc7294ed5806a015c2188e57a85e13dc0464d3d81ca03bc6f480351dcd164e2e586191dc610342bd85811a7a125444a91fb08823b4444f87f1114221fc76c85ad1dba1a442538ecd0b2637a447b8e6b015a395c2528ed48b2710c46a08d4326da164c34d4d3d8c323b8c2c0857b01ca03bc6f48d3d1dba1a4401a8493112a21fc2538ecd1dcf10c4ad54d3d81de37a4072857f0af63b9c69e8d4109fa023a773c0ef086e37a276cc6191db2172c76e4ed98c3237ee2068ed91dc6226e2c0857b0d22124c44d88c30a99186620685bb1bf63b9c1fa88730c323c926abcd571e2d3c96439887510fe225c2538f171e263bd42738d551e373be422f84491a913c5e2c0857b0d22124a6aac57d0afe15ec6aa85011b4d35262c0857f0af635242808d969df315fc2bd8d3d0a0235f2773cdfb081a16ec2c0857b1dce00bc4b28ef907f93b9e7738dfa9df321d444b84930d2212d47894ee78b7616042bd8e1f0d22355c24944438b0215f42214e238a523c04480887323f611047944dfb881a16ec6fd85cb07ea21cc43c88a1118612942a68f0f096a3c6a6fdc5cb1e5125961fe89650949355e35783f4914b00d404644a58d4615f42bf84a48a9b15f42bd854c8c331a8c2be857f114212922a6c75f0a9911062c0857d0c561102206c40d114a3b9a253c5810afe50c2206cf311c8e00c4af6840d0b0215fc2bd887310ea21fc44b84932bd23cb421784371bf5103620684a70b963cb2253c57b0b023cc47238031081a16ecaf583fc881b3cc472384a71e2e00c42c0857b07ee21cc43a887f112e124c343840d2bd23cb2206c57f0af6103477c85e909ce18642818d56881b16042bf840d0ba21872221c09b0885129e01883f712ca129a452ce231e62391c2be857b099212dc7928f1703a6129c2a7c8a50a9d129e2be857f0206129a798cf312bc9579e3e092429bf737ec77c8045081d3cc671195e71bf600bc2c0857b1e6249ac43a889709261a447318f2cabcf00e42c0857b2bce125444b88751cb647b479655eda4d63cc2af5c875112e124caf4c6911e61579e0778e22abcb134477355e38d560b72223c62b088d512e0138070a75f176402188732896))))) (q (q (q (ReplayFast.packedGroup 6 0x4d5e06393572b854fae1de8db4a7cf1eec1df83e09e6300ac79853ab8f361de2699c5811a654a762e08ef30bae4a726ecc7b11bb14e4e2b3877ca6234c44aca536d8ace4fd2998c3bd08114bf61de823125f94cae05b80a0a64f0d641af81dea5c71f0c30a43c187824b8a983c79307c134ce3378d32a5e70d049c992b2a57708543d352a98dfa0d0a92ec8271e5122262358eef11125272204c1ad0729043608683f710e647ec45087c7088a1024a084f038f5a3c0a290c02f0a4250f26bdc2e106860d043cd8d7aa46b1714480522f8b8e5142912c5c50546195490e89009e634fac0394f298bc65542793c31f1e4b49b40f94f238f361dda102c3a904093c862b7845e9e3708241f04f1786ba5002789c23107924aca63cc3ab18f13c3e3d785ff145d3c361e3959c8913038424445b18dfa0d0c2d88162835306a409e81ee9e1708c41e281ee90bb08a4905885d29d13c165cc835f14cd3c0600c801703ca06ea77fc3ab23bd1abe35784969df31ed4ad34ef58156116a776c53109b13b8e0a9835727a531e63d6854b23bd275e4eb8c7919053b7660a848d18513b6e617835d17a13b563dd94929da30a6414a864107313b3605684628df717c437d842696a30fe40178b509d7f169416f4ea5ab26166274dc0d701a6115a746c6a505bd39d60178e738b82176499441c1838203fc09a4d2f86ea34bc1474e6b891a2be272ec15529d6539272bc35f02aa48d4a724e538cee5512727c431278123ee47d869484c71a9417a82629c834c1c0984e3d9746272c0358a8a9c471c14a7d46338c66396a20ac4151145387e11b95ae9133462444c90149c37005c8f64dfb8b9649726fac0ad0c860a626f9c52d2b510da637e83689bd3054ca2394e88edb0ec4362876c9b5f067c1d581dc8b271efc2c9411f823e485a6d6c29501b657626d3c6db0ee90976427823f0d4a040441187c704ba2d2a6cdc5b50b5e187a29dd37505dd12c63518103283906ce0d984b10a75203e1e88153101d365e5768d95a9c22ba26bdc2110731211642088449abb1ec4a934d578e8e49ba6a6c5c128a134f612981fe9a4f09b413585b32575226615190fa865746c41519108856b0e9419542018f7e22620ffc3a90e760a1415a81ff04020e049f3832c879715d41e54847852a0294a9442b587520a1439d82b5108e211442c886127560cb2671c5b30b6e0bb40b14cd799ae077c1af8bc899af0d641ae8c0c995715a49fa4c7d821a578a63bd03b0e2640fa4fbc7a12b120d1a4b8c02f07fa27dc05d49698b8a17042e391d082af055c05f49658b6616b430d493f8dfa0d12473c2e3068122e69c081ea8f9700ec2e7840484c31f2c130488b805a0744060478d8bb2180a3a6c727264d14e6316865889df0fd497b921084c7176419382770c0a2384413884f04c6002416e44c38e9a013c49d84c31be600d491982f11e4649f412585bd1db6173401882871e4e21e429c88df0d9e48443b08ea5291a3afa261d27d1c3603bc1078063043603e410a874d0e7a07b449d8029098613bc02785870b123b6c1f185c11cb65144439887d04f21fc472e878d01ba10e449f899f016a1f1a3a6c5cb24fa3b6c70d802f1cc637cc077874d10fa20043f8878d23da092401c82f11c7a13bc44580b502691d3693e8edb0e9a386a44fc03923d9223612080990f8d222e17883e309de222c79385c70a72483c439887d10f2213c40088df026604d436681d11d7e0c2c18a8e8d1d4a0d5c5a5488b89de0bc4189831f1d1a3afc12181d1026a1fdc3e384c31cc637ca3e8c23f0fa122062478c768f1b02f4a1e809b1ce6487c77f47858922304a3a6c3f91e451c965a889008987161c2c48043008a130a36cc90110fa1fc491746b19dde4bdc36b461987661f3a277c103020213ba29cc6a50d4613be74694df1e1912be3d694c4895b1a8c25544a794fe2cac0948bd086570d4416b86f10e760cac48894568657215c42f832a894b152c112931688a31d9c3c48694888722e4457444186da4aa2206c6df0da616e2101c225265507ee2bf857d0b0207ec10184431b29080e101840d083f155c9fa441d8bd2107a206c20309e23be20dbc1b70a710fb61898398840707ec10185810af615fc2798d96840707ec2c0857b1a9907ee220840d07da07ec2658ce283f70fb42068725095e110425687970f261e543c681fb04061e142bf857b1afa25a435f84b909ee393c252847f094e114420e86e70b7111062be857f0af61104257c7c5081912b620687c50af612b42be840d0f2a1e5c1f686b10afe369c23f84150c3112b61f686b1081a1e5c3c984a50892220472687c50afe15ec6be83ed0da61b6435f878d03f6080c3c2857b09ee129e5bb8aed1992362c1ae9512894b1204257882c88ff1294243440d91021d3444588e7111611fc256840c88ff222c3a68449094e084c23f92f309dd129e224888b0e9a22343ce84a7090d22364458579095a14f4108847b0f4e13a4243488b91161d342bd857f0afa369c1f6888d1df122661b38db4911b112425c840c91171d342bd857f0afa25946d3488189960fb23a4c1b90ea20e622c9c36f046e0f82277c2170af21e9c27784a7882a129a277c4ef0a6212022a0c8eb28dd14e60d9802289bf19dca8c44af842611f42a044a5842e13ba206c5390a761e7466b43ed8e9a) (ReplayFast.packedGroup 6 0x37f479981752ab956e60ba8dfca81f1a9495f85c7241e55b443c8357281d5406a8080310056375aa80ce35005237aa205c031081621c20a7c033029d53766fe875f1bf153662f5861ca9a337ec39e5445864a0baa9dac5c1263b00c472052b5806204d493f83f6a51b0fcc785525b8b0e1624217841c9e17528408a4e958d4a580a70ac5870b0a3a54a658f149b0b1b3c2d292669b030becadc4d6f8b9a1acca0682ea9a7f377472d8e84921f12cc00c91ec90171a9495a44c7822a150c2c18587098e0db41b5858da636144a263d287022a150c2c2858904924ed41234455809e04dc0fad3af1cb5045622a81f50b0604549468cc888ab07d42c181151992150c107821529b2587a08ac2f10a86115408a928709b2496c2e5873c822b1e643cf854308aa1dd4b0f82f1041e08540f6925b0b5e045222ac543098e0bc42c1858503ea36042c4961f16ee1b84936824f0b1a005c00c84550562385428b8e168b1b150c0e9961a898f083c10a94d083eb150c3cf87990b0a202c6b7961f121e3c2c98e84c703ea2dd4094877504521afc36d8d850b1a0d74a2241f59ade07d4b0685471a7d534e1e780d1299f54049b3531d9ade587c946c543299d3c2ea6e8a5c9adf150c10a8d6f1b5705347854d6f8a8635ba6d3ca2d0a8a28926c1c043019535be107821501221cf40f6480b9ade202a6b8c01d011535be2a182152639202e40581f52c1a34fe168848d1341202e2c285471a7d07d62c281f5037a58344058d831add34fe2848d3e9adf160c6c4850b1b1635bcb07804e9adf142c28486209017160c6b781f5037a3624637961f2c26048c2a1879f0f3236ac263880b0f5e369c6c5480b8b062bb46b883ad0442161c2c18d7d02aa16146c081a10f3e1e642c4817b23b2202c008891b0bee56fc6d395129ae3160c1ac8c089adf07d40de961483eb58642c181f52c26048c6b7925f029638848f680109adf150ca6941f5ac26048c2a1879f0f32161c2c285892c424a343d9848b1ade35c45748545045235e41e48f130ef207d41a586bf288a35da946c5830b0a4a34b0985430f3e1e641e484d30ef158860a09612918f231c57556198b061614b068d8316ed584e2a1820f042a16140f6960d1b06584c2a18215041e07b42c18b7703a63624b0f879f0f321dd471096190d22013ab0cc543042a083c0f696192c3f160c2c2961dac3a36346c0854916ed58766c38b7d0a8a2dd2b09c543042a083c0f685830b0a58749468e4324be584c6c3864d16f958762a1961b8b4e1e7c3cc87752c331b9404856158b0a5852b0bce9505f63cca6c3c5470a96361ab0acd832c195846b088cc8898f160c2c284c6ac2731b42a28c74ac23332c2458cc4ac1f17fc6044d8389162de42a38d82ac1b160c2c285891ae235cc2a38b70ab6712cc76b5523808601140654a318d461a9476b94df1d09243e518890e9ddb14b47764f1b86c23c6ca9183450f2656ca945c7ad0af64a2c4948923122a235c346871483231efcad9893e830b005c00e80a9010e06440c243ed863e0fb2b05c7c30d69582635285c30ec218b4367890523ea213c697560781b6037c9d85605860205d425856038b8e1d7c493926aac030ae43c49366a8f31d14a3c55e583425792aadc2852ab64fb22b1c563035e580270ec05f1c391b8e2a486e29b571eec6d55601845e07b2affc22d258e07aaafec0df004556d62b7877ca93f123ca4f4885910a1042255c103095556863a28776909b213448e54638e72151446b88c9283918263d087970e61181e30485970c0d20ae2f695b48a4720aca3144e1875e4a82206c4e10886148a00dc01b0819153e00d854e8933006c24c41b7803606da45cc01b11714e0600d93808c1f006c30741c38036070aa3ec01b2b41474e00d91d28303006c0c0467f803619fa6ddc01b1b754fe600d93f8a7f7006c9fd53fd80364ff29f0c01b27c14ec600d93b0a6c3006c9b0467d803619f29cac01b27290aae00d82aaa5b7006c96d5261803649823a0c01b0e81479600d91e482c3006c0b040238036008a2dcc01b0b714a0e18088df0ffa4a0a3f6c7ed28fa1b1aafdc4492bd957e6217861c9217155c48555278f7a549a938c57f0dde49c490555f787c63bbc0179322abeb214c44e8496abe70404352947aabe357c42315207844a481a781c2251e0522262e28888a75f09d49d755538e8a554a911c2c12445387e1b28e1e88831efc22048e782be239aa8ac55b2a29036600d80d8808f15f4023544187a25102903c7ad240d488e31e9222aa2f0ec4a8b46f98afe1be291dc3d12475482e110920aabe3119c2b1845aabdf171432855ed81ae20b2af5c56f26f557a62a388d2a4d313cc93455e58a924ea247dc7ab11f5578e017941aabb30a1488355b384160f8247dc8fb274d486e156921aab5308dc95948d5901e2352ad3c7b70d35555e2ba931aaaa3155c22d55458e5e186aa94c12900d605f2a93c6172485337e2248cdea62b0a1433293150d293c6e3cd879507763c6c1cc55198f62030aa89c37f1b1553ee2739340a9d700c42e39244a9c356fc1f894e4a98b2ae43268abc95eb00c457a54ab8062040c57acaf507f9528e00d874b0e9e474a7becf7d1f061aac7d847d18bc61f42a49c5c707f9515e1179548a88f1ed4aab54318dfa0d1a0ecc7d510220762a0ec7ad0b21)) (q (ReplayFast.packedGroup 6 0x3aeca4e809b0c561a8c08186b1241a12b4a6a80f12abe04cc3d48757044206fc11f8475019512fe6f38dfd1be23bc493f8ef2842b49f40488315060a0c64a68834b24b60d24107821503d65404086800b09861e7c3cc85830b0a1ddc2bb84b508c6487c25f85a72926171c439887d10f2200446f86050e5204d43638de71c163ad4734804511191b1e0e88e211e5e385a302c10d1c6638eca348e42897f3b2c25f86c68b4f3acc71a8e111dca3cac76b44bf9d2e3ccc712957d1cf511560868deb0bf237f21a4c3e307ca3b3a158c7d71e51093e00584c90985043608683d5049d0436086800b0986115415884bf29be3a5a158c455049e043417882b11d2e168c6ee8517009e04dc1a492871d090d263d1821904a20d2413c95230082093ca68810d1c5600a417885c11cb621f443a87e511c601cc302816b0e120dc2158c2f101221e7c10a85a7073611541788947250e24ec0168a17009e0ac478c8e7b1bfa3ba41f4810304820264a9193231cb5285e1789232928f1e7c10a85a70736115471282b185e2173415845a78b4e115412794d105e2083c10a81eb0a2e013c49d938f05060bc45b28e25128e48cc6fe494783a20bc4a91802d01363c6408183e9250e3ba42e08e5b10e621f4a5587c70fe2374c4a345a78b4e115628b893b0606382c2c28587049e534422a94cb0a2e24ec1818ebb0d460fa402785bf00820bc450b8e6904822ad44118873250e3acc1fc8ec8956b18b47644a178a2e24ec18182f1142e4a1c7594a178a2e24ec181921f1d6e026c016804f0b7e0bc49858a172466379a50bc517009e548c43985850b0e093ca6884552996145c49d83031d76040c1f482f10f8e08fc72f8331057a093222ac10d1d060c0c715424f88aa0bc408a8ead049e3a641818e2d252a24ea127c51708aa16142c3810d1cfa532c75181151d5a2ad474e8eab142e013c02086a307d20bc470383f910e61e447338385049e005c00c94b8956b0bc49434a17822a1154756810d1cfa3aac2d6804f008216142c394cb1d461a8c1f4893b0b9e3a7490788730f22399c1c2921512db008414d42b1a81a2ad2086c45505e2043417c82f705621b1e7248a170e790ac6048896c821b0ac417d810d0b4f0454765410d85620bec22a810d022a3ab2086d48d056204342e694c8821b0bec6fe802905f60b5412182f10b0e16142c492871dd23894b0b83e32992163c2d585ad0b5e005400b801908b612cc2138f091e323bec04d862b02190ac622a86c7056238b4ae685a6942f37ec75646c788aa3a647198dfb1275115622a851785e20242263c01504dd1156178804f0e7a24ec1808455026e4a1c7748ef310fa1f94919834b2b7235846fe445592760c0402782f1022a4a1c774923303ea37f2158c00b099a130a08ac00b0996130a005c1152942002c0b586c7098e04543cc85830b0e1e8c158400b88aa1b1c263811504321e642c18587041e1e8c946873d001637ac0cc82b187fe133ca53400b8d8e24ec94684c704321e8c005813704a20d1c69f81d3005a0ac43fb8827099e145c21886c7026e013c2638e9d04ee00d47678f29064e4a7c74245178d8e002c09b804f098e4a3449d8d3f03a6133c74e82770f4608641288347005a0ac43fb8827142e2bd476785171d0934fe00584cf251a3842005c6c712761cf4946804f098e150c10c87a324fa3a7426c8ee929be0c041a28e850d4a3cb4482884f257e0c9c0054af5898e1e8c10c8347062635ba158c12f026203ec080810305e20ac4aa18e8a8fdb0bec97a4517864e3ca2005d2e700151156363893b0d8e131c3cc87a30246145c22a8af50fda12e43984af58246145c22a94df0d8e013c263811507fe34fc74e8e7d0b82040457a81d31c0d34fe08a83ff0246145c22a94df0052018c363804f1ac21f843f287fd10fa34fc08082f30265358613d802900e6041c6c147ed824638a222ac20f0432018c26381990d8e1fb47518455099e3b5a28bc20f0432018c263812303321b1c2a18583042a1e8c2c285171c523be49ea45178d8e013c091820f0432018c2638199093a1fb409b8279022a0ffc28b94051d39145e363804f0246083c10c8063098e066424e87ed026e010c014827900e61f6c11f810307d21f1c08a83ff1ac2145c6f7921f08aa39b404c8e109c53083c10c8063098e06642c185870a2537be36384c71d4211542678ed29ac3131c10c820f024606642c28a7a8fdb1b1c26381150a861e642c185870f461cc49f885128d8f398c78584d1098e583c36396131bf11b1eb0684c71e16133c2688e632c1e56e435194dd0b0604541ff8587041e08640cc85130e123584363890d0fde1fb4b0a8e39243e38a447b8dfe8fdb58343518583022a3c2c1ff8587041e086426884c71cc6066428987091bde487c6ed87ed1ba9585626381751d42487c73388f71c0d56e675695b91c915376b078e631e16134426784c729ba584c3af8ead02ea3922b09ce4302ea3aaab07cf0b099e1e643cf85430eea083c10c84d1098e398c0cc8583042a16149eac1ed27a9583610782191e1613442638e63033212dc267811507fe150c3cf87991c763a8c6f881752c1a1dd4573560d9e1612dc2678f190ebe3c526b0cf0b099e1e643cf85430eea04541ff85850a2e358292ec87306ae4972a07d20f10e6213c080940eaabb) (q (ReplayFast.packedGroup 6 0x10400588ef0985013e2d286ce8083093c10c81150062013c143887711da0d2421d921f008209dc08681150b82032c09b849f092a3ccc2d18eaa893f032c70385a31c4904de0658b650b46399a020c34908760454018804f050e21dc47685c1026e01047998e2516ca125634892268083043408a8031009e0a1c43c88df0e263cb43518040821b0d2490f81150062013c143887711da086424a849f00830454018804f050e21d447185c100820434300955f0d221a9470a449f822a170400584c30bfe12d470b8e71244e3c5224ac34908760454018804f050e21e446f887d100221cc45085c10196018c086849e86930454018804f050e21d4471887911be21f440088731142170402080cb00c6043400584c306923c1c3488601092a04dc7848713096a3bf424fc1030d46483425686d7260a5354110933d02aa4cba24ac04f022a00c414383491e0e21e446f82190196002c26182771d42168c01a8f090b1e3adc79784b51df90d2608a8031009e0a1c43991fb10fe010410c810d06921a442ff849508e611ac09b84111e66001caaf85a5088912560658b011ded0d263d287990d360454018804f050e21d447185c1008208641f980cb00c6160c2c38601092a0d2424f852708c635fc72b8d888a4f04541f9846315dd127e08a83f30196160c2318d431b1202142468a28869304543d287990d360fcc2c48348892b1e943cc869b022a0fcc2c4846b0693118c6ba4219843221c408a4219849e086443a88e3022a013c02085c10c06013c06580350d22092c2e68f328433032c731887511c612541a48115009e01043408eeb0e2621e446f887d1002045401880cb0016130c01a8eab0b1e3b2425a86c70431125658080ca869304542e3887511c6093c02780411126180a127ce630195086e24f86f309c5083e6bb8a2b091a362a08ac24f01962c0476785271da611ac77281151dd228c41a485c30a82125410d8583041e162423195bb2bb512563d287990b12013c34d84948a8318ac23580cb0f4a1e642c48437009e1a6c020869112de207c4428891000e1112293c0cb16020d2408a8ee91462487c7368ee51c220a8c3168527086e013c020879111d63c42293ce111dca045477485c3243e39b415185830b12149c0728a150d0e51bc2a088ea8a4f384490f8e6d1dca18b41518527022a3ba42a087e711d650f4933802d1d660c7471a4541a43e39b4772862d022a3ba42e182411c22032c5808ecf069228c48fa8823051a17442f182ad24a63952293c0cb2526013c29381151dd216fc02080cb16023b3c1a48a3108d63b4c90f8e6d1dca384415186910f221502293c04f022a3ba40658063021a002c2c185870b12334c66885270e263a740cb8ab3045205549b195948a4f04342c48cbb0a0e077a258c5e3104512563488d4e88ab03bc49b4219821a483478a42158b5e186a065c0cb001612d426140f18b8e1fb2065c0cb042a3a8c08a80cb042a3ab43518de1021a002c26185790992133474e8e2d2a02171c2fc9493020621cc43e887907f6209c450880111be05cc25594d5026a1b3c0d087a901e2101c66394e129ca09e402183ef1cee22d4a2880c7101d03c600584c3021a045406582151d5a1a8c2648e9d0b8e03c46f08219099a5404a49887911be1b3c716810310fa200409a8873114212ac2fc87a90342535437783fb02da05cc43a88971d3e10e46e4800b0af217dc38e891b11a2081c2c880eb08e2125210ccead021a002c26185830b0e12d426685131d4638b426487090d46557c74e421581e20454086800b0986115426484b5099a540429382150a0e08642588ee91e323924081955c89631c2408684b11c6a38ec35185f889631c2408685851dae12c42e18ee48b0b04342e394eb2c0a3a2c70b8aaf1c820c2c0e88eba84330854283852701e229ca10ac1150016130c26484cd0a4e03c422a80cb021a086c10c8799041e1e8c07c821501de25d44c7897b06aa25f42a98344842b04346ff8e111c4a533410a45278016130c26684c92a0212d422a8115019604340ba95b9127638d471d925b0b8e1a8c71b80450bf20d7ca2880ef1bfd115608a8dfd0a4e013c39e8713022a37f400584c3099212d4a808df10d461152293cdd50016130c2668dd7096a37c42648deb2a0204546fe810d292621f4400940f1de237746f384bf8616024210ac5c728e103c6065800b0986133496040cba9a2032c08a80f1062a4a1ca808ee5042a013c2de80cb008224eca6885870b0a16240788315250e384477494c90b1e16ac2d685af002a005c00c845b1da6026c31595b30b12161c2138ecf07d2040c35187d11caa09bc15682bd107a39b2078c00b0986132425a85a71dd1032e10a804f1276002c26184cb096a032c6ea8e251c42385c72d887911be3cbc1ea8e0a8197002c26184b50996085449d803107c6013c07888730196487c25f95230a4e39e478a81031119149e10a804f07c6002c26184cb096a03c443984bf2a4621f4400893b006218141ea8e711d760a7c0e885268c0b04340818135111a07441ea8e68897f01046fe8df11bf2376c351879081e3396c1fc8df88197085449d804f0016130c26584b507aa00c408684bf2a46396c439887d10021fc406581d1026a0034081888b054a3c52065c8a123f617040188041021a372c7648eb71d96) (ReplayFast.packedGroup 6 0x1ab471452198d36490c7254ecf843a169c7768ecea42b16fc66352039f2a09e486251ff801a4ad28fbd0bf04f23e1a11dc23b01f147ce046882b16c9479e0f881f300664e02057c211015e47928efc11b05dd46863a8944ea01b377410c481d836e20727efc14d11713b4eaa092e09c6f1eb498c4585845e550499f80f90b0a38da406c5c1101a1802719d33f24ae38ca69fc49f1a7d326e5fc8ed319353f4e8068c7d1fe519e633c95889e67464c8d791352736421278dcfa31f2a3d4c9cd8f789cab16f413c85d91ca93c663db869b0f3a1dea78ac4cb0eed3a369678e8c9e17015c21888a49e131e54a594f07802a007490c824a9dfb09e48554efbab8a3bba77cc2a32209331e13c8cc6898f092412385ab098d3bde7f282a120093ba622d852f08cd3b9e05581b708b53b9601496048d5f1abc935488388e611ac4414ed7a18645dc8bd86378c6e028c23591f308e53b4e1298cf09d9f18fc3a94ecb8c820a5a764c2a11fd13aee7b58eb785463cfa75ac8ff00913ace8b89007054643b2756c02b280601ba755c5b91be215040b14ea388d6527477384969d430a546ee86029d333a648d84e9fa0763d2c13c8fde9d3b0a941508e971e7209e47e94e99a32a421c07891369d2f0a941508fec9d1716aca244e85a1963e8413c91ac9d073a0c152829f21f13a0e8b282a321d539f612482470b5a005c22b4e7b9ed20a8c7c84e7997aa2a0c1ae8c329ce30c2c18a83449cdb00549a34e698bce1c1a733c7b70eed397e19287069cab4ac40004e51844e26a24d9c35f06ae26ca724c5452a09002e00585a309b1390e05494389ba702dc6e94e078b46381a322c44b0c893906054829a9c7f2fc439d8c2c9c771ebc38e4e398f621ea46df4e3781a64d82251c4a30a9615145c64e0b843a093c7054e358f3638d26eacdd50c05046608c84b2871b19041c64e358c8a37c21cec7510739377600e8ddc9c671ad4213438d871a0a5a716c44d105911f6114950480bf017c23e82188e471efc3914e2b87fe10e2714c6b50849389602e826a9c4313cc2134e1d8f360e241a24e17878e0efc1238249002e13026c5c247049200546c5436386c64ba270ac44504e1384619c821c9c171d2c2dc4b6196c201ca703c5a709b138162eb947a9bff0a6c6f3c5b31bcd376e2df8dda9bfb14a46a84dfba38e1c4c8e14df9a78235426fbc6ad084537c638187010b712b1e3788ac69bdf0a6c2db82ee9bd718fc10e4de78b6e1c1a6f0c7af0f62358a6eec02102d1376e35284ee9baf29345229517135937561c5821881b3083410b80d9033113b629d832280bf017c276418ba3ee04d2008c01122c9060e0c1818b0431098e38985bf04c535de7b190c5216e411c6bb90cc89d713ac21c4dd3833e3c0a6e5c7b728fa1dda6e4c1751f41362e2d58270802300448d64d839ed605d482a4d7780561e7a0f7c213041a07ba6b7c79b0f261cc23edc4f326d1165e015804300e251443ed859728e5220e44184969ac31abc72d4d3f82d2086266ed5f51695334e2e0932899a31704a608eee998f010c2ec945c96cb061c0c98218960306b40f64a319462272a57ac0ab04312ad60db853c8fff00b43ff87ef25f52ace08b8168946331742468c608ff71bc43fd4a17a87a22343f340bf805a52ec05f496f8a820baa1b4d34f06d2179c30f49478c7e116a49dc147064523be2468bfa916b18ac1f385c30d4648b49144893a9460872448d3fd004612cc438c1b7089e02ba423c2d10c4120f665f8cbb091632f2415c1b50362008a276c4ed2501207605584588243057c09047fb84a60d548ff47eda7fa03e215bc20d26b9050e0ae82188273199415b40d98272050c06c47d781de3e8a3e6c3d102a638fa3b5c2e107763c6a36cd2c908c512ae15e8df480bb017402c8218895316fc1fe44298916262a024c5c7005e1a941f28101241e03c417d879f10e621e411085f9037e213c46f92bf05be1b3c0a9873b0f521dac8ef88e9111a012440e410780561b62008d08723363e8408387e510fa00447799194802300447d084cf096e13248d891a723560c04351902108521ffc48692111cc646b2214c02d03a64832008c0110fae0c0426791b080231fdc3fd87f911421fac3ee8429099e12dc26491b1234e46ac08186a3095612a43e6851509b6468481080ef002201b488390cb0c8602b46a8934127820a62214c433085246b48cd810784f6041a3ebc02902ea12dc0998103234d1f462df91e68f4f03dc10c47a5871e08623d1c2fb257d1e7e45e927f29251de63a383bf0ef11e6607092468e7b1ec4a5f92031dc51ca605482188e471bf4a7944a58e760eac25246f398b61b1ea428d428017002cb0546b580163872358c00b27211ab6005882a830b002c0c2465b801650a2302c00b0cb5065600581948c07002c423453b801614ea2e6c00b1bed169e00586b48b47002c3564273801609ca2c4c00b19b9161e00595d68b0b002c7024583801639422bcc00b2509150600593748233002c08c452780164e52261c00b26fd127e00592648593002c164444580164ae21a4c00b0e450a1e0059260849f002c91f410f8016043a10ec00b0f4d0866005821c826f002c35a93f6822b185412440cb801638742114041801a001405e4011805203bcab8400b819601040058e63002104362ce84448017)))) (q (q (ReplayFast.packedGroup 6 0x50841dd938cac670b3cb05938cac6330043268c04ac5f111495f562d822e0baab15c7c1269158a682a8fc50546421ab13c7c32485589611b87c307c110ae2158462ac4716e47348dea9c5317a47144ecd9d9a008a342c21d0b061a12b10c97706be2762b0fc9511756254c58b8bb11742586e3369428ac3309e4861561795224f94549561598e60d7c5465613890e037c9a34a87989e2a541aa8a86ac1f313cae28a948c0f238c3488606ac1b4ebc48055f58d0657d2b05c2cf07765082aefd5df14e54a6694c8cf786a60d7c67b4d279a4e4cbcb02cc0d06ae2f6aafac0e1059557a65f08357185523be4da88ef17fd577e5ec835718054a6656092969fbb0b443e182cf0c2a37d423192989d073a0c7a4cf4904f609d47ee532f9a4e340e1af83531a05349eaef8af0852f0af4693876b052e4cbc14a4ac186aa2b02aefd5c52baf29f44ba848d14ed57360358a26a9ef263ca7b8b0cab8b0d7c1aa8ac912fa123456251f7a3ee45ba693c2bd1a4d2b96560835515c956ee00e81bb00b956e62e5830b2b6737c41a155938012102aab8c163255955769e082d2aab300ac03755518b8217148c25543805600c47a8553d83a204c2a98cae30bfe2b92a96d07d20a60a8c7e15523a252436c1518ff29def43dc7b4827921513a0e8088f3d04f23f5a368ce831dee404a365c11705dd166e368859b0d9554062e592d6a9f319343d586e2a9ef123457d54f3859e51daa75c2cf1541537e1df8bc4a87f193411487b10a96482c1d994f71c6e233c389878911e90d46a1f8a8106a229baa1fc35d287d32c6160952c869b32c4a6f834d06b22b02a56c2d113d12abea56932715ca0d6c5574a85816e32d231fc63f264e2a541ad8a84a95b52b4601461d8bd21872a6fca73069e2f625cfcb9f06b20d345434b9f94d20d3c5cf4c3b950a2e741a98c3a996332c45578353178d53763e18db4a9af045c17654d58f7e36d2a33d4671815534611c87bf07c12b36993835b1599533633f8480964f2c7c5978b27165215149aa54cb985612444e041198aee046426c54bba26e421c8d891951d8a52ec81054c19dd2127aa1cc1d1287152ee75a919aa87300b492a494788ce118c29689469b470ea471b4ca18d36490ca9849df9942277a6cfcda32872291c2478d9ea873122c2488a36a11f1594233502ba11e40ac0ea8fc6a11f075c0e8908ea43348642315437882e112c2dc4e6b842250e233dc483114619ec6e64e358d22220a6dfc429092239aa5e1c7a11c691ba62d586e89557077c55581df17860d5c5364da3949636fc2468da2989f50dc1a98c4ea61300c498454b986a6344a97dd2fb21b152ce66b8a7495570d7c55554ad978e0d7453954ab974631942ff8c62a94f175c3528790823737ac22941178236045c10c54a39bd61162566c34d159950fe993834f17c918fe5d7943f14d118ee31d863f06922592958c7b50e6149363dd92b09bd718ec6f54d899b124934514848d1ae927b6a5695df13da122c4f9401b803618224c2c5871c2910a64c6842913092aae1aa8aaaa943260c577849115d9332e66589eb09223322a4fd47f1be952362d985ad0b6e1b6203bc76503ae01daa42cc0517d22ffc2528b20a8ff4f0432b4d89944e35cc2478d88a6ff513c6398a8d18de1cf462247ff83a21ffa76ed5591a8137f62318dfd08cd379e6f3821c97074dfc23342158b6a08524dccb83135612345c7478593723b744dc949f0f0951d633f8486a8e712445d54531981626dc2488c088a572fe46a285ff1a851476017851c88c314c42958460a8e32de45b8848b16ed51a65bc85ff16f551760568022a8b349ec222544f98e22e942ff8c72a8932284a3f5439841607aa251c58b0945224e3de8892822b1f0c08a44958b7a1252a07c2fb281d2bfe17c9608895300c4254479f80621e7a434c02f10d11d2e01c8afe872f1d2c1cb4e398f5e38e2a14c22524411de63dd877883230d9c0c8540d86160e142d785ad2a7a0a6aa01c5f30439011e42a8046a6af088c9ab4ce78afe339a130c23f04c113be2e384ee8e4b00ac392427f86aa09fa699c3d31a65489631692249bd30f446f44edba64e3b6a0abc5c102ad35761e88d5c8edb1ea43b646b987561ae29fbc48d15d1396672c8c08a7e319b4aca4963802e258a9ead40701c54e5663789cd091a31a29c8d21d244d4e1687591650c5a49829bfd55108c5061605281849dd33ba4231445b88c6116c9bac55b08cd35c600b8d70a6c70d3c5ed5361833e4ea2454d47f115231f29aec02d142d2bfe188947515fd4cbe2d9801d04dd149ea2685268ca74874329439785ce0e5a024d26120263aa48c4917720fa01248945329a9ae1362991d5a103754c660e18e66a5f7413417d90b8993f327c1298cf6a5eb02a414e52e9a9f215da967d3852bd1481e1d59206a593067c69952c180720c441234e8b84da3a2c13552bf80ba09ba95cc6130b71048625a84cd0241149eac885268e8f1d1c73352b18e8a087294fd5a30eed4a4e729869aa51b51649135285a50a3e7c13a90c8a50b09ec13b8f6282af00bc0ab41b183624fe2940c69b0ce619d400d527f8c121a6a932d541068d050e0a180ab27f149862e295930ca90aae11782aaa4b71ea463a4dc78996119a36acdc70da948fe222826c8dab1b5496d424f8b6616dc383824ea43f) (ReplayFast.packedGroup 6 0x295e52f8a5701de3e1c73a8f6094af3cf4803802b14ae3f5a52fcf8f01de404252bc5d914ad09565ce825517a9168e2a085a30645295e8088cd3200d258659483b31859257e41b8eee822b02b422d4049822a0f5c1ec82cf00920b4478492430f4a4e544b0895e947f335ca598ab106b62bc24b0c73719ae0c2c1a18d2689d71a6c3398e43244613ac170495f87b2490c16896331cb258f477b82a31d05244e80b90fd05464652469cf491d3a0a7c86b8f728f4b1a6c33984630f4a02ac77447a588720b4417086b509d64f5410c46998b56388232acab30f49087e1528e82822b012478495a30d0e0b3c3e183e11b6a087c104820b068e234c1cd869906a209244a68247271e045412785af0032399c17586550d730be418190608d33568c1cd92430d3619cc21c82f10302244c35c8457003a1a6235cc4670a86195416886870d72583cb0f46b992be048c26a85bb12c21ae4aeb95e9147e123405b8b24947f26cc4e046b9ab8a4a5c1a98d1319de2d6464a82850d7125867a4963f1e023cfc80f90172c1a3f624afc95f12c2575c5668f01217e2cba4b0d5c5252e2b341a98ebb1a25257e7a490c68cab1a1c368961f2c7a3bdc74191f70c5a554432a921d1ddd244e1cd82d108c64ba429f89131a4e1b42489c687166a31bc4ac8c7312b631d462a8d8727e1234e3e182cf08723c1c34cc4f325250b8634d84390d6a394a127d18921f645cc7c99225202904567c2915b22ca401491290ea8093184c08a824f00920b8421780490c260924127830b0d32491c10b8341103f1da468196048ed358dc53a469985a23964168873706be0b4410742e189e60e7c309824905e210bc30686990d2e0b44343846708c64cec9ba854308763554170879908963aac1dd8769150e587a3b4c7690ef6207ca7788d3165a30aca148c3291a70d5caca8be0903f2a0c527942914f91da640f835f06a6343c5ac8d130ed250a240fc81f06aa4a5c56d8a6515522c1ca818b0c903f2b3c52b897d159233b405b8f0285c3118c21d84670a864dd499d861304920c2c1cf82f123da005c30686990bee0b44343894708b615e42db82cf07761bacb11834102a2257c17095d729de31f43bd9595283a30ca3bdc8c90ef622dc613935517ed1dee46488cb116e204c593933d17de570c4dd42e185c20d7c72f877b045208845c8477b999a1dec6568b911a622e146ce477ba83a207c3b4c8cb1026232445b8ccd2a6e234cae18a3e85c353dc17086d914c21c46111898a8db308ac112897285c30b843888aab0c9e2324aca8aa515ae298457b873b2591193e45b864f14b24d5452f464f916e217c99e8aa327da2b52170d4f705c23c144c88b0f26562c22170c7a90e2a246c48988d111d256543b487391605093e34c86130492227c024860d0d2e17dc16884f30ef60b841278c6b18ea2a346378c730f5a2e9451789cc849f10bc024861304921a5c34c860d113e13cc3bd82e129ba193c168824f1cb1193e923820d07c1093e21780490c26092427986970d32183444f877b05c2093c16883e1041a491c9978d7b0e6e0d7cac68acc849f47b400b8699059e093a170c2f108ce118caa684b509960c8c2a085b92c461b6422582e105a21a1c327895fac3e5884547835f1682257c4b08c85191a586c62c4a8f95221234547464f8c9e431eaeb8acd1e0258fa85fc0b713853c061d983a9163d193e327835f159a3aec7828dc9874e34e2566d629159a372275dc3b307522d7a566d62902ea3aea327c64f15572644587848d15f9193e56696290c9e469c8d8956f2329193e3278aaa959b0ecc1d48a58955758a475d8275218e4c14862435186a22b345554e3f891a305a63ecbbb1c7e31f272fcda5149a12346e04c7d97e22ca4609819f29a531465f78f02970b54dca69481f935a12345c2473793064fdc57645a7a7ba3092249d615174909561d98b1a8093184c124869900920f1c3bd40498c2609242fb86970d321834217889f23da005c012916d06161a9c1cf84f305e21a1c167811507ae0eecb0582552c3e397c23492470902085c1a096230d3a169c7038543103e07ec02483f710ea225c439884f0926125c1158737152e3234628806b0e791cde39b87ad283a4c5c71b88cd0bf218b448a90f321b6030c63e4e5f83f60b44343939508ce116c2a184b50c4a012440fcf87217e41c48b490ed200e566c02183e52c7509562798025085e184c30685f70d0e226475995230b8e524c1f186a510e621e443a887b0bf2213c46f88970d9e1ea412a8469248e12042498497042e08ac1a096230b4e381c83b854301864b54a0e4255802e0b4412a8e5908ce118c22d84b51bd616dc72f907684ab1a9412182d11e02002c23385b913be189413f881f0f4609548224f01aa5e006400a84b520ee0c9413f816913be08649ba8f00a0ef1e8c63e9076a2db092427982d10d0e0b3c1f0820d248e093c3689395270a119c22d84b509961894930917120e245b48b98f2b200d49861fb926110fa41f48bf918920262004778424fa8420a643b5824ea5930f4c964563f938630642468c2c8ef751f43bd4dc58b8a3714935563d9f22430c13c918486a30d4455546538b8a194c1fe4c9bab8e326c7b0563b81de285a9c2d38522b556ee00f95baac7331cc5d283551889212e4259372ac6f2bc41aa8ac2ac6b)) (q (ReplayFast.packedGroup 6 0x282a14ec29d13aa2914523952113c10a7614e9207147a29046ae8a4c9ddb0ecc71b4ee5875a0e8458f4ed58a9628b2500c26d0bde49eca01429d93f6481c50040a5853a4bd4052900c9b4f369c5134eab8abe553a025c04b1ddd39d63ce853e9ccf1ebc3d58b98882f105ca3a4e5f814e51d26c3c43928ee012223ec35d08f9326e6c38c9a95ff0a8457f40df81be478272bc3bd26e12e162c58b849ca70efc76a463d832e3c2a163c63d058d011e018804684bb0bec12e457d8afa518a442c3e51109050e11a814280171f0c0054df185f657ca673c3d119cd348e1f2929c9583197c330882295471a0c4ebc4191a0519f61728df1068e19f493a44198832348a440c9d729e222044ea49fd9546293a4dcc9b913fa12445604e2d9bae075c0ea8fc2958326e456089fc9c53340c2134e2187620eb45d84dfb87462e826f4d38103e106ae0d59548829732c410e413f829604fc0114dd7a0de45840e99004973b05a410e470196362e741d38bc48db308a436c42c7858e4bba259c4f30965058e2da870102c5012e017804a9b6b031c6f442f385e6448a64dd5351b1915a62b481f297033e6c077901a8faf1f5c81141e983d232fa40ec213103a120a416c48528ee326a33fcb810cfe20b20f3d607090d07860f381e1093d022600c80889aa7084c2438ee68fe717043f94d418462479a693d4c308b1348e5c084869a07008c5c08e2c95571bbc5554cf39dda49ea1f8c6f102b613941f89518969f12442468d22969b01ac72b4999969a26642488b4e99e3074c0eb908499db375c4c74ce3986630ac2a58b2c96131ec438c455da49a15745844c9f83a24ad264dc4830902037cab54c7d842608340f5439386660cd41c992bb04312d265a48c7d2a962dba63ec3b10746346a5eac5010c411c9604d872495ef26d4600849117fd10a62148af7091e2c2a46dc66511b51cf639e8118970b38e43d687b31b852e0606d95fc96a74a247f84b27a3aa350a584c79527552b0624589a293d319943318bb883d327a42488cbc83c707a40f1821895671ebc3fd4aab8f5e4efc71d439384320e4ca6b4a8783a240e252bd45904dd047608e958693fb26e44d4848f170125b69e091e32be90e461d383b31a3505a6320839112da14ea024c1690a1601224dbc7b7253d0d0e6fd91c3238e46f41a18fac92430504aff47a5a986195c0dc91a08e7b084c1ca4715944e02dc5bb464f99fe0ade67d848d13fd05a639e8715056e0124327816917f11cf68478049056e1cf416882370f860b3c92187a511dd1cf638a82b700921cf42878169ac4a58cc0e781691c3e31941aa8c428e7b0adc38a804905a208dcb1287c3059e58cc92181690f4a28c238ac2b70092142439e42f58f621c52179c2f306020bd483142f3a1120bcc89c47c1806200ac7a9477b8e821dda15bc0490a0a0ada394c0a50e51036606c82ca86d30a8c7f042b78092193c15b85cb06d10ade3bd864f00921a5c16884f7012208dc0a392c7056e38a424395da8ef74e0c048864f2ba20124b1283bb1b3613dc734857926ea1d4a327c509009113ae08985cc868716fc77240499242012200dc69b0ce619d400d42e1950e50ca024c4eb0ef60124784823d24e6193c1a1834704220b843b4c30b155d193e02487c10ef649cc34d962b0c9e13ac1a883bb2a3e1da4b1c81692c090b863e084f905c113ae32784eb0ef60124343927314ae58cc55944eb8ef601243e08687047a49cc2758ab31555248628180488ef71dec0484893879e067c9ab477b8092140c02492730f8208f42ca83bb078e140427885552ba2366c3a985792b7239a2327c0490f824e220b4cf651d060a8c5474049809205a43de927f009205a43de92808b47460c8c487632301154e6a98a1f091a359a27acb3d132a123459b44ed964602dc4db428796660eac629424f8f7a224c2e641698092184430586970f7a1c844498727059e154c048824f00921a5c39088930f7a087416786110c16153c143872705e2570427683d723da227c00a8017003206ec0b485770b4505a630b846708c6150c21d84f502d2086406282d10d0e193c621961f06a62a2a327c64f0ef626d45ff88cf1809193e56089fd0c9e233c570835319e5233e115941c8c9f2324467864f02ca0d4c035892116a527f64c0835313f92b06573835319f113b68f6889f003213b2127c0490d2e1c8444987bd059e18443058727049e154e2d894311d56082c0af855319c5093e12780908b4713d47039368849f0b3c02482d10d2e1ef4390821d0c2e168c1c68c9b05a2185c56082f10f7a1c8439387090d0e118c6f591d30d3a47b401285f9049d2b067c38eb31c79168e02482d10d2e185c64d87bd0e42119c2318deb099a168c8e945238a4604aa4d9c7c309330b4492195da8093012424c82d1059e1f0c55785130c2a52c4aef89b325323cdc64f835f15812b5601793de959b18b49ef44998092126439ec68714ae3a0c55982cf1fba4e3224cc0490a2652c4ae885cb05a2366c2dc85e90a26126434b85f723da005c23f95c719e2351456e873d1a8111fe233845b096a11fa4d9c9b300d62b0496549b3943a26cc4c04a5785a21a1c52b89b4956758f474191f71dee17149c88eee95570b443438a57136d02be10b80ae95472cb41ab8b1c951f3d7c13d82752161297e59283b31831) (q (ReplayFast.packedGroup 6 0x52dca6b4079836203d403c93fb16c908d617d91ae836301e40a08235036255040cc41b180f2050411a80f907aa31f20c4c7950f363c549bd418792d2061c8e285c32385061e2de85bf238d050e7dd83031eb504662e18659243a483a042c6db2b6901fe5d183ad164101e60c48079042e034c06a93b101ea4b8203cd579010a061c03c8dbb03621c7c0c484f7031a1414336823503960c8c0a184632b52046203cc1b10a1255e403f808500f247cc0c4818d16ca072c2d083230b5e477a0d8d57900fe091a0c1c18307222dbc1d48b5a83070a1c633413b8b6616dc3838dea810b04ec04280f516c9051616886ba827702140d8814502764ff40c1477b98e631ac6388c371566311233dc5ab049117c65ff85f11ac906c60c48ed2810b14143c1814709ee0b4499f80850a160c2c18f82f100fe01e41cf824b0b5616b4a178e430cf608440c484f7010a01fc12585ab285e16b41688621042636ec0d880790cda05ac072938308ce118c2a184b50156354c9fc865d2ad203ec3c7877b103a1fd47e690912096425c82d90a3005e0f8c02682a3142d1fd62dd8f5f0fea47148a0802d2489207613b94ab103a102c826904105463ef240ecfdb0fab42b415190d08ef718843bd94ab11323accab6952c8f1f1e3c3ea8c0117462ff4602963111f51f5e3fa91eb0546443a3eacc030e2652123c7c6210ef6300c5908bff17fa52145f48de10e1650623c1d233267d1dee8b7918722fa55bc83d4189832e06223a9ca0704a906260c781888e7b4d0416595f52a751cde77e8f6a83130dac0c447118b8e249a375cfed207a2bfc7ff46bba4ae3b722bcd1ad21460c0c8e8418987aa0624282850909ee19b411a816b05a20d941668249048e4e3c9c685ab0b5e005400c842505d615e435d86f31d322d24a61873c8d7719b412485ad048e005c92c845a8af30b44ada877d0af23b7233ac463128e37d41cd466d8cda03d433a866d010a509c2d685ab05a201fc03c84f70a0a2d94a17867b903a3b7233ac66d080201fc125414385c6050a336c2350cda550426881988cdb0dac94345f18bfe358a2bccded036b035c33d41b1836a06c21cbc2210e210ba67108b1685cf51f4ad1400b8016024400587c309e648cc34d8675248610e41748426856f17c4213429d81de2732068cebb1b922e62005c00b26a6053428085070a120d2c1678361078a31f406885f7085e491c72c820f13be0a745138cff15da089c0a98d76853b1ec413f82b681a3002c0a692fd078a3aac3e182cf06c2553c2b98a0109e635542a182312a92066c735860326a6140428385090696490c06880630e6e4f2c10789df12b6089c1148a2681a31404283850909e610e4203895118de2a3463989cd18d62d345d2400b8f86002a052c11d037614bc26c400b862e0f5416780a506c2002c9a88df509e64dd46aa8467096a150c9c1842f2b9e17dc28085070a120bc4343834b07b60b9c73485b70d6e0e5c14e80d085cf13cc28485070a0202942fb95cf0c26002c9c1937508ce12d4167836126a237d41ed86971aaa150c306842f05e21a1c1a585791c1637ac3a980d10d760a76234924723da031401282e70cda0a7453d8a6f14f2293c5408d5d14f90a76a778bdf053a1dec37587830f1e164446487d517de2c743788b2c8dd71bac45d8b2d186602dc628477b97e230b4594889317751bae4b08f01117630ca173c6eb0f060b9c3bd8a65160e4b44586929727b91dee3778ac685cf0b9c14e822700d635dc140815502a655fc4198d0d11a25652173cc4905ce274c4ca46eb8dd61dec46a890f17021f5cb148e990206170c1fd8912921f4b446a486ed8db21bb246ac99112f225f469e897e8ef72a2454b8a9112862514b0d8a508dd71bac14e82271aee05540a9957f1176343214ec8d513c20a741d386af12251bae624890f05cf089c6bb400b814a184c30685010a0e142427985f706960b3c1b0869707aa1dec173854f0af21bac734800b0a8634846b98a7515862a845798aed15e21eb413f4d73a79635cc6bb8c0d117630226bbc06b0502562c0bf4d73945622ec5134d4994c20ecc587490f93aa22ec4ec42e78aee1364703890e814b029434d867324860d841ed80d18a1213cc22d9351280e377457a40a58d3619cc9a492432b46140427983d507b6060405287a525564edc1738118814b0f6c1b084f3248635249a485010a120d2c0528063006a348439b86b12796066c0bf89df10060f4c3ea80d1018e2882690d5c90db22dda4adc3d302fe200c40387d5119a0344aca8d7292b30e9c1d98d20814b4d241b0850907b613cc34d8673014a0f540c085ef24861404178868712b225461b08501060a39644ef8d7712a2283c74280b7054627fc12990aa92b331d459a895912b63154b0d8c6e9ee73dcc14f82a521ce1e7c8884f739d3e1e7c764cec9205d3a7e7f182a1200135de4a88a0f1d0a35dc151910504f23daa4a8ce9d12a20a7c74f4951a23a42cc13c8f728cdb29a458b8bab175e25444a98bb1174219b49054a0f941e407a7afc96907f53cde8888099205d3bde13c90d29b4700bc79a49a7a08e0bec85b499b85f20c0c82148d5933a26a44d689a71336069436c88d52b29283e79f82791fb1274e4e389d313aa27446ae89d8940f38841d78b2e93f71cec6d149e1941e27ec5048a071aba) (ReplayFast.packedGroup 6 0x1f8c43d87fd222e353613c80708ffb0b444af87e1a41e4432036d0590f4e42bc072806d0fc21ff40ba82f1064e3faca9e9100864f1e9c85780e5166a0c5418f830b063a43c488d90e120b20c9c03695110f452cd659a8091222d2cd63d390af0086039413c92871a9a44323d3d27d221a0b4459a91010f4e445c2f585cb0c361c246f0905901220bc418f830b22364e6c8704de1863a4a523d3cb3522021e9c0e790588f4f49f48868b35220203947f586a722361e9c13d83d521e11e9e2e0802b07fa21f43f28873109e35343d38001007a44540ba85f523c643c4a4a83250f46438259acfeb24fa443459a91ef20b2074416c911b0f3e43846e4c3051b770cc46c54b359fd60e7c93e910d05a243c459a905903a20bf46dd91170bd6172ca68861a9b7741640ba93b4966b43c41cf926d113e253488d911722321d8413d8713054a2ec45d78b35288d368e34885989aef13448864d738b9251526b2c1d10829355631092dd00913486180956c989311a4a5e495f8e5e50aa3d3c045289504464af828c811b400c088809102224a1c8a287a72256455c2e08c491f0609ec046906d02ea03bc9284c49822248ca046c1111299022e045807901191fae03c87ea822334846aa8c491f06400c8ac87a7225617146b98d65022135ce3d3912b18923e0c6b9827b22ae227c1914d73a2b2400c6248f831aaa03bca994d6582ea115230ec5cb0c391f7e07788f70fbe512a6aacc491f06400c8ac80450086452485d9477055a4a4414b90e89aa7550449f4c49a00645643d3912b006a354c624831d22720a9473191571aaa1a441258bad0b5609dc85d82cd24a53556801915918920c7489c82a5006a1e9c6aa92c5010e014c1a0808f2256141c1704d5598920c743d3893a989331247319156989335548ac8d53006a400c3d3912b24fa092c8a285ab189221cc8fa8d652176494c53c82ad051a43a26b2c2770d222eb26aad1590f4e400c89582a324fa43a48a282972176176413b869119a1354e7318d5322b2455c2de87a706461a1c80182cf24fa58d48a290e9272231226a9c2d10d0e400c3d3912b063a16842e785cb228a455c0179625258a42ec13b8e72928703bc4a14d49808654ca69dc05729053436ac98eac8f4f47bc3d383d522711e9e8368d0d0f4e3e0c8ac9003054a074469d91450b8a012c480800701360264439914b21d2209c2558091271a42ec8ab8d3d855a09e47004d3ba50e34366868d21a4fa4512686c31720da0c5489c900303a2456415282f10b8a41b48ff804a98a3172c2f4842f272d1e9e8ac80350b1e44e43d382a520051e9e91987a722b13126779906c8f4f0c5c836927d228a398c8ab85bd0f4e23c443d930a8f4f0c5c83680350b1e44e480181d11cc6455c12584150b5a39ac62492fd053639043d38184989312548744b9984d60d8499647eb9732196a3d3c0f50f4d030604c88390fd623b4a4b80c1075614e25f7c62d0c56446a5a0c3fd1202368a59fc6a30d4a453a59ec031167700bc7e84b398b8a1a4475246b98d7254e483f411fa96251dc08f4b37845e020403d88b8966b1e54791493386ea24ca244c73d09112cce274921e96634ddcaf14a519ade1dd24cad41b26ee14e2341cf811ef21d847c14519877606ea1c9c3932c5913d601a95aa80170b440054415882a29442848b32882b2ccc5988b3d0a32141c5a08683167213d416884152aed1a0e58b835f16622cf43d8851909ea0b4459f85ff09161a0a0c5c6a50202062a27ac995166213d459e4b31a6662cd2341d4e1166e101c45145199666140459e8519167e19dc5f78b368a332ccc2799575167215fc32e86770d062cfc59883d30a022cf43d98491166a265403c80d714a2141c5a08b170dde17fc1af95bf1176538448d8911080e22cc46b955527d2146459d4bff88764d425f7c2d1091a265227ac491167e2ccc27a850914a113d659984f509e62ce227ac2d109ea2cf44ca8b170f862fbc5a087b1145e17dc9214bef8a0e2cca5efd3f502892e669c0945697032e043d993ee970330a43d78c2a96db1eec1c8417b84524c440bd4b5b84721fb25a4c94708c6492410e4b1d8472495a583c2d12b1d1a166f5868482974eb40a5428f8c5a0a3a563c22902f2201c4668591283a1ecc6184ab386b24f4a544c3cf018e533a53dc2fb267129e615e829727191de62b7877894df350c509848f1a75299663189cb09223182503c019003e022a500c36b011d278602880e293a7519c5d24465a54611924bed03b235a0a7c88e49799df246b24b0ce85141e0a8c4adc7372209078e2ba877c8293190414c413d845e07c409e814903c52546117933f03d5108e21184f9084d17b62f6956092871a4466343338666250a4a2ce2302ce250e0d88218924f364c3268d8e921f37746588de705310ad661e8c6718860ad462948fb80f20b44b0b48d583a240ba449cdeb1d35078e9fe81e28f0f1e1c38b407f80fe2f1a419c043126d19b6055866d2575207604d84468feb2c845b685ff16d51e3e33294188f07523c90447018e023b946fd8b168e3f122c5ee426384c640b4152919284c71c7c152900720623f6c1318ff68e3f43148cb912d04c6456a383c0ab08ad09cead792c704e51aee39386208cdb14dc22c438f8152045c1c78dee8723394c9914287858a38420d8c0a9071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc54c8ab9298a295433285ff0d2a240c468850128522ada227c079035605bc166834b01ee03d403d8081040a0f1415582e102be124c057850111f50aae1aa8079059a0d2c07b80f500f6020416882ab154e298c56c8acb2ab6057c57c80af15dd0aae3d48079059a19342ff82ab153a2964332869512062344280942915ad0aae0fd864d00f20b340db8a530a02481c552420586b601e4168863f15322ae41558aac835705bc03c82cd01ee01ec04082d114d62a0453f8a69150608140d58a71055707ec0db41ab80f22a0c54082cd14d60b4453f8a690f5e06ac53686c5073e19341de8a4f0556140453e42ab844a152c257420580f20b4453f8a6b14d20d2c93983e114fa1e4c3cb857b036e29c4415839b1bea57b42458a76836f19343d7866507521cec3fe870d262906ae32683c50776293c5388285168e31e42a193f514f905be1a580f700f60204168816f06be0d741ab81b7040a06ac15583c507762c7c5f98ba117ee50fc2808bf085570b341a580f701ea0b4493983e10f261e5c1558bf317ae2fc40af8beb091602bc5f642ab869649cc168882b0ed60e6c5f18be11bea57b438f41ab80f203dc0b7835f06ba06dc07a807b01020d445e2882b0432479415583bd03550aae0b782d11db60d7c03c80f706960d740db82051cf218fc58d943f0a022f3a102d57329be4aca0dbc16f06ba0d7c1a581b7040a55cc7898b1a840b06dc0b7835d06be01e416680f701ea01ec040806305a20aac39d87a9089e081431f8edb17661934332931503f614fa102c7a90e760d7c16682d1166a2cac20a8b190c9a081433293150af614fe38687fc889f0e7c1d4863f1fbe2c5a155c34b00f20b4473c8b2f27020f1410c92731bd222e40a88c2d0a86048c5634205859a0d2c07b807b01020b4410293f524e6150c1e28b2b168e2c62102cb2918522eec1e28de90a862d1a0dbc16f06be0d2c1029573036e0e9c1d58bb0836f0b440b7835f06960814ab9850117020b3407b80f500f60204279837306ae0d7c1a582ab18622f9c6168c1f1782057c37786650046303ca0c8c27036e21c4227855b1d9614fa155c3cf06be1cec1558bad17362ea45d5866524e10aae39d819f06be0aac6148bbd241648049b342ab86be50fc3268bbb183619942bf86ef0ff90816280807902de0d7c1ae82d11db618fc5e7943f147e4cec73c416f80f203dc07a808105a20aac0de816f06e6081431f81df264e3b6c32d8701025220644918e7890331d5432683cd210d08160b782ab037a0b341a582d12ae620646178bbf175e30cc332864d10ca1eac102933319c520661a59573055605bc1b982cd01ee03d403d808105a20d4c40c88451a26057c2808dc11b2602bc2458da4908b0b44040807b00f203d407b834b059a0aac0b7957306a620641b9884505c2057c2498079059a0b840b78373069601ec04080af18f6122c2808c84908b0d4c1a5864d10ca211464a8285266631e4687484590ca0dcc0af884490cb1eac0de8865168e329a432c54327ea4e82422c64d06e602bc422955b2666122c656484599520a149998c791b3920661b98c89195e370c68893ed050a057c432884926e6363c0578da082df0b440b78edb185e0d4c5ac416f855601e41a580f701ea01ec040816f03be4c9c5fa882b0432054440c93e71cf12066094822100c605e440388cd28521404615416f869603dc07a807b010205bc1a98bf510560eec93983e118561e4c3cb8399181a122c08b89d7182d05be1a59573055601e4166807b1cc6325c0b7826b05c22f94677864d07660eec8d68277219505be155807b01021dac68f80f501ee0d2c16695730ed6057c64b8c590c9a06f406887ab193202bc692816f1216122c5e1416f844234b466695370a924e9c40c892d02de3a9a057cdad015d057e01088e702be33949f0879514ad02be0118d03089a02bc4fb42ab85a20aac422932706a6257c5accd350ed634424afc2ab01ea03dc1a58845264e0d4c03d808116be2d641e28615117249cc3c98797021e257c5e14b5f85562114993876b166a2d7a64ccc990ed6325264bcd390ed6344a5e1cd0f0ed634c24afc0230916257caf68d032916347a4afcd070ed63492422cbf5165a395c2b88c0c85570b341a5807b05a221146178bbf175e2cb47898c330f562d1c2a193f51a8230ac1e2854519ae0aac612484581ee01ec0409327108a257c20a484586964c9cab982cd01ee257c4224b478cca1934102484586e601e41688b95168e03447828e67050a1cec3268139a62a09dc154884502712cd6040807b01ee257e9c083c52799248e99d8c0c8ffb1cec3d78a1911f2248c34a87130ecd058e17281628fc7377439447e18792567a3d3d62505a51b761298c9686ff1b7498c43278a963bb2190c0af17860d1a036c06d1ede398c88b82d11fd64464348832107aa440493e82a52a350c8693e806d1ede01e47f5911921e248cc73191170d2216f401a82d101ca4434231802f0d5e302c5778efb08d20d7c1a9837f1a021bf40578e7129a101b659a806d1aee01b43d390af0642446c18b90f104ea010c072922e80db416403690f106320c1488d90e10fc6214c53d890d05a21a9419391010fc2445c4af910d0b8e10f43cf47e180521e9c857804301ca09e403887e510fa49f43f047e380521e9c857804301ca) (ReplayFast.packedGroup 6 0x3a3425441c583a2147482e40bd80f20b44072827f005e07440e681c507fa07ec439887d10ee213c3f880c1017a010482d905f20a202545a586910f9a2a4a13fc3e304fe3f047e68fbd1f7e3f4435285d9060d09fe018827f1fe20aac81e427f80621d84a4986eb10f221dc46f88ed0d9e169434895e084fb075c13e8ff71f8e3fa4812902d20620404352862d06ea0f94702427d83a24254848904920ae422c83287610bb20f9440541d791aa424a057c00324660bc4040824b0b760c148f7807b059a2e6416c8431086a0f5473180af1bea01b60fd8263122658a4a5d81d707c621cc43b88ed04fa25e424a90ff2156442486e823f0d4a01b213ed0192046407c7fa94a71fcd098e131887310f2213c46f827d04fe0a7c82e912103a23dca13fce9f1fde3f3c81f837514f509f615082a51f7e3fc474f8f7314f61a9421e426384c63b249858fcf05423efa131c2a51dde0a7c88841d792264c2cb1440af85a210d4231843122ba02bc061c5012af502be21a843122ba118c001923306da0d8416680af00c60b440eb80c30a02544a061c7af0bfe030a0ebcca51aea3404129827d25da2aea061c28110622464061871d19f63404377848b19fa13e467f41b796f22c8c5bd946916862d543d7827e82f7513c3bd417780f20b449bf415784425102087c541072502e675087e3105619547684003886a000a03bc099005a04040e8888d0171000e0e580e51cc6020403d80f501ee02bc0db800300ee3fcc08790072022404c3488fd707c6176412185c1202a10c435290091106402c08a8fe5015a37d4a4f86432782116a08ac62d245a51ba087d0072022404c3488fd7048648cc0e582f1202a10c435290091106402c0368fc3039e043ca2e86d080db17049858d2310f219243e74003815e01dc0db8e63000601b43688eb32466072c0e783e32aa200bc178889907fa21cc43c884f11be045487c9129218641f404c8a7b0516097208ac3e3054643dc85490db047e17643528115104505461668df480db01b41669634822b1924367406d815e000c03b81b701ee03d403d80811cc6092c91981cb0b760bc4191810f0046024c056872908c60544036811504c645c208ac07905a22bbc057923300ee072c19181230102092c2dd806301ca00bc1fe887310fa47ec3f880bb044205dc28388051b1e204c08a916522be111c6a58efa822b075c0bd8efa80db039424991d7005e0a941fe9129231221e44b886a50c31000e0578077036e03dc07a807b0102398c001806d0126020403d8077022a055c41582cd1da1045608a8157859a0a5208ad3ad036e01dc040807b00464e7403c80f701ea0b44415821902c20b341ec8df525fe243c231850d2b1d01b616880e508ba45c48b7849300da02f43f487f1112e23cc24b849b1d863c44234858b22d6189408a8b0680db00b4838810f1d9a31c2001c0e5000611748b8912521da45bc24a88eb11e247d43f78e91017a456c01681cf20e1000e0fd82d101ca000c049809b012e025404c90f72152399403690ed21f217042ec83fd02ae1a4423c88751df61abc31286290c4e238c11284691dce008c3008219273a1ec40a881611a16493a03bc43100ed124e8b8869122dd1176aa88bd28677113c368407780ee06dc057807b010203dc07a8e6301ca113c125927d2582045c2dd8023012602b48ae84630676404480490131fae38d4805433b85a2039422e833b22ea45bc444917888bb45c48b2907d03a225c219dc69118e20a945b34077836e02bc73180e5089e1b4403b90f7218240448ba918522c609041f285e30c5a36648c387610b8648ac9bc86a3005e00b48be916f098a41ea03bc0af089e1b4407a80f700f6020403b8fe52026045c2de8691004651bc04988eb11e247d443d828f06e61d2c7e184352616401a03bc0af089e1b4407280f501ee01ec040833b21f243bc87586911d4601dc87890f508ba414c18887ea88bb02bc87582d101ca048c0e88b3702ae2de422e90ec867701e4057844f0da2039407a80f7036e01ec04082d10132124c8bb916521860f940268637022e45ec01180ab067602f450b87e710fe209c91b84db1a7e0c9479492c1166e41f408181d122fe1af4448850728d10cee017802d22e20cec83e4493813216f424a88eb11e247d43f7887b292e02f47778373005a1d2c21a9070889f0c2c919433b86224a1a155c62d08f1081608b833b15ea008a0dbc08103570b34972925282df09c42da86ca815f141c057415f91a250a2057c34b015e55cc91940af82de01e4166834b01ee01ec04082d1035602bc5888aa9152a2c5409c8adb1056057c1a883bb24e60f8458687930f2e0e6c6fa95ed09162bea0afc07905a22c441668aa9152a2c5409c84af15b504e63d5864d07521cec1428138815f01e40d5816f059a0d2c07b80f500f60204168835b06aa06dc5898acf157a1dac0af80af0a022c3a057c48b15e602bc57e41b780f205bc166834b01ee03d403d8081089e49cc0db863f05c21dac0af88fb015e124a0dbc07901ee0d2c22783e10f2e1e4c93987a903560d540b782cd00f60204168820515362b2456586650af619342ff81b70d2a2afc47c882b0736210c1418df526e657b45624205835605bc16684af040a2cd415544af8ed648ca227c7a903560d6c03c816f059a0b4422783bb077a)) (q (ReplayFast.packedGroup 6 0xc93e80f901aa030c04882490d3210e2061c239000603e406980c5267e47bc1ea8951059a102493e83dd05a20db41b08305072a20f40f18157018604ec2bc848b17762ca45f8955b185904ee2318b8309f204ea061c2d10185055e16683dd07aa49f416c81fb00f20b443bb83910e66251c5f58c0b14ea30345918bdb033e27a4349815688134e3407c933f060a034c7684391872208e4204801700421fb2204d27d07ba0f547298777107a0b344a38bb717d65614aec439187aa0f7411c807900065644a2682d9114a0e4424f41e387aa0b442a48409183215b416c81e32af510262a482cd17720f4c1688c1513d201e453b83d506961eac0fd8735075e0ea45e58bed06da0d849e38409182e2f7439982d525351cd61688c150c9a15241668bb923de0f54883828525fa2fb22a4c2cd17720f4c1688c1513d201e453b91ef07aa2c943fe8a5f183207ec32687ab220e421c142812917da2f2ca61836d06c2304460b8bdd0a921ce437887348ffb0b345dc807914ee47bc1ea88650ffa441c84382850252215a3fec2d1182a0f543268c07183215bc3fe486b8ade1f3a432c3a7075a215e5f68bcb1ca60c2496f4845a8ee4d1c21c483d85a22e9c99a8ba490630d7c9ec482b9086215c49a480b90162a2a40ccc0517d22fecaad8b2090172a7c56f8ae714b6556c5684579977a2cac618955b17e5050e40c814310163a744ad41438af23a1413c814290334bec4058e9d0e6e42c2405c2a105463a0c1ea8a0e8ffb1eec03d82d90ef91e1e04886a725610aee33282ba8f031e043c347ebab1e0b449ca448982021a9497540b9842602e2070c0e1091105a63c981688fd305249ac47e380aa2e623e7c3bf1aad0e5e11283968afb1eb42be4419802a1062292c3592a5105a63ce81688887149422193e88f9b4d6c9aa477b997a32ec41e848d29591ca6394829889db13b45d2445388b2397c22947598f5e1eac6b6474b800601e416694528e7b38b46eb900f03a241e238fc285074e32da386c4c927e91bae3dc8edc8cb71eac5a3463390e63bba28cc3c50a31187616880031dba186611c800300f21684452944d24fa16b4a6045a395c226042488ae28a7f15c40f7427fa4fa425485385c504fe4294348861920be168c7ae86330cb509fe30e90a724fa4254375926b10e647ec13f909f0a7e47b47e8909b002a52742178c488c3b429c13f909f0c5649f484a86eb0b8a11e430e90a48dd749f459d90948c3b09fc84f90a724fa42542e28e631eba240443e87f1285a3f4213fc27f0e1a1bac852842f0c391bae853927d212a17142d186eb1eb91c36853927d212a171484d85a31eba240443e87f10fca21cc43f80450056391c722870d1fa203bc22a88f724623c74038905f012a025c11084ab209e09d464792368e1b429c93e90950b8a168c7ae853f214a1bae3488633209e12ac30c905e8a7f429c93e90950b8a168c7ae890110fa1fc43f280450056172c1248fd101de23dc152807120be1dfc14b853e8cb729e48274633808600ac2e28e5b04f217644398e7328a23cc431988270d1e089c4358e768b77172ca6c458f8b8a4a3213fc27f20be3f44853862d0b463d7493e909500561a1c15193de84ff49f484a827f214e168c7ae8a791fa2413c0778d4884ff16ec85385a31eba09fc83f8275209e1a1c2e2861914f2417a13fc58f214a429c2d18f5d05a21a1c2e58fd12992009c0779089054a09fc82f927d23da024449e9095002e0bc418285c5020e4f7c935808d001a16742d2928e84ff163c85285a31eba3f4485385cb2992422415280270d0e18b413f93df2129163e2d18f5d04f2413c85385a31eba1a1c93e8a79212a417c9128fd084ff398c7ae89170076163c13f83752111168e73190a5214e1a4491985a3006a429c73190a50cb6022c6008c6300aa413c13b877f054a3f4232dd27d212a16842d692330b46398c8528035214e16f400182d31fa22cf430c83fd20be21d443b8a790582238c476904f0f1a176413b860120fe1dfc384836b07b6061415289310d620a6ca27922913ae06e477a909e8b47398c852868724fa42542d085ad0cb6417c53c904f0bb2168c35ec2d1030a0b3c14c465ba14e398c85285bd0d0e49f484a86198c5a3f4459e82a328d916ee93e90948b4741fc13b8b3d19a514fe13a904e8a1b03bca3244af81de4852254c5550a25128e2b2851288d71ce42a28e36821b47ec43f804508d60434208405ba68257d402d873c8927128c6d944838f860b3c52b445d8b420122223ced721f110f62d5826e8727124464342b5856a3192183c30715062f9c1ab8c32860f0c1ca5c8b14860f0d7c1aa8ace858f44dc3af9132855713342ca428b8b46459c8b0875f22c909fe9438759060a023213ec1d5261105de72081ea817b12041638482817308446ea40af8f7601ea040c5c70d9d01ee11c83e0800710d403c8003059a0f5407b80f500f60204731806308620b645cc91ef049648cc1828b370b760bc41b0836d015e105405e8df50172118c27c8176817b039405e81c504fa42048c5912d218a43f480b83e5009a04049ae427d84fa3f1480f8fe700620aaa13ec2d101ca3bbc5e9887310ea026442788e321fe42ac882910921ba41543d18eeb0d2230e20e2c1fb297502f6072827d017a07148008fef1f9e40fc81d810106ea) (q (ReplayFast.packedGroup 6 0x20ba198c331000600d412585ad24fa0dac1ed896312621ac41da8cb113ae3ba22a4c10126110ed60018035010e015c18c8e6324fa061c1b092e7062a0c1418b82f100d90cc601a824b0b5a0c64731927d030e0d849738315060a0c5c178808b00ae28043a5806c85b73db47ba879f1ecd09660e883b31e823cec7a686a5029107367d18f950f3e3de20a4c711292504269d1899e809740cc628903c801b16fc0844005a4fa001418b8fcf063209fc00690a30b7e012c7ad90930292073414b904d0bb209e45a08cd110e61a1c413938705a5073618b804b001a00147ad831921460c5413f85bf2126417404c9087053e041a0a4c31700960034002831904fe428c2df8315210e0c141ed82cd0812495c1318148838b0f6c92b802082131d8c1c840e98d4a17041c8404ba4fa0c5c002800d214618f484c85d721260c640c38315210e0c14835836104fe0bc4973904d009a071482e8fcf06ea0f8c35282431dde0a7c04c887310fa57dc0258bd310fe213c411886d02120734074841305b618d431883b50eba339a0e2c005062e0d84973904d001a424c31e90990632061c18a830509624274239887f0c663f3a082c5cb007610cc202400d801a001418b81050e5e50ac8494105862e0014731800d0b960c6413f831505a23d6c8499087007610cc20284c92b6a42843b18fcf01de287a006c317000a0c6413f85c718a2172c182800d1f9e0bc4731827f0b8e2d04439887f07e61cbc2fb834b1eb641ac84c82430d4a011422a800b25ae259430d904d01ce11cc09592370cce4274234810507b60f7407c858301a6251c74d41059eb603bc2e38b4110ea225c01783f3020a2aac2fc410589365004524400d87e631443978e630b96188496e82d11f9e2d04439887f1eb6426482690d501de48dc22a8a1309b605ac2518466800b0c6418b827f05e200343b08259020a00140c2c5c30d9e4bdc1fc4005820a096418c831704fe00343b080050b860bc43678b39121a3f3443d89010661041693e825906320c5c13f800d0ec2001417881852122170c0824185862e31440e2831904fe00340028315060a0bc40c284b1a54637d43a48df8885b52a43a492a284b30c6418b827f001a1d8400285c3060a169435286a31f82419c32c88f110f60fe425b9064838b0c6418b827f001a1d8400285c3060a49f40e285a50d4a19647e0906511e200bc43d926a838b0c5c93e831904fe00343b080050b860bc4367890d121221ec47686590c563f2c1fc908c830b4194b04905682b347d442786a51a5d0416367890911da368a006c317062a00340828e632109041618c831704fe170c18a927d21023f1401783fd10ee23b443a88e3001a018c7178e31000a0d2c23c8691092a167431286270c52166430090550eb61c2c46b8197100605f435e8a9281db015c216808a801b0c5c18a800d0081039e1f284b0801b0c5418b8fc5001a41547a9831904fe001404c85c3020d003618a83171f8a3d4c18c827f000a170c006927d21024a8c841809b020d003618a831706e60034020d27d2101003618a83171f8a3d4c013831904fe0c1483186a51c5e38c400282f12c060fe4439887d109e1fc416f800d020a0104084936f01ce03b4620400586320c5c13f8315060a0bc40e2815920c629e493e9047210206148428e6323da172c7a987c11f8a005c658854905360a641b982ad0d4a0f8c12185c301de49ac2cb8873109e0b6c12c88230c9200122a4c5b30c820d2430f849f8016186a0c2c31702b20c5493e90811f8a0fe418b8159062a0bc418c827f038a0c1483182430d4a29e482385d924fa42041f185c310e621e441188df0c9202020acc317054a49f47e382a506320c5c13f830502b21a947e04159862e0a941828fc106320c5c13f87610b860bc40ac818507231b3c97b8e5a830b0c5c1528fcd23da005c18b82a5038a29e47de831904fe1d8417880050bc631447e44159854a0c5c0ac81850663398c79a4185862e3f320acc1c514f20c6418b827f0ec20a941788f351f7a00d42ec8005003a0614001808a800b0f8c2e186cf120a24340ac887b000a49aa0e2c317062a05eeb1482a1054a3efa0abcf5b1f023eec3cf8fac8293008493e82cd06c20db411c80c307ba000c21c82d101f2035406981490d5a106c4a3817a8293108c21387eb09d22d220a1c36d0121032e1e994251d11008601083dd05a2032c99a872c81970b3411c83dd0042032c0a183611d160c1417882d924fa0b44310818723de0f5423186191bea03e403680d501a6251c6fb4143a4fa092412385ad002e116a065d1ef05b249f406183d5059a08e41b68367012209249198247098e4e340c385ab0b5e4cfc00c80cb05d6050c036402198b60b4401086eb0d8d008603c802104720b341ea815700f2078c20491ef05b249f40a480c305a207ac5b18391038a0cc40fb8e8486630cc47454391874e0ecc1d68d15254e0e541828cc283c7127c452414987aa0f74166823905a21ad406594bd1bee16ac0a4824912fa0db4295415787aa0b3411c80790426055c37f80f882af47bc16c927d00f24cfc7319233114a1f8c0c382f1060a3c1c03640c382ae030c8f783d5059a078c30c8bf883c749f41688951267e2e8c5da8bf92aca19d42b5881882af030c03c8021802e0084a268b5a82770ecc78140c38472) (ReplayFast.packedGroup 6 0x27c8e3869109c60c5c18a802112a2027c07e8319238e465c81882a501de272a271cb6b05a20dac08442db94f2434a04fd27d062a03f404f859b05b6138c34886470c3e1d7c2b891908c8f03f41318b6b05120b44077899e8c3f027c07e83150b360c14896800505b600a42df826305e2062a2cdc4e30ec2001416d8029013e16fc07e8263060a0bc42cc818b1fed16663b082a50d22560c78e42db89c6027c07e82630042001418a8305063249f47ca8f7b0ec21a442cc88eb109e29ec1b9837526ca0b6a2ccc599054a3d02271d27d09c61d5407e82630042001418a830505e246547d691430ec600a4080861f0ae204d43fb884f14f60dcc0c144e3813e16fc07e82630042001418282f124fa3eb48a180290315027e07e81b5013e49f48e1409f81fa06d4010809f24fa3eaa23bc7610315027e00280290b8603f413181b5062a0c14178809f03161d84098d27d2325027e01485c3228244d43b0809f096e453207ec263036a001418a830506320bc41a5803112d2191c907887d10f2200446f88bd03f603f489a91551d1e1d84367859b009e1a8434f87af0e3a1a2c23b40fd860a00143238263241e21f440088bd03f60bc4018813501fe03f4098920d10f2237c439887f036a0c644b480210cce3e04749914f02e601c485c94fb228e505ca4d84710fb222c49f484e30d3e1b32333c667000a191c907887711da21e446f81b5063225a417887610d9e169434895ee8ccf00143238263241e21f440088bd05e200c4906887911be06d418c8969062a0c1489b91310d22013c25a82c68c8f06d418c8969000a098c18282f10a92023223cc2a51e39028e150837501460a3a131c1b50042001418a830506320c5c178834b24fa11e413140719cb621f43f28873104e176413c804307de39dc3f994051b6a01c2273c2791ce50b7e72d887711da21cc42782de88f300c40c3846708c618cc333930b10e621f443c8877109e200446f88ed0cea139c0e88647011a40fc08082df8d2211e46e285990b4a0e9c16f447987660eac75f84788c8f00c402886590d221d84027c04f1b89139e0c3930b10f2237c439884f07c6139c81090231fea03c453d86a5281608841b980810e161c3c95186470f223f9a273d30b10fa1fc401880ef09ce46c434888f7198e15e68848a792199139e077930b10f2237c43988a11a1a05ac32486590af2502c38484a309b6139ca0891a68c9303bc686816d024a06fc985887911be21f43f8887300620f8c34888f7095e358477d8649109e090c3d1940b019e0f4438791dc8ceb096479f8fa31f423de40e384950d4a03c43d18a7b0102054c0bf93a526d5096601881d104b23d2c08c8f4c8ccf3d640c3890110e621f443c884f10021fc446f866703a23ffc028903c8ccf46bc89a91ad203e3ccc35287a314f623dc378808129024daa2dbc7610d4a1b3c48286751211098e18c86672062199c1828ff70cce0a2418b81d70cce0a2434c8319036a061c182831705e23f6c53c82630b6d1a660108f41062e075c00281b5205a176413c87610d2247e447088e50ceb213c4768a7b074e1662144c315202d0456348824307ca01142eb8a7921fa18b408a882128f60a240094667863206d40c38021000a0c5418282f1005a07447ca912d232a465c8c980ef048604043528691095e4314333918b0bae29e448990fd07ca0452333d1e32ba60c942348cdc825b20043f8812d0026019405d4659a26e07448004649a16e29e486e4647833e0774704901f102219062e98a188c7b02c403280128c770a9408c463588fe0bc43af818b225a3fdc15284148c67074c0ea847f202e408c8108e951fe918c631881d503a6407a318ca87235118a608187828c4b1a94989447f805a11fa0dacc510369187e95a91c08bf30ffc00541b5a4fa06d223fc02900623d020dac1b5211e172c18c872f0016187c2f38d9b25b657441b585131c3611fa2dbd6091fd106d639781b48b2f08c40f541b58c42118c23381b50b96186c1ee85830a5a4cec93d4349901e2474a5f41b5836a0c5418283488b033cec1528f808af346548cd90211d8a44dc7638eb4872b170c2e3919486930e542588462836b386c10985cb036a16d42db8ee9090e19dcaa241b58b96119c231852f042651d4725894706923ba42d9861f0c760c6400541198ec2170c6c240df830a169408c40c983a200b408086a506ea498c09a406d820201b40649113287240c2064cbef00621714935887310fa21dc8fa880111da04d432c81d107562d4c81a406da24240fc8e583750ffe20ec94440518b8e04043529486804300d418c831724fa092c2d680510c7a065c1b683db00da000c01081e3289a45740da845927ea4ca2036c051032e0f741ed863d006a092c2d6927d06c24b9c7318063062a0c1418c831705e20d2c047808712c61ac40cd806d01921c1c650955c8193037c6228c69151a27341e885810192054c11392a480db15e435e806c8af30b4c9e0857880db061c03645798a0236222b5c003010d0ed6323896b10450cc6352921280a300d412585ad24fa0cc41da800306d6021c4b1805100a60f6c10c856b27163ba22b5c36b07b600d493e824b0b5a0cc41da8003010e014c02882191262258c1698aa31dd10ed6500836118862e8c031834b05a2318c1b682cd2956319461a82811056)))) (q (q (ReplayFast.packedGroup 6 0x11e47d243b78ec212f43be8f5703e62df21c1c03102910b6e04f8005009e040404e8021062a0c6418b82f11e9a074416d84bd058e3eba16dc77d1f6a07cc3b28b7c858f171498441b58b3a180207fc02d03a2062a04fc31900420c147be800505e249f407f8761013d03fe002804f0202008418c82f101fb3ebc2e29309017f07447a6409f8b861b3c486887b241e3e9c7958f40809f02740108005062a0c1418c82f1013e06d40278f79020a023407e8f7a809f49f40278005005206d41828319011a027418a912d017e07447fb404f800a0c1418c808d036a027c18a82f10696013c07f8c511cfe3a0401485c307fa21cc43f85f7225e011420794150cd6167c2ef955f02921d6c3ab93d081ff00141828319011a00a40da85c307fa21cc027887711da21e446f887f05e21d840a4859f01fe505431d8ff881ff314404f404f813e31442bf8305063202340028029036a027c178834b01fe0b1c3b081d125f21bbc3b081490d42170c1fe887911be17dc02786930d16380c9e842c781fe15fc1828319011a001401481b50b860ff443c88df10e621fc04f85f7062a0bc41a58e7f225e011416391310dae18bc26e875b0eae4f442ed846f08210b1e1828319000a0fcc010831505e218cc2e942598a5252a207fc005005206d404f85f7060a0c6404682f1069603fc1828319011a00140da85c305e200a41fe887d1002483404e8315062e44c425a825881ff170c98480ff263a0ff443e8801241a21b43b092f902921bbc9f485a50d4222bc4568861122238ec32982a107060eda12cc08d0efa07cc20a825922660a947fe42598ebe2df20dac09f060a0c64046809d0042001418a8317226e3e0401481052286171c1fe887d1002400432c8ef1229e12d43be915303e61d8c5be40fd8ec2160406f8f3a817f1d842e18ff7054a265423c90df085a44ea04fc319060a0c540028021013a03f43be82f1011a06d41a5809f24fa023489f9141225a1d8c3488d470016364204fc5c3013e45442a69134813f00c42e183fd10f2237c05f82c7013d02fe01880be836b455489b8f8122a616fc014876303aa0fac8a784b7228609646a340fd860a03f40da84c9228506d61828319011a03f418a84c9225a001425a913d1e563fda07ec005060a0c6401089690a860c5417880fd02064c2432c808d0d46040c4b48031261205243418761226a19247fa40fd860a0c64046800500620c5417884b5229a453c89880bf8ec21a440a485a51b89027e348804e813b0d2c1788305000a06d407e80bf063225a416d83150042027404f854d00621d84985887911be02042d28dc51e5e1a448a884b5229915363b092f900624c2c43c88df010216946e287af0d3e1a84461854d0d221a2c74793d08ba712d4899409f862a0c141a582f1000a00840da809f01fa02fc18c896905b602747bc913500620fcc21c869109ce42dca3b8a79055a154686e92911fe905fe26d9434813b4c2c43c88df10fa2004439887503f6014635280810eae502c3d4884f0f461bc407881530f3e088453d819f00a20f8c01f8f9f0aa205fc1c088030c821e4201fc79f01e208844278a7b033e1e8c3528101048600c41f18551070218b4411803f0692174ca20403f807e02743e345518de20f440a98101048600c41f1886310ce218442c8915040e23745e694bf019e174c3448627056619c216dc1b5063202fc4b48005261621e446f8873109e03f401883f307c6008418a8305062e0bc416d8ec7226e3b147d08e9902021e7c3528a7b281608840b680810f5218cc259c19f281224bc77f892d111a00fc10342db813e06d418c80bf12d20014985887911be21f44008873109e03f40108315060a0bc402891551f021964985887911be21f44008873109e0144018920d229e096425a915284b34ad407d8763001a154434e8515096502fe0da8315017e09640988005036a074493e902c84b302fc12c927d05b5166e014848888ef0c948f142db800a07441828ff708ee03f42df82f10d2216da12cc0bf08ee03f404f81b50042001418a825908fe3e5416d901688ef0c5423b927d232911de18b927d03ad02fe04f83ff017d0ee61dc8a7a817f02fc0028315202e06d48c9919500423e5423f80fd013e0b6e21c869101de48548629477055a4a4453c90fc817f0014010847f063206d40c380fd060a0bc405f8ff708ee40ba05fc005004203f40da830506320c5c17882db02ae02fc8a14599808a4eea05fc10108fe061c077818b026a02fc3fb83a909c7213c53d42db800a008423f8319036a061c07e830505e21d8416d818b228111e6152862b0136499c9bb888a85b7001401080fd1e56119c2cc84b51f4d03f60da8005062a0c1418c808d01fa00a412c818708f2465c8e291c72062074492a91130d2203bc66382da88f30c6418a8005036a03f412c8187261621f423c87f10052138c8d890230af31a4447b84e70af1138e1788319062a00140da8305011a040407e8259030e4c2c43e8479193e098e014808d0202098c81f44798fe246bc8e8903d05bf074423c426385be4ad212cc3ff013d03f618c8021036a3ee418a8fa3000a0c14178927d1f7616f47d7930b10ee23b443c88df011a040412c92b4813f008418c80fd013e098c93e8fae84c7098c0da80fd013e0c6493e91c484c749f418c826301fa) (ReplayFast.packedGroup 6 0x3bc2e2872480a349f418c805101ca00040028047009e027418282f1013e02fc0e8903d030e098a05fc319000a02740278047000203940288101013e0bc4051c1872611027e01491c5206207441528933222629e477b8ba480a30b440008047009e02740108005062a0c1418c83170b961cbc30d92d70bce4cfcaa0895127e60f741ed82cd036e102410c81d11fe2224c8189035246a20dc051401383a23c72000c001062a0c648118319062a000493e9197008e004c8d78e5b10fa1fc48d88005005215e2009c315063200048d8927d232e1714023809d060a408c480887d0fe231448ce88f71112442421691a280030bc418a8005009e011c93e8149017e004c8c98c51062a0bc4002809d009e011c07e927d029202fc8c58051000200a40808305085a01141f2891321fa22343f38f1c80a30bc418a8005009e011c07e927d029202fc00080290202090c8c683e7013601442cc918a80a349f418a82f1000a013c0238149017e0144009c00105e20c54002804f008e03f493e8395029202fc352802902021a4425790c5022a027c8c54001a4fa0bc418a8005013a013c02380fd072a052405f86a500520404121830500021b3c482890d0fde004c8c98c5123160f9402288f70f8e43f404d842d2319004e000831524fa0e5402786a505e2001400986cf121223b448388e3121a22743f7809d008e03f40a480bf02da074c0df869101ce194438781b48027000418a927d05e200140278047072a166a000c2f1062a0014027804701fa49f40a480bf019e464c0098029020203bc09989390ff20c943ee800100de095c01e95cb2189033e0098755062a49f41788005013a013c02380fd072a052405f81d3232206f435280290202033c2c580ef0d22395424d90c5112a0454427918b08ee1e8a067c577096a1454314918e802705243ad831524fa0bc4002809d009e011c07e80bf03a606fc0b680cf0fce2254009919301cf3abc077869111ee126c24b90fd23ba11a423686572319004e002831524fa0e54178804f019e2414a05809d008e03f40a480bf0eb61d540e99191037e071c0de8eb10052040412183190bee172c628918b07ca0114073888710aa004c3d180950691039e38480ef01ce211c50940e78a0217dc3848eb10aee12d40058515231e4b5c45490c5069211c409540cf862a49f4178809d009e0e541828319062e033ca05890711c6039c7998c510e5e3514005850119824ee4451951281cf0014027884f0f460c9443f81490eae1d6c1788315008e49f41ca80bf0d4a090c1a580e7218a478c8c583e5282e175c41186270df1039e13c87d0819f0014027884f14f60dcc3d1832523f6209c18a927d05e2008402380fd072a052405f816d0eae1d6c0df81c71d621a94014810104861bc40739193019e462c8f19203218a010c1f782ad1a6652748c6943b0fbe43f2067c87f07ca526c2eb80cf1046189ca2040e7800a013c42787a30de20c5493e82f1008e0e540a480bf0eae1d6c7578eb10d4a090c1a585f718a224949e8918b0c4e039a0a4d27d01fa011c0278005062a0bc48ca88ff232a0f8c7628ec7072a1a940148101241e55b4984887302e605b4aaf8149109e1ea42598a7a81fb0c54810927d009e001402382f1051200fe0fd803e817f1a940149603007e3af444d84b51d7100fe2e186a500520524907955f0eb61d5c439803f10e9027e00280470052013c0808021062a0bc49898135064a1fe48f188e3218a480c3c6405198a2464a023c005009e0274010831506320bc41a580470f96014404f8fa31bca378c1ca8f95017e0a0c79f80cd80620f8c3528101030a0fe4ab693090eb61d5c4398879044206fc42788df0f4629eca05815326d61bc4431886710c2216410388dd065a0254313825c817f008404e80470f960c5404f8f9500a20c647d1800500620bc402786a52c060f8c1ca8de31bca0404121834b1ed618b4907956d261221cc43c8877044247d4427882311be23b43d18a7b0d9e502c0a9837b06f21d6c05f81dd111a489c14680cd1582510205fc6f7102a204442c88d70bba0cb204fc0210632001404e804f008e014404f80fd05e21f2c7d78101058e02fc07ec2f10b861d8457f80ff1e71027e028809d008e1f2c002804f0202008418a830506320c5c178809f01fa170c3b08f571b023ea40f9863481fb3ebc7da85c504f9027e028809d008e1f2c002804f0202008418c82f101fa014402782f10d4a170c3b0809f120a1b3a04fc051013a011c3e5804f00420014178884f114229ec04f8f411e560fac7d3409f8ec21a9404081851b0224241d388ed1dbe3d0ca5482590a2a48247a24051813a011c3e5804f0042001418a83191f763e847d6809f0f3d011e18a8021008e3e84002830506320c5c04f805102ad027e0e88f4a80a3132418a8021008e3e8418c8005060a0c5c7d981d524fa055a023d27d0632008418a809f1f46170c02786a51bc637941218005060a0c5c178834b1f2a073478d83e3241e03c41c1870910e621f443c887504421d6c8fd88a11002237c02885f70b964814a088f9b008e0b6c7b5862d1046174424f42db80420c5402783191f461a940028f9500620bc4b018f9d013a096479f881d1f31027e027809d0042001418a8319062e0bc404f82db0d4a170c3b08383076e03fc7a043eb84b2)) (q (ReplayFast.packedGroup 6 0x7461d681cd825201020e4c67719bd06fe26580fe83774dec95e8481249a528a0dbc55b037506d61629588831726845b8848d16ed06160198db700064b4a051c7b70e8a160a03acaf71806300460285f1170a15ec03c8a7300ea1fd4a14953f119a23245e38807122a0b345da866501460eec3b58bd92bbe217437891e90266035e16a86bf024603fa051cc0517d252143858a1880eb17c403a8be91746301403c8a7304523004b1883a913f6558c235854317fa2fe405185631cde1314230407580f208e460081ad077a558c06b80750a4e4eca0bdc94d063a00041f0415998c602dc5b541578e561a120a4c2f705f209fa09acedd05a2576a099c22129c504b634b824e82230b54083c6bf01fd03b601b80ec81bf0c0c3b080de820b000494340ff80020c8a05ed3c11bea02f2039c6772782584a02ad5cd181101060208021a10e008402a90851f8a011c43b88ed092a29e482a4055a10e01cc7a98021269a0ab402a825b20aa3f14073c5c5022100860398f531cc6411c84285d900e63d4c91981cb004209fc837871304ee1fca039c0e7210e17147e2890110fa1fc4077810711ee001c82a953314f2411c07f8043210e1714480887511c621f43f28873104e00ac13c85d9275e39dc039868120de0c940b5870900020dc2073d08701ce29e40bd40e7a08e041408a9085000a039c13a906e822b00ac27340e7a08e010c0739086820b010c84385c50d0e24044398827020a41bc13a80e781ce54ca082c043013e00148428d3d05a5027e04f80031ea60394843927d21021714480887d0fe23f1447b905514f2411c021953304f203fe13a80ff210903f627980dc813f49f484390810b8a03f47318f53120221f43f882d101ca3f1499f88f720aa027c823804328a209d407fc00520dd03f61689087210a1a446a182d1210e1a4463190810b8a03947e2962908c600bc77d8df50d5e162c15e84691802411c30e82791ea5039e0778fc4819f0af41c683d707b202e4b17406d80da448414f903e81932cac05b8bac817f1e043b340a3abf61124a5a409f8bd60af495f823905a502761e988da80ef1c4c13f404f8b8a0a8c598946e809717044b340478b823bba01dc5eb2ae1004e0728efb092e162c234861c801f0c34a2d400d800248ca002c09100030274006810500020014009800f062e075a002c013001e0034002927d18a246e2002d27d008e01141f28013001e0014014804f0202090c04e8315060a0bc49dd902f1e6e026c21691ba802700ec0008005008e00a402782f10b8e5222007c03b000a02fc486887b24fa483c0278001000a00ec05f8905109e29ec1bb87a3121223b448687ef05e200342e580770d0e003c02385c30ec200a402586a50486027418a83050696027c397861b0ba2028c1da91fd002610b481340a385be3fa204fc6870bee1c243d7861b03f617a40518ac107d2027a05fc2f1009e000401d85c30661028e1e886f127a1027e1f283e7013e442a007c7610b861a9415083750c5a29ec0ac8851120a20e4364828f0e12003c30d85d11be1027e8db91b304b246d203bc00100761d842e1804f000a011c01482f10b6e062a028c2d100f229fa025c7610b8607540c5400d809e00ec3528001000a011c01481010486027418c82f124fa061c025800d03a201448e180c9026a44443fb887f00ee46e41f280450bae526c9dd882308d210fc32b91ba80ef001400081d1008e00a4178804f020204d43fc87dd0076189419291e321a203bc0218d4c80a300340e88548801b1a940148101207640bc006930907fa0e0c0e488730eba24bc271404b800200ec3b0831924fa061c027800505e2012c07f87610d4a0e0c816404b800200ec3b0831924fa061c02786a5000a0bc4025805107062bfc7f440518ec203fa025c31924fa061c02582f1000a00ec00082a50ec2013c0e883b906e63604352804700520404121809d062a0c142168a7928420ab402880430bb209e470089531052098441280932b31014623c90ce8097000401d831924fa061c0278005008e027418b82f106961d8435280290202090c0c584890d9e0e44815816d120a24247078e0d109e23b43d18a7b06ee0e9c025902904b2409c1f3862b2bc2208c3478ac10baa1764a52404b91421a9412183e9095a504428a94a9204e18acaf088230d1e2b042ec86f88077000400280470052013c080809d062a0c64178804b207e07440288077013e00ec2e78405099212dc280877d239e473409a961d0fee1454a24409fa07e074405191c680ef00140008319009640fc023804f013a041462891c723920f8c022809f22420a7c0778076813f012c18c809d020a471c1f18c5123920014000903f03a2011c014804f0202090c18a830505e210b48e5809b14f204b486c888708e501460258319062a0c5c0f984c9238e0014000903f03a2013c08082f12569012e1828315013a012c216927d000200140238029009e0c6402890312afa444a028c31500960c1404e842d063200140278101008e014400085c5017e01b615082a51fe1012e93e8051000200140238029009e040404e830506320bc40368a79013e171405f82a5206a3f84935826310e6559c02540bf85e227345d2806b07f5027e81882a5053901b618c927d00020014023804f05e2027c150806c813f3fc4889911b054a) (q (ReplayFast.packedGroup 6 0xa14085883f054d008601082d113061a1c1678a75151a09340ce92872466131c9c68913141e07fc742804f07710676546810700420674558424d804202420cec3a1075a2b4c21480ac820f00845588af3020e067453a8a8d075e0244167868700c64a1c263938d12263a145079225077107fe05b8091098e283a0cec0212466041c579802115620b444c182cf151a0ebc943938d12263cfc7d08f6b016e21a20c0c3af0499041e56e81070a022bb2083c39f15e600840838231077a2a3456981810a86231c0d7894d03d9060639d82d1130608ac0108ab10f864c5c35f86c515e2060416a82d715860d9c16785b083030b444c1822b0f5a1644464885f06fa0a14a754107873e2bcc9e782d1130608ac0108ab1091a2ba456e952715e228fca82402185a2260c2098aed00420e7c1e383c507762a3457980ad1ba62b4a010c41315da0b444c1842d15e21ec401087e10dca02b45468181016e157457593dd074e1d1c569402185a2104c010842d15e2260c5768a7506c22b0c378834b15e61ec411582cf07b62a84546825303fe2b4c0ce814d0782150c083419d951a2bcc3d88983045602b49e780b70766041c266901c80432bcc2098aed05e21f0c168898324fa185454680ad279e02dc1d98f03203a405c0ce84cd08160082216c50715b910a63a381fb256d104e2808adc881f4d8c5e4440983e602b2202c5ab0b6609a4ad943458f3638741a2830d09d50aae3e2823d05550fee30692b887db228c30e410b9086217c08543eb8006495a1f3c0491f0e1a1c7c883e71ed218b479e802f1cf64f7a1f3c4ab111e3e2c7c488891e790f969a3956b0d350ca6a038af48593172c2c1861a807f0bec01f41c78546436c2e382fb06510406352802f07c60bec47f81010706483c3cf828101e221cc0e387a902da213c1648a7a86530a8c73280cd21b5041e378941d119a216448a832905aa041c38c424da71a0934002896087731cdc4bc41c5800248cc0e243b7833e4e621dad4770bde121a03fcbc700fe5244020439980f21e9a1cac61d14290e160d580792bb90ae62f4838485130a2442482b8872315ac04541ab806a06ac962438d8c0a25921c5c1f31eae02b217fd3bd1ad10bf617f82fd04fd009e01385bd12850e266df8428870b10bca2f43818e561c84191437b8cee56b21bcc21d071217321bbcd91092236321bacc1917da196c5dc4207805a00a479f41d787363eda0dcc4df090104360cf820710ce0e02074c4630159004e913921b05190026004927d20e1002683e80131ea21714480887d0fe221cc004869120f61a1c1f991ed0b96005c7e1833111ee41cc829810d017a41d4a4f864308b5004e0048691002500267e180e91ea20024829922520f900260748f5101de002483d83f30b9629e412491ed208a012400a801700860cc46589073017a178c44190750c864a8c6a892f103721d4430283ed0c4209fc2e389011df61154439858b02d621fc1dd8413096235ec26d94010caa08e451a40e98012004e731907a80130fcc004801320f90026023887d0fe21f94439884f0b8200bc7a8837501de411477d8a7920a6026447b943d12e2075c14f822505e21dfc837830b20c21a941bb80e90f5a0c9ca5786a9001255621bbc5c10a960e42009d0710d22170401a8fc31dde21d443b889711da004c24a94230496414c13f85ad25e23b648378e4316ca0f5c3584087806a3c1cb1a87a7010d0dd67a8954309cd0d261188b00866317a4afc42818d4a0becaaf41a7885e35ca0c5c73d0159059610e852d24f1042e0cf82852c0103ce265800a81672014404881302ca4c3a056cb63082a0a0452e834906ea2dcc19882d113422c8c03580ad044e4d0c40188ad27d2127440388cd1012059472e840702aa1bbc4a4894b0a022ddc0c59595248e1e642a180c504262d0c07983d301660a3c3d894c7021628bc28d86a3095a17ec2fe8b751156229c3e981a70b522df433482bc85030cc416885050f860a042fb924303150a0619882cf16860b444d0850516ee0d243d88b23015a0dd45b987fb16c612345aa8b7106ca0a0407781d920210a061a4850516ee1ec4591837516e602b4377871d123a20d4140433186922c8c5bc837516e60ddc4d08f0f092229741988b7686ef08e45b180030a02495ca3840ad96c602b42848a5c815b02b41a4437589e62d8a1a4cb7b0a0e2d8a0e1c1c30c0902fe3d58349122a02fc38b892b0f1623d21a4c7ab11fa24a422843318a1e2d8a056c35f1645017e3c983d90731016e242805b015a052c951838b00bd0cb63988d6f0dfa48fa191c21d0a9e528a18cc51524110c5e2b785672bb50c562a78da71c9a0c264d08ed5144d0c16222826e83f70f240fd42df899e01220fdc5730d6608c43dd83e10f9e0c249be82ec82e307ec0b8409d83f60272065c1fb01950b6e0fd834880e307ec03842c983f612ca066c1fb01990b1e0fd8a88857b07ec50c429d83f62362147c1fb0fb10a260fd881a840f07ec103427d83f6235a13ac7710ede0872139c2c92c5d098e02e827084c335bc4c2425d94620b44396425b8bd21d3212cc38525b104f61e2813d0b2d095e88782a32385093e2e487270c35043604d810c848709cc02441dd9bfe052a0ecc42f086601cc21b804883af253483e41d58d8a461a0e9c3a326c105c60b8817503b1) (ReplayFast.packedGroup 6 0x49e2a288ce8193013c0288c0101862cac1e28231029a18543cb82d309e614c43c284010ae214fc9e095b703520e3c71440c38116042c028804f17a2030c1ae8a7f0a122bda059c051009e02ca061c2b300ea30c45e883af0116042c02789bf00a230a411580c31c92308a061c04f00a214c457b80b3888a1e12050c86f03fd022e028804f011501d6027805100ea022e2838af680eb01d453f8509180101d6028804f0a6201d4044c56f1e1901d6027816b180201d44df80c905662cac5e883ad00a230a4027816b180201d4595810b0142308c4df8623091a305203ac3ff0ade0b4c11887bb0fc23c4c1e4837110d64df495e95a524de1734370874108ca49da028d3331815013e0278b2b00ea30c402880e5056602240458c290f5a02cca68810b059a54fc9058bbd17a22334464880710b2245442f93ed17e61dac5f186f102663b8c9ed94bf06ae2c2409392148167022403a8c31009e2cac15983b300f247bc0208001094d022e04492730a020712044c2b3009e2cac03a8c31181602242a1854b27ea30a2044c04f011201d46188b2b0766022c40988cb0166542461440b380a2013c595822100ea5074618408b80f2013c1dd84a717a20b340288b2b044201d461882392752104c0fe819b1846242c3a88c2907aa0f64a9f962f021650a4a8b88cd069e201c5f181790dfa0d1c031954081130b345de80751862013c595805104422fcc9f6886711a254249108c28809f302c02783c524661612027c075186208e402880790112534415982cd177a302c23c8bf3009e0ea414290eb2a9a3b6a044c1c5000647bc4a8407580ea2cac1e480c280eb01d45e882b300a20eb40948089015e47bc020408980a201d45e8812901120f5403a8bd100a2002476d834f17c61bf43c340898f7608e40bd4075878e030a039c06b075a149409480b280af51dc03940338066068a026c089273e07840a7404b97d61b746754047a02a0a948b3402d9cc64744026838521b200d40458057239201d4173903f231209dc539818504fe00b493e8277207e17648e3804724ba012a03ac04d1cc647441c290d9032e462413b923306f63984285850500e90dee343804d070a436473191d1032e462413b818d04fe1684a7e80311ce50ac657b837b11dd013601a8247009a00048c4818d0309013613f8435238e10c48e4843723a214240d590d9000600348c48277009a17640188ef310e621fc20882b119a61fcc1ab848f12e906160c290d91cc6474426684d1207e09dc2ec91c708ce33445fc868700064fd42984443985a2eec32d8bf0881707cc0c543d1832e0b9a159cc710906322c9998c8309021ec42058c7f0dde11dc549822912ba125c2a185710ab6565420a8c81119a2324a9f87390342110c40388b110b2245445b8c3f29ca4cf41598c4d0ed6315c2529207057a176c45a42b383421ce43d886ef04520f441ab8d5d1dc64f6ca8c857d08ea09e41598522892f4ccc240870908ee102c2c64489829a0f14a874483a676318a0e9c2290b22492c0e944819912141c63144798ae2395a23bc50500f21424532413386ae04ca205c4f318c5094e129901c85e7102c179447384fe05d47dd446fa4e608f43e2805b80b64f02236d27d08e60122230c2d10a0a11b411e9273059e11541e283c707760c2c282927d0d4e1f140248e8b08c216c490b846f08e7361c238ce6d23d911be11e87c509521652236c501011d1186add848288bf20645da4455a50e48cc263804888a30d74085444587fe156c9a540c3815e08e4061443f899a387a216c54b2c3602dc6d7442b88de0af217cc14905f6010217bc23504fe010417c9068846b08d489a8303011908d617b823488533f6c7f08fbd281e3f52140cf411e9a3cec79a8713050110661528d64804f42f48b18f85004e459220bc75f2ba90ede2e5800524fa35521d1c3a3076d104e1d895e487f700bc1fd43eb8f360faa205c2fd0d71100e6f5866c871f16ac1c741a78bd2069a05cc20901710df6109837c8363084c0d84401803e106218ec1c529310a8618e831f04fd030615080c087f70a8c2c743eb8f2a2cca1dcc7b514a10c9e1128326871f16d420b437d84120e3a0d8c20903610de64b7833d06f10b9e0e2808e854f1b2c07f41b3942a112415384490366545433f840308bd0a9e200845e84a70f548074243a50e19ec11b82cf039e48cc121424d816e28a43268a2c8393249c639410b981a042c9998c2a82170724619824d165a094c61782d113822ebc05b83b30b16338c1678bbf018e0a9c5fa94e702162042153c2a704a630bc16889c1091a305c3e18c0305ce02f4217924285cf094c61781c91866093459682d113822ebc05b83b30f5a0e742d342a784a630bc16889c1091a305c3e18c0d18060b3c33b8541054e19dc92183fb0e9e1912153cdf5017a10ac92142958dca394a061c1c507d6030a0e4c1c9185e094e2c594cb091608e460183eb182d072660682d1138238fc5d78c03059e2efc3db867705a227041268b2d016e0b9c10e81c9184a1c7c5fa83bf2bd507262b081c8849b30342b8931b180507fe5ff933c8043104c01094a1047200842098aed1b2a0fac56e419daa4a03fa083c7bb1ca61d0c3bb404f852a180c00b801d07225502010c2d11306041c010839f077e0f2456980ad151a02dc1678aa1018e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c03780b1203d0bbe0ba8d20855f49f40a8c07902a20abc7cf8003038a458c0108bf906be53446a242afa35a464c80f802b24d621f43f885c500c6039447b910514f24324a32928522c60004166938c82a3464c23182af1f3e00ac8d6926b10fa1fc480f88f702a24412157d1ad2326407c01782af219201e4785919924d621cc43f812b08d21862157c2af00060bbc7cf42afa35a01e415781ab1f3d0bbe8c9802b00c610e48d6926b10fa1fc417742afa3261714480887d0fe2018c15782ef911e4414158c8f7203d0abe8c98f9f01ca46640229533055e4a140e29162855f3e7c8c9802b24d621f43f8901f08c623dc255910483cb050497e41cd85a200cc1778a3083274b8c91940f1aaa24c2a05cc03305de0b443e19243146100ce05c80f11cc600cc1748193031a0b4401a85a1055e113c93e85890b5a390c3eb81b5039a503c7ff9155054643920e6d11f207a0a8c01641b5a0b63f3415190a2817307340da803305de0b4405c81e5005a00d418f827705610c7e1b490b483cb00cc0da80f1039a0794174818d24fa02e4389832b063e113c085827708524104151904c8657113c08582770faa10a218fc03306021c4c0e6927d1cc6061c3438031241e21e446f86cd045b167c40640b985d2064c16880b9006a162205cc0f1059e02e20f2c50b05d1073645f80f0836b398c0da87c30d3503c6b1282e880670ba40b582d103ca0c5473181cd0da20cec01a8033055e49f491980091132061c759846305e24c1407882370776449c08e8588839b0b446b88e630399079618a82e9045a050416881e5246616846b893c909810796174822d05a21b4493e803508ce07942c4431585de0b4409a8677006a56b217fce6305de1ef424c42ef8a021414174c2d1011d0b7e219800a854f4ccc6a1428987a60a2212dc42f04b503f607e95d2853f13c46ad429993f227cc2a289f080b34f0402c427593a60f1c5e4423b8476034cac0855708c62e0c4a38e4b0719096e2f488c10839095615280d682970a440a5424f87f2240479e420d8e26042a0ffc77d099a03fa0fecbab0c9a30b20f7c64d1a0106e67c88f8703723cf20f0c021025202b208dc079023637ac22b8ddd123d075e1ee83db173a0afc1b08332839b1f0c658869a819b0bec06641c9812202f6731800502d254042e5889f23da03fc4b282151982186c00c85e7017a0724169807b267e55043c981d6839319f416582ef041a4c1c9db40bd8b9605a400291ed002e0cc493e896524e60a6405e82cd08b636220b4c7bf00ea227c39783e10416083428381c9059e02442dd8f710bca03fca1882cb02d2160a0e4c7bf0e5e0f8410581c908e250c20e4c72f1cc6534493e92ad00920b4a0ddc06b1749028e0518784834f007400b8390830b0084207835906a632ca051c38906be28d203ac4cf1b8e01d405182d10d7505e62658f24814701d43a6872701461ba40bc8001030905e639380750c41028e03a874d0e4e57442da84cb04b6172425c80a302f25334a3a935f08a505e69fa8d8881471c9c03a874d2ba216d4265825b0b92028c2298178830b01d43a685eb0309036e094800880eb01d416c87270b92036c168824f1ba2179c13a80ae81b71404265807505b210dc06d82cf08d9036e3dd8727085e17241278dd11b12179c1c7827501b606ea03ac50109961c9c25c82d9086e10bc219807505a218340ec8049041e396412881a70a1200820d3c5c90d7e17dc1af81a70e360154035891b1d0e23444ff93d7039101d63939303063e142401084d309e61c9c2e48dd1049e0b6421786bf0bee01d445195132af60d7c2054075a77214c46c480751c720d7c1c786ef0e3228bc0f7891b145a289c05688d1241507265118a2703921bbc18a88ba839328b45138da7045250720dcc8691ed1069e0d3927d07cd069e3938f910b9217dca1584cb034e188496b8f871f123d842e284670372072428485011c720fd4010925f10e608a490288c483731c9ca1584cb08ce172412785e71ba209d4269838a83531bf495641a386c20a9a0cdd27d08cd061673182de82f306e49fa813482c701ac559415b88be2e8a0a7c3b10399051e1cb86d91ca104ce37a85e309c904465fd89b5091e3002064d2dd255a1ef40b192db0b0d022e1b5808b048d016613580590769022e2848079268a0322036c08b00da408a06bd0e7053e4002064c50506d609242d6850906de0edc93e80170f86490c22d813481870ebc5c940b385fe2872045c06d065501d66bf8a23092235f202fc3db021d014612a875305d1006e3de801a809f01d461880511852030c2a5808b0216013ca1488cb11d2017c5e883b10eda4a8439c8c2313a602cc57b405f80a230a402789bf00ea30c406194291196204c4aa822b12ae0bc42168bf30ed62f8c4668859019229fc06b834b09ee30740ad808b02161bbc02f82d5065e0eec45891f107321234156852280bf08dc1dd83e1028e24ec02f86e70b424b1a06bc0c914fe014461480751862030ca1488cb1026233448a88590116042c02789bf0456255c4aa950b17a210b40a38bf309ee1dac1dd8c1d17c62dfc08892ae8193014461480751862030ca1488cb1026233448a88070116042c3d6804f137e08ac4ab89552a7e2f442168bf30ed60eec5f186f110ba0d5c09980d70e31030e06180010191) (ReplayFast.packedGroup 6 0x13dc6ae8d58812715bc6a1407b80f602540498d62812b286c1538003267e025404b80b10ab635ac5b58003059a327411c80cb1a9e03e40698c630fd2556c68c8751004e0e6a065c4491cea57ea058c2390006051204bc239000616142af8bde812b071401380ae81270394709855b036501ee2aa93f480cb0e7c2c9405387fe116a025d27d0871009e11c800301f2495c025802700f20b441e383c907aa4a1c12481cf00a616b474d80e9030a008400481290f725842025c027000608e416683c70492091c1ea84c72a8216bc00c92f2807f358c5b58f031ad5009e166839f07b20f540e786a72c6a02c418583c5077600fc025800324fa073c35382cd2c6a0f641ea80b105e20c2c1e283bb073e00fc11c9541267e0194013834101264fd4001823901f2034c06a80c524ae0b3403c82d11706155c2d984230872025403d880a812701e4281881e804f000c11c80f901a603541ea9257059a0b441cf8009004e012c0c38097084616cc5c18275012645c204bc0030872056a032ce8b257e1c0c7384027a7ea000c11c80f9018a55041668341004e3acc02580cb1d05012e168850317a9009e001807905a203941598415009608ec62a8021186e31140cf8221004d012e0c38e8323ee147487b869121f100fe001927d047203e406980d524ae550416680e50096119c4a38543060a0d04032818701763a0c04b800923ee032c28e8f6921f2436c01f90fa819722640e38ea91f22040489440bb85a22e9c02783750916110a04bc0031d062a3c7b282a304ba10e447d8097189d02d6625848b188d01964a382d100ca0b22025c003047203e406a92572a820b3403c82d1028a1facabd8d9728e221141a080b500960d4c6828ceb19f6556c649404b800608e40a2842f0bee0b4492b80791b2e088416680f901aa21143f580c5261a012c0cf850709e6544c10a8e69023638e416d844703de341205ac18708723a0c04b80b5103e00249868eb31132049411f81c72bee010c7c840b1800649f411c80f901a6035492b82cd00f20b440488249098e16ac2d680b108b649a40a240b19706108c22b843917f21bcc65c802106b2111a03dc2b3082a310c61a8ba30442345c013c1530195004600883f30696000c99f954100f208e416680f924ae035403d8027173e30ec170813d2ae653443df86a70776025c21c880b18860d4c5d14027800600441a580b101764a1401340bb87e6000c11c92572a82004407c80d500f602c41a594d100f202bc183933f06a204f416683b301d227f46fa88d28163000caa083f3002208e492b80f901aa01ec353800307b208e407c80d301aa495c1a583f300f2025421c809701621ab44a3881e8163000c11c83f30872027e2798e32813713a415b40978df61cc204ac0030472495c166933f2a8201e4168834d00de04f422083bb1016117c1a98c9119ea33e409c8ce880f70d2c001807928620d1c1a094b10f2a1c0c213807b08721da2008c3f30696000c99f954100f229e411c82cd24ae017495f8e25098e51dc422843d0be61dac09e957309aa39c40c1880b008200449398d8302ea3adc12e4093800603947c894652185009e1f980e502a2009c2e0809503ea494404981750e26027c93690cc812b000c7d08f631e7e00bc01b40938b8207d448090cb0c0e21d2013c0030da2401453c802680a7000c11c80af2ae61eec35382470492005c92b846328f256c201ac01d08b5000e00181c5006900de3488e72806b01e47858e63006e00d402980f5006e00d436f86d328ea1872029c60907d900de2818035806e014c23385650069014e0018bf900f2000c73182d11a8600846a288310de61ee401ac00300f2069cac8805301ee18740018079246600d478581e302c20fb48ae847b0f2e14cc28c807a80df577c67b8ae480a7000c03c8512806f1c3403c80370722014c076800307da1e84a7f40658e420b44231894702ad00c64cf849116d5001e93e91ad232600c415785c500ca407c00386871dde21dc4769227220a0b3c0434007a326019480f85c5055e001c27a838523324324777887310fe04ac2348a6f211e2852003c2af05a6019421893c1000e0abc018916324e6141c051400780ca464c0c68007039646ba032d1930062458c032910514f23e7c2e290c9250a143480f40658b8a3e7c480887d0fe20ac2018d1ef00620b648d740318262001e0208007234a0fcc25a812308ce18c4204400780ca001c7cf8031001a458a018c065000e3e7c93e9193241e21e446f8873104e00c401a81030d460abc1808d21250618bc0b58357035643247948d3b233101962e191ac800f49f4037800724fa464c014810307d20abc0b5817522c6000480f91ad07f221cc45092090a2a571c283803f06e244d419a83dd1b92432411f80430f8e024c04d94a3233d001e93e91930052040c1f4920f10e6209c1779163000246b4037817302da407c003806b00ca00fc4469135220a37249c682492192091c15685af0032511412f4007a2c646b4000920f10e62284a1a887911be21f43f88801104e0abc76080b1117a21a405d9135220a001c04b809b012a372491d919f051e43246fa88b1055a04cc13240b1824604a467886310c5e159437788bb13e501be081919305de458c907887310fa1f94400802907d21afcab6812f046a3724864823f0086)) (q (ReplayFast.packedGroup 6 0x35600189cc81a7000c52340d1800628f2062c003145902ee0018a408173000c4f840b5800626ea04fc0031311012e0018a08804f2894001c02700960004001804b0472071493e8249016a16ac04f40b5800610e40e2804b8096009e03a82d1004e072203cc4670315012e00182d10096031403c8b1d2ac9026e99d80ac80f349f402582d1018a000caa0933f047237b4abd821901a60354166843908c6119c4a3809b0bda37d42a1821d07b21eec1cd80ba8097000c025822f004e03e410994568097031416880e10172012c159807923c6016447d8353016901e616680790172000c06882390f7e1c8c36d80e5079a550449f8e1d070e58ba072c003061e354a068d4d100f3012c05c80e1000601e4170863f059a55cc3b59477004e49f405784390305012e00180e10096009c057c00704f60042025c39f29a202e41668e8b01c202e411c839f07c21e5c00182cd28ee228c062807905a202bc993804a815f038405c80af04720e7c1f0879700060b34a3b88a3018a01e4168876b01a20d7c025c04b2a3902be1cf80ae81730394070802700f208e41f0879501da02e417040ed81c2000c013928501d73d941528f4881cb009ca6840e181d6039407080ed0d225862076c0eb000649f48fb80e501c200ac076918524d621e443b88df11da3a0c20c8009129a49b4178863b230d0396075800324fa47dc07682d1056603d4072821f230903d600180eb24fa0b4415991f701da3e441528f3c81cb0b44159800324fa47dc076955101ca00ac663821f218503b60138003002242f400391d7022903ae075802714f21b42075d27d01ca03ac8b8955114f243e428e901281d70b44159927d01ca1a448b78a792aa243dc28e901081c3000c7c786911f21033e8ad916521d6148480240cb8b96186a062c02724e502f606e95d30836108a05cc00324c900de01b808f8006023a058d4b12862144a01bce63032e02e42828395000613d4aae4011802202f403a8091113e03fa008d27d1f423e5400385bd016202f47bc8de300220d2c16c91ef1f463cfc02087c10f3e033456680b707f500467ca80bd1ef23e14008894d271e0104a078fa280233e147ca8007017a3de4178801124da376c7d140119f423e5400385bd00821f04985887310ee3cfc00891f511da004c7b582971ec64a1401b40b1818a02c444f80c4807706a401d40c5800e1a447d040bda58202c40038fa1017a03147ca87c124d621dc4768f3f092a3dac53c8f630492091c9c680370b5e0064160827705d63e1419a81d6818b4a1c05ec041040e02c47d082f106263e8c0008f85000e1c4c05e85bd0082132425b8f9d1f36105c79f40bd800e1a440208f950f8208b4aaf40b180ea49f47ca8fa30082483c43991fb01623cfc7d08f951f46483c43988a10b96092c0028015018a032c05e82ad01ce3daca3f8fa11f2a3e8c907887311423cfc05e82ad01ce3dac0678dfd1aa20c647cd40bd800a172c124846d0179033e00281d90391032e0b48d54818b17a42179413084a05fc7cd40b19f423e542e58f991e7e2224a4e8f9708d2096a04ac3e30c7101ee03d809500ea3c6203dc09500ea3c243db80950ede1dcc03d4095812a02c204bcc3d18a631846328db918bd025604b8095078e0dfc6e582e9076d02c60488094812f022cb128e610485025604a83c7136d025616789b707aa115203dc6d5043901960ae80cf04b2180a01fc07b054e019404a8b6b2b2e318c01f834b038a000450d8cbf02b20eb4129403f807e019404b959d012a00fc04b80af14360564631807b054e565c5b58065197e0eb480e409798c602545b58d6b07660a9c6b187ad007e089403d959700ca357c9ee846b02b21b1c1518a1b2206000c16682392a8249f4a468728807f02540138a1b02b20acc01f8cbf054e358c0138a1b00f6357c04a8b6b073e32d42468d4f102222dc42f80972b2e01940588d6b0f9e346439f8cb70e3e0e8c92093550506327467a82d508760d9490b80e0816300fc65f807b1abe02545b5839f054e358c65a8817125a025cacb873909c2142c6b4403f873e01ec6af809516d6068415383c7007d025e04b8027011d025e571802714360e7c03d8d5f012a2dac0d082a71ac60894acb806507aa05648078e191e8e03ac0b840959a8602546b583c9247102561538d63012e286c1158c6300ca02540a083491a320ea40588489197d02c61538d6300f6357c2a287390a16518498b40978006161204ac2a71ac62b8c114807b1abe151439c823100ca286c04a8cbf029a0f141e08d19024e0ea4464931710be1afc0ce409580ca025472b8d18812b0a9c6b18ae300f6357c2a283af08fa35a450d8065012a0f54047804f00d60d647c6409586e60bc4118806526fa080498f8cf481274adc1e181fb0ef9019603d8d5f099a01940d081a516d64bf468c4065854e024c0328c63012a15c46a140959ad62dac1d9803e80cb025400182cd193a0f4c11c82a71ac601e45718229012635ac03d8d5f028a495c07c85851a9e03146318b6b00ca11ac0af82a3109502561538b2700f6357c2b88b6b03420a9c6b18a1b012635ac63181590275019603d8d5f16d606841538d63012635ac3d6854307620eac65f8d190ed633d40328ae302a64772032cb6b1ad60eac68c83b1197e1dac67a82a71ac601ec6af80651ad2) (q (ReplayFast.packedGroup 6 0x2fe2013c50105a5002e03280ad001e0f5401382d324fa05e4005402780f6009c043800f07aa020a013cd8d018a12340134087801e029c0008141010e3322053c2f1075e31bc06a8087891a021c1d78cc503b232e2043cc5b03b231a2041c00d00210196032800f24fa0b640054065801e0f5403d831505a6004462d83ad076600046674055800a003a013cd4703b235e200dce8b07320c4c3538190801f029c0ec846105b60b3c3e1800f004e006c107835f06aa00841b4823707220194236815d010601f44fb83e50d36184c190401b8036029a013c0a7004e006e30b801a804f02f493e8461014e076416782e105b6083c0138d87075600bc2fb82510156008402a806b0f62057c0a88abb109a56fa013c0a703b211841078437001e49f40c980e9017a118405381d9059e0b8403d87c30d36197433c87eb0862009c8058fd72012021c31b8fe4804f0f4c05b82eb02be054406282252ab61bbca85857d01c2050401383bb0f4902f627980a681571424053c00f015620b405340ab862a0eaa053c4610269003e0078e7d0182005c00e80a70156092c2d580bd16ca069a05ec00124fa02f402440c1801e39f4000927d08ae16cc2d6824b08ba005405ec2cf04dd003e00780052c4d003e0ec831524fa01240078058816317ac8f685cb002e0e0204cd11f0546474204ac0a701c5018e1598c5d091e05fa02bd00722e23acc152829b0776456a017c02f24fa3e1a017cf91005e073c00885c5049e21dc4768f3d005e49b47c982a510f2237c4a78118805f0fcc004802f1f263cf43538011271e10642658f26805f00247c38ddf00ae004479e802f050603347bb830b281a092202bc0091f0e037c79e402f9f0e3cf47b482a30c5a00bc02b8f9300ea147c7c7405780ae3da47c38f3d09ae026431682a3048200bc2e283f915aa1f240dc8b5110e621dc111819f23ea23b406081db051a14e440880c70cca1eac2ac8843057a1a9415d85e10129015e79e8f690c5a0a8c7c3920f15aa21cc34391f5051a0ab412f403382d6456c003806322ca40141fc8873104e015c01990ea80d3456c00883e322ca40141fc887310fa209c3f880570da243ac06782412bc604940344057802229e402490bd270e097a019c08f002240148b282a3051d003e05e832b001e02f44d9400f817a044c09a867700ae003c05882170572121a007c113001e08dc0ae81990066316a02bc113017a015a089c32b017b0e3c93984f108c208f43e2805b0691003e007870502ce485ca58811303ce1f1411e9273017a0c341398389070e047a0f3c32b001e015ca58400f8556118409a867705fe144c00781e685ff0aac23082ff09a2015c02442ab85560caa007d341046e4d3c96c879507d61adc00783e080af1f0c167813500ae12621d5d27d00910e8e1d1850700f607a21d1c3c70109070e36d87b50eea183c1dc40858a0e02140e183a30655070e36d950d03850e8e36d93928387070cad3402d805a11ca1ccc45504bd0e5ea988a7281e713240794345806e0eda05ec793068901668f1805880c3018405e42f98d7e0be21cac02d1f75051e0b581468723022cb12406980d218f2038c02b00e103362e180cc821b0f3c08643458f3a0d121bbc37701890e3e230825e81bf0a9406f428185020dfc7e6428184f60a021c6c4bb0a790e261ec8385858a0de21bfd02d1ffe4044a07903c86f705ac047437592da09d216fc3d500210286050892c80ef01dc00441d9ac4e0b7c0ec437381de1aba16fc07505bd06ee01081bb01a90ca6602806b030900c623183291dd1000e001803086d3000c327429980060a621abc0030b450d460018552810f000c04340b3800602ca051c0030145051e00181468223000c088404d80060132126c0030499004e0018012862f000c18b4055800601521a7c00309d90d360018a648693000c5374109800604221a0c003140d0cee00189e0866b000c376430980060c22198c003133107a600181e8865f000c676432b80062c9a18fc00319950c660018388861f000c57b430580061b62175c0030e290ba600188ee85c3000c4ef420f8006083a16dc0031cb10b4e00195c685a3000c6cf42cd80063622164c00313d90ade00189b88563000c29842af800635c2153c0030f090a5e0018880851f000c71e4277800653ba13ac0031429099600193b884bf000c16940e38006038a12dc00313190966001894084a7000c4f34243800627e211fc00313dd08ee00189f28473000c4bd4235800626c2117c003132508b600189da8457000c4e242218006275210fc00312ed087600189d88403000c4e341fb800628320fac003141507be00189c883c7000c50841d7800625fa0e5c003132d071600189dc8367000c4f241ab800628120d4c003146d067600189ce832f000c519418d800626420c5c003148906160018a1e8307000c4da417f8006272a0b9c003147105c60018a3a82c3000c521415f800628820adc0031455056600189f482af000c4de4153800625d20a8c0031445051600189d08283000c4f5413d8006262a09dc003130d04e6001898e8267000c4e1413180062932097c003135504ae001899c824f000c4b9411b800626b208ac0031351040e0018a488203000c52540f98006278a07bc003145103d600189a481db000c4d140e5800626ba070c0031405) (ReplayFast.packedGroup 6 0xf1411880d524e604f40a685711b560f040d781d727c6027a06ac14d2b8204e40a181530bfe0084067821f031a0f1411880d501be075c1d48007032614fc0d140df88f2008206ad5c102720d2c0a181530bfe0084067821f0472063435f80bf075211e40eb40cf878a0f2c2ba8f13063607ca040c3b1000d00ae13a81590056020408f802b019e123407940818056013c06780f303d24f04ade840701aa02040ef8b4d0a12037a067c02b019d04fe01d802e817300bc047c03b011d020628381e8805700ac0ef85070056077c28181e8805700ac9998297028100ae0f484f3052e076c0f48199088a02e41ff823b027e3c84015854703e207ea015c1e903b60ffc09f8f21087615bc3aa8297047e1bbc0cc8445017208ec3d7802b0d22020446688c9122a22dc17a93550d7e1de4129408183d2076c6ec955703f500ae37781e903b60ffc0cc84692382142401d81851f660554114802b0b220fdc466887310f222c448a887f11be539410d949b01020bd209fc297047e1bbc0ed81e90332111405c823b04860a6439c829d053e08ac32e8665080207149e08485080e10ec226840d094204fc0fd92cf285104fe0de8571027e4ad4850422b83b607a40cc84450532090c05c823b045615c478f85090afa08a40c2422b84861ce411d81fb064e08aa14fc297053e090a14ec29704860a7414fc64d04550a760ed81e90332111414b8299048608fc37780b907fe08ec8e08ee10a1200ec2b884cd030a0c147d690930afa05d43468334852f09d40f484f304ea07a4284849104ea336455b8f0f179d0a3620394e084eb14049998cb884e71c8c29d404387de010c5b04037807600da0eac5ff03a909be03d80b7019100ee137843102b24f042d085ad0a1200ea137c5010336393c0ac41f187925694265955707924dec95e87bb0462100c0f8426d81c619340724265847202dc132426b8002362a132ca670c9a033211cc18d0c9a050a113c04d0c9a00fa0c2cab70472124406f40db89fa11ba026c2651ace01342828ae6809b0134602835f1ada09942818d66809b0ca4113802f030a346c0b582651ace1f1493993eb077601345b780db1985089e0c28d1b07aa089c1328d67047a4c82113c329044e09ac1ea801119862dbc1d68c6684d705ac1734185865209ac0c28227807e0db43ac826c830b09ac1948185044e09cc67c885b04dd09ce1328d67030a00fc1b38c051ada3c3c14f426f998609946b38cf905ae54aca748d5b09f635b2136c185044e00fc1b68361180a35b467c85ff29b509ae194837b005d09960c28491007d018e0278b29092208ba001c00316d1002e005806284bf002c1ba40038016000a065c00b019500fe005803e84bb002c1ab41c980160722059c00b0165028e00580a28223002c088404f8016013a12dc00b056509460058396849b002c126424f80160dda120c00b2a0108ce005834c8447002c7b84217801616ea10ac00b0925083e00594aa83f7002c19841e9801607a20fbc00b169d079e005832a83b7002c18f41d980160c620e6c00b170906e6005830e836f002c29541a780160b420cdc00b0599066600582c8832f002c15b4193801608520c0c00b056105f600582a682e3002c14b416980163b6a0b3c00b03ed05860058cc082bf002c13a415d801609920acc00b04bd050e005825a826b002c0fd412f80162d72096c00b15b104960058d348247002c695411f8016335208cc00b032d044e0058b8e8207002c5854101801634a207cc00b02e103de005816081e7002c0ac40e3801604ba06fc00b157103560058cda819f002c67040cd8016298a064c00b020503060058100817b002c07c40ab801603da053c00b1b6102560058b448117002c5824087801636f2041c00b171501f60058b9680f7002c5ca40658016329202cc00b1afd01560058d1c80a7002c58940498016364201ac00b1a6d00c60058b8c8037002c6d4400f80160d5c1ff80208017006c005800f07fe03cc233401b8016003c00d82cf006a002c00783ff0016003c00d87c30d3619cc0ec80490412084401840498036002c00787c30d3619cc0ec803b0016003c23182cf03b201f404a8b648077069c029403587fe361a013c1c72251006e03a800f001617e400782cf086e11b2007c00f00360d12007d27d00164dd4007803b0f860b3c90c8035055e0122007c03b004e4b8c013800b00aa003c04782af06821f0c3b582cf24860cec0db8b64801f016402a801b001e10fc289405980aa016425a93d680b300eca7994b080ab066c005403b8002009a01ac00b04da09ac02c85b30069009e00d8345250e002c12482470b5a005c3e1924308b5006e00d83d5004e0b3c3de9243063a0d9c1b6807b001e1dec174835103020972013c1430037009c1d5801b059e1c8401d9347003e04b400d82cf268e05a495686110c1657043b580c90a9e0f5cadd401b859e009c3de927d0092006c19640278f7a398c92181cc801f4ccc005400d9f6203bc81b400b801e022c02a800f0696008403280ad0016579c2b680270106021c1ea82cf046602ac0be8807001a31cc61b8c7518d231b405383d30cde1ce414e8c5b0dde13e4635400d80aa0b3c00783d5001a00048f784c7271a004474e8f5a8157003c1ea8065015a002c0918568814f496c63940878a06002a041c00b0a02)))) (q (q (ReplayFast.packedGroup 6 0x1600683d5000a000401583af1d09008e01b8227003a06e40c1803f009a1eac113850324e61a9c085802302222c843718bfd1b9e2fe2011d2730a0614141e2802b155e507a00ec00d1eca58f2006c023047a1f140bd8a79001a49cc16c8dc9000201b4015801385f2004c12a913705464372009c2f91fea0c0c7e0400d8046140c120927d14f200dc00686a70026014c03b4013a4fa008c1ea850304821a9c0c387c502b208f400e817b14f201840da810306fe004c0e391848027483c43b88ed10e647d4a07915500264392030c0230a06090493e8037001a014e231882d036e018421c4023801a014c0114077813240f202ec72306260642029d27d08c500b62ff807c804f074406a800e80470034416819a803b0b0c18581170709003607e815924fa00dc00e84ab08ce009c006879507b21efc120802300a609a426686d1006e387c051844d089600b401593e1048a16e417281be805b00dc178938f0059009e0ac82ad006e12ac1ea82d91b9247bc000806d00560be4013830301ae0a947e040278022154489b400d803a49f423380fd02b20b1401b84ab001a00ac9c78d8b048e253404887231c3e006401683790ab615c49c1805d00123acc44c82fb004e3fca02ec139001e024c24880d514c100b6368806d05fa0292006c01d24fa119c07e8159058a12ac00683e10da208241058237005a00e603a81c8805b008c01b805304d2541c01682450b72112c01c402da84609840518d0305c60482011c037002a099c8f68052801b185400e927d08ce0f5c1dd800d00ba14bcadd400d878e0eec18581cf0d4e185401b801d24fa119c25a811f064a387c90b800d0a0e085c391400d8616073c35382f1006e007493e8467095609042518e2b030e037422680f1023a008c07d807704fe023423f800d05ba00b4429946b01dd00360468f7d0d5605d48df800d1a1901de1858159055a01dc3518b3f0d4a3fec87180e7227901de18581cf0d4e0bc401b807708fe00b407784ef281e0bbc7bf411d85e21a9c0e7830b01e211a40c38037004a0914a1b869d005a01dc07783fd10e621e442788df1c4e02341c192110c9a0dfc1b98f7e81df040c34880ef009e09ec7d7410384ae0dfa077c7130d22042c137828080ef073c35382f1006e0a840da807709de042c13d8f54805b0c2c1788037005a0a840da84ef212500b60c3834307fa21e446f8103207e47441ca802d01de09ec92841039e5a503c8aa40f180123acc44c80f110e6213c7e99077004d03f6999801c816314240074053a3c610e412f403d81fe00aa01cc0fd0872057a00fd3c102b1007600e82d9003e007403a84ab24e600dc93694230da20054265838b007209c470f802102ea06d413d8180807300740ac82c3058a508c00b85b30bea121c22b401f8d4e00760ac82c5003a02c4120401d82b20b0c162927d00a600e4123824b0b5616b400e83d7039e0f641e383bb003e13646e6821904c60cfc0b2401f823a3b3c10c833f04c5007601b8039048e000412585ad00a6056416284ab0da249cc01e83e1041208dc0938d6f04c20e6c00e801f0206116407f84cd0719049e010806d014a0574389835f1d2e0d3c63b40a5800e02bc106403d8072091c000927309561b4401b824b0b5a16ac029927d030e0564161879307be1eec01e8267040a1dac07f84cd097602b455a8c9b12b24074057834e807b1eec3df927d006e12ac138803d003a1164a6180ad103e25640b580af00223cc4489403980a6056416182c524fa00dc2558015002e006401c8127025a0f741ef87bf014a362c13880ff0b66349c0b740a58da2056470f8021027203fc3b580a5098504e609e802a825b049c01c8019002e00540ac82c3058a12ac0968021027209a409d82490b5a050419b828708b20f6c29b8218828300ac0ac82c50da2098409ed32708a104ee01c801701fe091419e83228273362c13880ff0b6617cc29d923d08b104b601b8e1f046e09ac1f0412780a60f641ea83d70032005c0ac82c3058a49f4255812704920e242d68459073a554c1e641278072006400b8015078e0eec1858245023e1014191833f014a086208fc27119e63852029c23100a6073c1e28249048e16b400b91db08b2157c0f64053806e047c49084ab24e65354368805303020d7c0ae411f8462056416283d507ba09ac19c91ef080607aa081c7bf29ea09ca079c2cb02b1037e15f815881ab024c2488b0f29f22c0a067c09309222982066cb930143124403e407b9722124403d408b8726096a029c0212666014a007c02104b60354067808b001e0334029d35304b9003e0818093016e008400780a100a61eb41d993dc8143024c05b85470ade02843e78f21196a04b421d87cc81ab4ccc01040a1875a0e9c01582950259027e58a936d1619024e010821f2666097409e809326760632049c093024e033c04f8143076602849e240cf819e107c01040cf83b2097422280208127024c28380d48127008465580d50126027c22281d8812704e4079813b0dde32ac067802b01260634362813d02861ce42a280df125a2344aca821f03f20ebc94540f389e6035206fccab027a024c0c685450e72033c015813909c2087a049c1390286024c2ff815281270f24ad280750ae6024c0eb80cf0056001c1d0821e81ab32ac12e40cf8042033c10f8239031a) (q (ReplayFast.packedGroup 6 0xf5c1ec817b001e0eec01583bf07aa0e7c0028507002a00ec0489287048e009400d8543003a04e4004812908ce02b200ec4670041006e0e683050b222334403805b02b20734015858b027200bc0049547006605b413681630145003e28380050b160074007815900c200d2007c50909e6001400a801d001e00ac01d849124fa4cec04981e102a23c5c0ad400f8a1200c400e80050b16003c283804f006a00ac0b4938f09e6001400787bb002a00ecaa98049073e0f5401e80a500d6006c06440498efa1ddcada84cd099237cc0e880e8806b02240cd401b86ba1ec401d81292a8e00242a384d12802006a018c50700ce003c0028031044a018400e84f3006a012c05380c9024a055406383a7033e0a14024404b87a61ec40258101026a055406394ed00aa188c091404b844a0e9c0cf8285267602ac02c80c702aa01260868789051100d699d80648063007400a809a803b001427980150a12141c18281cd006a0074007804900c2012c09780e30106025439d83a902aa0b1c05681a5088a00c2025c3b32852152c46488cb10be204c02580b7150a4c9402a84450245012e09a93ed017901260249429119a232446588b11026012c07c80c9026a0464377842b29c9012e2a580b7264a07da024c58b032d00760028491000a00542848305006a19342458507039a162c279803b01260124030804b0256046c07a81cb0e7627ec00e8308809719341d9920708d60384222804a809306ac90380ec806b001428381cd002a13cc01a8075009204c406886ef00fa122c0d4407d8a0e07340f180c500c211140d9878f017501260028507002a073424880358b1601f40608035016e0e9c0cf82030092085422281a680eb162c00a807480ff03942468b8680eb03340724073877e021200ec6ef0cca0f4c04e827d116623e400e406782d602c200ed4e50d2a101c2fb8e2a800b140403380050a0e021a002c50100ce056401d807500e61934002801d085e4f0428393c3031501ce03380730a0e142404f407380ce01fc280800d007602a405f80b700e600ac00080391d0502fe0c5808501a502a6033807f0a02056405f807300560eec03080a8817f141c0c540a980e600ac1e381a680eb019c03f850102b2042c0618c2d010a0efc030817c80cf01fc28080a900ce030c0274067815201fc033850109e600ec067802b01621c240ac800d0c9a17fc93e8001017e00741aa8075039247b40b080cb07b20eec1858017080a077406c8ac8817f19341d9800d007a02fc361901322e2430c05b8832819f0ecc1ad86c5016219342ff80be8153019c28081590a120084587856f0f9e01840ec40678e1201fc28084f3002a00ec0a3806701521ebc0678157183630b405b86ef02aa1eec06a802b02520eb409c8ca323b21afc0d09553184103560448180819f1ebc0a385ff06be033c0b980d3288656fc094891b0056205c04486e5078e56741758e530a864c940fa40cf86be17fc3d7807300d63c3c015813f29b60d8468440a981ee013c039806b06be00ac000813e80cf0ecc03380f7009e01ac1af803c80cf1ea41d9864d018617fc1af803d017e01ac03386c30d8209640548172818705640ab94f9091e30246109337182502a6a708aab0cc6197c330888480ff140403f40a5801e01ac071407f802a01fc2848a6080ff005408a811309e62e24594803b00d63c3c5c8807f027e00f41ea836d010a030c015407f8f7e00540898b29001a0d2c1ac835307462d5c5c992a928621934105801d097e0f8201ec2df027d008e00680ea802b00541188023007a5522023c047231100f600980010c2a1e5400a800d042206b472083470b5a0df426a81f3099600f2011c0230026000430a8797001a03ca011c0150462084caa44013802a00ac118938f049225342d685af25fa31f40bb94d7002601b200ac3c5077a05640118061007602449438249048e16ac2d68015002e10e4af88423033501be011815880c30034210405b801e124404940538a12024a021c007008200dc00882ad001a081c0ba8043219609947ec403f85fa001c0088041005205d41808043219900ce011813f055a00348b890c3230a170498083fc8047008c019800d022206e4afa848527821f1411e92732546016c274814a804700cc0298709068a00341ea8111004657d2019c033007e4db4006815f03ce57d4242886b254500fe1138061009900ce01f80530bfe1c241a2800d00de57d40af936d044e00cc8c2406f80a61c241a28023006e014c3848345003a385c1134033806e3d92011c03302d60afc011819506d6063c05481b1005649f49c78107044e01341d78e98804700ccad48022806700dc16082bf00a61c24006807f0a2649f405294b1004601bc3dd8f13031200bc5ce81090066033c1d6802a819f1b940ff40a580020f6c0524033800e00cc12840b382f2569203fc2c1057e014c93983dd07b6000416c91ef048e00ac124810f002e16b417b803f053617fc97e807e814b00344a283708147013c32681fd092204ca04cc0cf001d00f6179803c80f7009c03d832e80ef02240154053806e014c281807726da089c1a2801d021501de029936d009a089c281810b00c300dc0024053816600340ac8053010a1b6c1e383d51c2e1e1cafa83172599014e026822702b2057c0dc93c1006e001401185e90445) (ReplayFast.packedGroup 5 0x1e1b2836f03ca0ad2002c03b000a0004178894d07aa0f6c63e92fd069605e42848009000e0054a6b85af0491001e00082f1000a25341ea80b30b2e06bc93e843907ba362c53c8dc928ee0a1c99892790491001616c800105e20f5428485070a020024002894d001a0d2c00a815905e20f6c1ea83710492091c20a80130b5e0064afa82ed003a394c0a78006802b0bdc00a8149011a0c0c4cd82791e9d005601e8279134e4332006c00105e200544a683d51b76132c17b82f1129a0f5426583db1b160cdc1b3836502b2002400682f105860864123825b082a005c00c85ff16da2a540a78c8c802b0b6400082f11b160f741ed8105129a13cc26c8159066e0b0c1628287043214d409b4013857e0cca004c02900260024013822f002a08d2013c491009d00260048027004a2ec2013c027005200b4018815704ee013c11a864d076605640be933708d602d2018c029009e0094a39402d830200a6280802880134db40c0808926da0024009c02517550026435804f0012004c2488234805301bc5d140098ade00a49b6810b004e04e4004894d005a1c04020402d8056009c0948062801300ac01383d50012008ca488005082900a604286db07aa4b343c3402794d20096002806e804700ac094835d00132534004401d84b64f94548401b952208841ac806b005d003e2178159278205c2003c08b04590016284800f000a162c00a85070036001c00e84d3099612e426787cf27fe008c0138025005200aa00ec00700360014283800f002a394c00e84d1099a008c02d8025027200a63b58306804b0ecc2a591ab203a119c126402380b604e43b589fd06be4b0a00ec507000a003c003801b0b16005401d8039003a008c4fe876b00560bf4008804102ea0262011c039003a394c0068159055a00fc015876b060e0ecc021401d804602ba003d27d0036005400384d3099601e42338021015a07440004007803600142c5800f1ca6001c266801d0516119c127401da3de001e2838005001e394c0e6801b0b160054182801d0506001c3a480ff0056009c03d809105ee092412385af00321f6c2a18591119621040128051075e00b2012c30505525414050826c800f0054002800f0a0e006c729801d060a00ec16a80250002002401c8187007200bc014802b001a05641568291052600cc02b83fd10e621f44138801000e0a940e0901100e23f5a003c00707de42f2000c00100550096729801d05e2009402383db06e2037c199402585e2056406f82c1004a00bc004802901220c0c0198007200a01a4132402587ba017a00ec58b001a530c368806d0002056401595f5004e01ec362807e8037))) (q (ReplayFast.packedGroup 4 0x1e002823504b6000400e821d06b6145c00881d4800b0014001c007000500160028232801b059c00140098a160004147800901720d645cf8a970dfa004c04240058076142412d80010012124400d400180020094002800b8a02140c005808f0045002e00b800a800b00940028007803a003c1a24005801a00141d180070012023c011801f002a08741af813f00ee06ea00fc00700ee0082002c00d04b649f400e8015046a08b410e817f0bfe007c0b5800509fe08040a2835507e204fc8c2916f008a192c49b401f84b608742ff87b301260d7c245819d09e6007c1468144804700241478c6515160d7c017401d8a0e08ca00ac49104b5003600a800c800b08dc01b80051c3e1e540bd4015806e08845d5806b005e0d4c1af8c4b190a1c8c3538014801b2a442848c60800b00dc70f8005001900661788022802f036c0ac401580ba00aa009c2f10f0d0046178938e801b0d8c01540079cc200aa002c3110055000e001800507a1000e1ea800105e2000c003938f2b49001e001800500de0f5400082f1009a001c4a6828f25fa00441d28c528007001403783dd07aa0004178834b00064db4042938f082a083c72995a1012d000e002806f07aa0004026800d06de140c001828f0021000e1d88002801b001402683d5000201bc20a820f0101) (q (ReplayFast.packedGroup 1 0x2c000c003000a0004003822d1e261054004821d02fe00640294009800a001c1168f13082a096c11087b3000200240398511038607bc049854303a5) (ReplayFast.packedGroup 0 0x250002000c280800c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35476 : (runProg 6 (evenMask 217) (s35476,get4 s35476 0) p35476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R (R Z6969 u70 70) u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z4837,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1755 106),(R (R Z5274 u36 36) u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2668 u36 36),(R Z6040 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z180,Z3644,Z7118,Z180⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4935 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5409 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),Z6407,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,Z7436,(R u1 Z414 1)⟩,⟨Z1304,Z5044,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5622 u38 38),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3057 127),Z6619,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4741 u36 36),(R Z7683 u118 118),(R Z591 u44 44)⟩,⟨Z1471,Z5168,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5807 u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6816 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z6990 u70 70) u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4868 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,(R Z5303 u84 84),Z1813,Z1813⟩,⟨(R Z2698 u84 84),(R (R Z6096 u70 70) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R Z7168 u118 118),(R u1 Z212 1)⟩,⟨Z1085,(R Z4957 u38 38),Z1085,Z1085⟩,⟨Z2096,(R Z5473 u38 38),Z2096,Z2096⟩,⟨(R u49 Z2917 49),Z6464,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z455,Z3868,(R Z7488 u118 118),Z455⟩,⟨(R u82 Z1334 82),(R (R Z5063 u36 36) u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2313,(R Z5679 u38 38),Z2313,Z2313⟩,⟨(R u108 Z3105 108),(R Z6695 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4759 u38 38),(R Z7710 u118 118),(R u15 Z622 15)⟩,⟨Z1505,(R (R Z5196 u84 84) u86 86),Z1505,Z1505⟩,⟨(R u49 Z2516 49),Z5835,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),(R Z6837 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,Z7053,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4897,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5338 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6163 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3745,Z7340,(R Z272 u38 38)⟩,⟨(R u88 Z1159 88),(R Z4981 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2169 106),(R Z5549 u36 36),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2966,Z6521,Z2966,Z2966⟩⟩,⟨⟨(R u106 Z498 106),Z4033,Z7594,(R u106 Z498 106)⟩,⟨(R Z1388 u95 95),(R Z5086 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2347,(R (R Z5757 u36 36) u38 38),Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z6721 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z677,(R Z4782 u84 84),(R Z7764 u118 118),Z677⟩,⟨Z1532,(R Z5221 u84 84),Z1532,Z1532⟩,⟨(R u49 Z2544 49),Z5871,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R Z6888 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7095,(R u65 Z130 65)⟩,⟨Z940,Z4917,Z940,Z940⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5378 u36 36) u86 86),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2811 63),(R Z6288 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,Z7415,(R u79 Z346 79)⟩,⟨Z1262,(R Z5017 u36 36),Z1262,Z1262⟩,⟨(R Z2210 u44 44),Z5581,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3008 106),(R Z6561 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4307 u86 86),Z7639,(R u79 Z551 79)⟩,⟨(R u96 Z1421 96),Z5137,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2382,(R Z5782 u36 36),Z2382,Z2382⟩,⟨Z3195,Z6767,Z3195,Z3195⟩⟩,⟨⟨Z703,Z4809,Z703,Z703⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5243 u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2609 49),Z5984,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3355,(R Z6931 u70 70),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R Z6973 u70 70),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4844,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,(R (R Z5281 u38 38) u84 84),Z1783,Z1783⟩,⟨(R Z2673 u36 36),(R Z6059 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z189,Z3661,Z7127,Z189⟩,⟨Z1031,(R Z4940 u86 86),Z1031,Z1031⟩,⟨Z2029,(R Z5415 u86 86),Z2029,Z2029⟩,⟨Z2860,Z6420,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z423 1),Z3845,Z7443,(R u1 Z423 1)⟩,⟨Z1318,Z5050,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5639,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z601 108),Z4746,(R Z7687 u118 118),(R u108 Z601 108)⟩,⟨Z1480,Z5179,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5811 u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z6820,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R Z6995 u70 70),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R Z4873 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z1846 108),(R Z5307 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2705 49),Z6112,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,Z7295,(R u65 Z237 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4964,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2107 u42 42),Z5486,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2930 49),(R Z6485 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z471,Z3876,(R Z7576 u118 118),Z471⟩,⟨Z1363,(R Z5069 u84 84),Z1363,Z1363⟩,⟨Z2326,Z5695,Z2326,Z2326⟩,⟨(R u108 Z3113 108),(R Z6703 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4764,Z7727,(R u79 Z645 79)⟩,⟨Z1509,(R (R Z5202 u84 84) u86 86),Z1509,Z1509⟩,⟨(R u49 Z2524 49),Z5854,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6844,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,Z7058,(R u1 Z101 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z4901,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1899,(R Z5346 u86 86),Z1899,Z1899⟩,⟨Z2762,Z6168,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z309 15),Z3758,Z7350,(R u15 Z309 15)⟩,⟨Z1174,Z4987,Z1174,Z1174⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5555 u38 38),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2987,(R Z6528 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z502,(R Z4153 u38 38),Z7604,Z502⟩,⟨(R Z1393 u95 95),(R Z5105 u36 36),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,(R Z5762 u36 36),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6728 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z683,(R Z4787 u86 86),(R Z7796 u118 118),Z683⟩,⟨(R u96 Z1542 96),(R (R Z5226 u38 38) u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2569 113),Z5906,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R Z6892 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z152,Z3596,Z7104,Z152⟩,⟨Z961,(R (R Z4921 u84 84) u86 86),Z961,Z961⟩,⟨Z1977,(R (R Z5382 u38 38) u86 86),Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z6308,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u40 Z357 40),Z3803,Z7422,(R u40 Z357 40)⟩,⟨(R Z1282 u81 81),(R Z5021 u38 38),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 Z2223 108),(R Z5588 u36 36),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3013,Z6568,Z3013,Z3013⟩⟩,⟨⟨Z562,(R Z4608 u38 38),Z7643,Z562⟩,⟨Z1430,(R Z5153 u36 36),Z1430,Z1430⟩,⟨(R u106 Z2387 106),(R Z5786 u36 36),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3200,Z6781,Z3200,Z3200⟩⟩,⟨⟨Z710,(R Z4816 u36 36),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5248 u36 36) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z5991,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3373,(R Z6936 u70 70),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R Z6979 u70 70),(R u1 Z15 1)⟩,⟨(R u79 Z747 79),Z4848,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5287 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,(R Z6064 u70 70),Z2684,Z2684⟩⟩,⟨⟨(R Z193 u84 84),Z3668,Z7134,(R Z193 u84 84)⟩,⟨Z1063,(R Z4948 u86 86),Z1063,Z1063⟩,⟨(R u40 Z2050 40),(R Z5433 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2871 40),Z6440,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R Z7451 u118 118),(R u65 Z437 65)⟩,⟨(R u82 Z1322 82),Z5054,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 Z2288 108),Z5650,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3084,Z6664,Z3084,Z3084⟩⟩,⟨⟨Z608,Z4750,Z7693,Z608⟩,⟨Z1491,Z5188,Z1491,Z1491⟩,⟨(R Z2477 u44 44),(R Z5815 u38 38),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),(R Z6827 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R Z7000 u70 70),(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4878,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u108 Z1853 108),(R Z5311 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2713 49),Z6127,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z249,Z3719,Z7304,Z249⟩,⟨Z1145,(R Z4970 u38 38),Z1145,Z1145⟩,⟨(R u106 Z2116 106),(R Z5511 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2946 113),Z6495,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3880,Z7582,(R Z482 u42 42)⟩,⟨Z1369,(R Z5073 u86 86),Z1369,Z1369⟩,⟨Z2338,Z5703,Z2338,Z2338⟩,⟨Z3119,(R Z6711 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4768 u84 84) u86 86),(R Z7732 u118 118),(R u79 Z656 79)⟩,⟨Z1519,(R (R Z5207 u84 84) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z5860,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z6873,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,Z7069,(R u65 Z115 65)⟩,⟨Z917,(R Z4905 u86 86),Z917,Z917⟩,⟨Z1911,(R Z5351 u86 86),Z1911,Z1911⟩,⟨(R Z2774 u38 38),Z6252,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3762,(R Z7360 u118 118),(R u15 Z320 15)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4992 u36 36),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5560,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2991 u42 42),Z6539,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z512,(R (R Z4189 u84 84) u86 86),Z7627,Z512⟩,⟨Z1398,Z5113,Z1398,Z1398⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5766 u36 36),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6736,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4793 u86 86),(R Z7852 u118 118),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5232 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z5930,Z2594,Z2594⟩,⟨Z3325,(R Z6900 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3620,Z7108,(R Z164 u36 36)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4925 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u40 Z1984 40),(R (R Z5387 u38 38) u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2829,Z6328,Z2829,Z2829⟩⟩,⟨⟨(R u40 Z368 40),Z3816,Z7426,(R u40 Z368 40)⟩,⟨Z1288,(R Z5027 u38 38),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5608 u36 36) u38 38),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3025 63),Z6588,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z573,Z4680,(R Z7650 u118 118),Z573⟩,⟨(R Z1444 u84 84),(R Z5157 u38 38),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2392 106),(R Z5791 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3216,Z6790,Z3216,Z3216⟩⟩,⟨⟨(R Z721 u70 70),Z4821,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6008,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,(R Z6945 u70 70),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z6983 u70 70),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),(R Z4864 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,(R Z5291 u84 84),Z1798,Z1798⟩,⟨Z2694,(R Z6085 u70 70),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z200 1),Z3691,(R Z7143 u118 118),(R u1 Z200 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4952,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5452,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u88 Z2903 88),Z6452,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R Z7466 u118 118),(R u65 Z447 65)⟩,⟨(R u82 Z1329 82),(R Z5058 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2301,(R Z5669 u36 36),Z2301,Z2301⟩,⟨(R Z3094 u44 44),Z6672,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z612,Z4754,Z7702,Z612⟩,⟨(R Z1496 u95 95),Z5192,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2510 49),Z5825,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6831,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3521,(R Z7031 u70 70),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4890,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1867 u104 104),(R Z5324 u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2724,Z6140,Z2724,Z2724⟩⟩,⟨⟨Z268,Z3735,(R Z7330 u118 118),Z268⟩,⟨(R Z1153 u24 24),Z4976,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5542 u36 36) u38 38),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2955 113),Z6511,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z488,Z3885,Z7587,Z488⟩,⟨Z1376,(R Z5082 u86 86),Z1376,Z1376⟩,⟨Z2342,Z5707,Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R Z6716 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4776 u84 84),(R Z7739 u118 118),(R u79 Z660 79)⟩,⟨Z1525,(R Z5214 u84 84),Z1525,Z1525⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5867,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3293 127),Z6882,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z7074,(R u65 Z126 65)⟩,⟨Z926,Z4909,Z926,Z926⟩,⟨Z1922,(R Z5361 u86 86),Z1922,Z1922⟩,⟨(R Z2778 u38 38),Z6264,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R Z7397 u118 118),(R u79 Z340 79)⟩,⟨Z1242,Z4999,Z1242,Z1242⟩,⟨(R u106 Z2187 106),Z5573,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3001 106),Z6555,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4277 u38 38) u86 86),(R Z7632 u118 118),(R u15 Z530 15)⟩,⟨Z1408,Z5125,Z1408,Z1408⟩,⟨Z2378,(R Z5776 u36 36),Z2378,Z2378⟩,⟨Z3184,Z6745,Z3184,Z3184⟩⟩,⟨⟨Z692,(R Z4797 u86 86),Z692,Z692⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5237 u36 36) u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2598 49),Z5968,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3342,(R Z6921 u70 70),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z172,Z3637,Z7114,Z172⟩,⟨Z980,(R Z4931 u84 84),Z980,Z980⟩,⟨Z2003,(R Z5394 u86 86),Z2003,Z2003⟩,⟨(R u127 Z2841 127),(R Z6344 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3826,(R Z7432 u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1295,Z5033,Z1295,Z1295⟩,⟨(R u108 Z2273 108),(R Z5616 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3037 63),Z6599,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4736,Z7664,(R Z587 u44 44)⟩,⟨Z1464,(R Z5162 u38 38),Z1464,Z1464⟩,⟨Z2401,(R Z5795 u38 38),Z2401,Z2401⟩,⟨Z3226,Z6807,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z729 15),Z4825,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2654,(R Z6024 u118 118),Z2654,Z2654⟩,⟨Z3413,(R Z6962 u70 70),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R Z6970 u70 70),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R Z4840 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1756 106),(R (R Z5275 u36 36) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2670 u36 36),(R Z6049 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z182,Z3645,Z7120,Z182⟩,⟨Z1023,(R Z4936 u84 84),Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z5412 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),Z6408,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3831,Z7440,(R u1 Z415 1)⟩,⟨Z1307,Z5047,Z1307,Z1307⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5623 u38 38),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3062 127),Z6620,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4742 u38 38),Z7684,(R u108 Z595 108)⟩,⟨Z1473,Z5169,Z1473,Z1473⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5808 u38 38),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z6817,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3465,(R Z6991 u70 70),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z760 15),(R Z4870 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R Z5304 u84 84),Z1814,Z1814⟩,⟨(R Z2699 u84 84),(R Z6099 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R Z7170 u118 118),(R u1 Z213 1)⟩,⟨Z1086,Z4961,Z1086,Z1086⟩,⟨Z2102,(R Z5477 u38 38),Z2102,Z2102⟩,⟨(R u49 Z2920 49),Z6472,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z3873,Z7567,Z459⟩,⟨Z1337,(R (R Z5064 u38 38) u84 84),Z1337,Z1337⟩,⟨Z2316,Z5684,Z2316,Z2316⟩,⟨Z3106,(R Z6696 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z633 15),Z4760,Z7711,(R u15 Z633 15)⟩,⟨Z1506,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2517 49),Z5836,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),Z6838,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,Z7055,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4898,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z5342 u36 36) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6164 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3746,(R Z7341 u118 118),(R Z273 u38 38)⟩,⟨(R u88 Z1161 88),(R Z4982 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2170 106),(R Z5550 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2976,Z6524,Z2976,Z2976⟩⟩,⟨⟨Z499,(R Z4057 u86 86),(R Z7595 u118 118),Z499⟩,⟨(R Z1389 u95 95),(R Z5093 u38 38),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2348,(R (R Z5758 u36 36) u38 38),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R Z6723 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z678,(R Z4783 u84 84),(R Z7766 u118 118),Z678⟩,⟨Z1536,(R Z5222 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z5872,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z6889 u70 70),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7096,Z141⟩,⟨Z941,Z4918,Z941,Z941⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5379 u36 36) u86 86),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3794,Z7417,Z349⟩,⟨Z1264,(R Z5018 u36 36),Z1264,Z1264⟩,⟨(R Z2212 u44 44),Z5582,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3009,(R Z6563 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z555 79),Z4413,Z7640,(R u79 Z555 79)⟩,⟨Z1423,(R (R Z5148 u36 36) u38 38),Z1423,Z1423⟩,⟨Z2383,(R Z5783 u36 36),Z2383,Z2383⟩,⟨Z3196,Z6768,Z3196,Z3196⟩⟩,⟨⟨Z704,Z4810,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z5985,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R Z6933 u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R Z6974 u70 70),(R u1 Z10 1)⟩,⟨(R u79 Z743 79),Z4845,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1785,(R (R Z5282 u38 38) u84 84),Z1785,Z1785⟩,⟨Z2678,(R Z6060 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R Z190 u84 84),Z3663,Z7128,(R Z190 u84 84)⟩,⟨Z1032,(R (R Z4942 u36 36) u86 86),Z1032,Z1032⟩,⟨(R u40 Z2038 40),(R Z5416 u86 86),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2862 40),Z6428,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3847,Z7444,(R u1 Z424 1)⟩,⟨(R u82 Z1319 82),Z5051,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5640,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3073,Z6659,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z604 108),Z4747,Z7688,(R u108 Z604 108)⟩,⟨Z1481,Z5180,Z1481,Z1481⟩,⟨Z2454,(R Z5812 u38 38),Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z6821,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z6997 u70 70),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R Z4874 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1847,(R Z5308 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2706 49),Z6120,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,Z7296,(R u65 Z238 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4966,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2108 u42 42),Z5495,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),(R Z6488 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z476,Z3877,Z7577,Z476⟩,⟨Z1364,(R Z5070 u84 84),Z1364,Z1364⟩,⟨Z2327,Z5699,Z2327,Z2327⟩,⟨(R u108 Z3114 108),(R Z6704 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4765,(R Z7728 u118 118),(R u79 Z646 79)⟩,⟨Z1510,(R (R Z5204 u84 84) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z5857,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6845,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,Z7065,(R u1 Z103 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z4902,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1900,(R Z5348 u86 86),Z1900,Z1900⟩,⟨Z2764,Z6236,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z315 15),Z3759,(R Z7351 u118 118),(R u15 Z315 15)⟩,⟨(R Z1181 u95 95),Z4988,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5556 u38 38),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2988 u42 42),Z6532,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4155 u38 38),Z7611,(R u106 Z503 106)⟩,⟨Z1394,(R Z5106 u38 38),Z1394,Z1394⟩,⟨Z2364,(R Z5763 u36 36),Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z684,(R (R Z4789 u36 36) u86 86),(R Z7817 u118 118),Z684⟩,⟨Z1545,(R Z5227 u84 84),Z1545,Z1545⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5910,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3319,(R Z6893 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z158,Z3598,(R Z7105 u118 118),Z158⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4922 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u40 Z1978 40),(R (R Z5384 u38 38) u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2823 63),Z6311,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u40 Z360 40),Z3810,Z7423,(R u40 Z360 40)⟩,⟨(R Z1285 u81 81),(R Z5024 u38 38),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2224 108),(R Z5589 u38 38),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨Z565,(R Z4615 u38 38),Z7644,Z565⟩,⟨(R u96 Z1432 96),(R Z5154 u36 36),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2388,(R Z5787 u36 36),Z2388,Z2388⟩,⟨Z3201,Z6782,Z3201,Z3201⟩⟩,⟨⟨(R Z718 u70 70),(R Z4817 u38 38),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5249 u38 38) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z5992,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R Z6938 u70 70),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R (R Z6980 u70 70) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R (R Z4859 u36 36) u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5288 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2685,(R Z6068 u70 70),Z2685,Z2685⟩⟩,⟨⟨Z194,Z3686,(R Z7135 u118 118),Z194⟩,⟨Z1064,(R Z4949 u86 86),Z1064,Z1064⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5434 u38 38),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u40 Z2873 40),(R Z6441 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3859,Z7452,(R u65 Z440 65)⟩,⟨(R u82 Z1323 82),Z5055,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u108 Z2293 108),Z5652,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3086,(R Z6667 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u108 Z609 108),(R Z4751 u84 84),Z7694,(R u108 Z609 108)⟩,⟨Z1492,Z5189,Z1492,Z1492⟩,⟨(R u108 Z2492 108),(R Z5816 u38 38),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3248 127),Z6828,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,(R Z7008 u70 70),(R u65 Z63 65)⟩,⟨(R u79 Z788 79),Z4880,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1858 108),(R Z5312 u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2717 49),Z6128,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z250,Z3722,(R Z7305 u118 118),Z250⟩,⟨Z1148,Z4971,Z1148,Z1148⟩,⟨Z2135,(R Z5512 u38 38),Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6496,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3881,Z7584,(R Z483 u42 42)⟩,⟨Z1370,(R (R Z5078 u36 36) u86 86),Z1370,Z1370⟩,⟨Z2339,Z5704,Z2339,Z2339⟩,⟨Z3124,(R Z6712 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),(R Z4771 u84 84),Z7733,(R u79 Z657 79)⟩,⟨Z1520,(R Z5208 u84 84),Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z5863,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z6879 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,Z7070,(R u65 Z116 65)⟩,⟨Z922,Z4906,Z922,Z922⟩,⟨Z1918,(R (R Z5353 u36 36) u86 86),Z1918,Z1918⟩,⟨Z2775,Z6255,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z328 79),Z3763,Z7361,(R u79 Z328 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4993 u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5562,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z2994 106),Z6540,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4191 u84 84) u86 86),(R Z7628 u118 118),(R u15 Z518 15)⟩,⟨Z1402,(R Z5117 u36 36),Z1402,Z1402⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5767 u36 36),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3175,Z6737,Z3175,Z3175⟩⟩,⟨⟨Z689,(R Z4794 u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5233 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z5942,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3326,(R Z6917 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3632,Z7109,(R Z165 u36 36)⟩,⟨(R Z969 u81 81),(R (R Z4927 u36 36) u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1989,(R (R Z5388 u38 38) u86 86),Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6336,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3817,Z7428,(R Z374 u24 24)⟩,⟨Z1291,(R Z5028 u38 38),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5613 u36 36),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3030 63),Z6592,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z576,Z4733,Z7651,Z576⟩,⟨Z1447,(R Z5159 u38 38),Z1447,Z1447⟩,⟨(R u106 Z2393 106),(R Z5792 u38 38),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3222,(R Z6791 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R Z722 u70 70),Z4822,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1712,(R Z5255 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6016,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3393,(R Z6959 u70 70),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z6986 u70 70),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R Z4865 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,(R Z5299 u84 84),Z1799,Z1799⟩,⟨(R Z2695 u84 84),(R Z6088 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3692,Z7144,(R u1 Z201 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4953,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5464 u36 36) u38 38),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6455,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3863,Z7467,(R u65 Z449 65)⟩,⟨Z1330,(R Z5059 u84 84),Z1330,Z1330⟩,⟨Z2302,(R Z5671 u36 36),Z2302,Z2302⟩,⟨(R Z3095 u44 44),Z6691,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,Z4755,(R Z7703 u118 118),Z618⟩,⟨(R Z1497 u95 95),(R (R Z5193 u84 84) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2511 49),Z5828,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z6833,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3524,(R (R Z7034 u70 70) u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z793 79),Z4891,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R Z5327 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6148,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3737,Z7331,(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),Z4977,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5543 u36 36),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2956 113),Z6512,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3886,Z7589,(R u106 Z489 106)⟩,⟨Z1381,(R Z5083 u86 86),Z1381,Z1381⟩,⟨Z2343,(R (R Z5753 u36 36) u38 38),Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z6718 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R Z4779 u84 84),(R Z7746 u118 118),Z669⟩,⟨(R u96 Z1527 96),(R Z5218 u84 84),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2541,Z5868,Z2541,Z2541⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6883 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z7079,(R u65 Z127 65)⟩,⟨Z936,(R Z4911 u36 36),Z936,Z936⟩,⟨Z1923,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1923,Z1923⟩,⟨(R Z2779 u38 38),Z6272,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,Z7411,(R u79 Z341 79)⟩,⟨Z1257,Z5000,Z1257,Z1257⟩,⟨Z2189,Z5574,Z2189,Z2189⟩,⟨(R u106 Z3003 106),Z6556,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4279 u38 38) u86 86),Z7633,(R u15 Z531 15)⟩,⟨Z1409,(R Z5128 u36 36),Z1409,Z1409⟩,⟨(R u106 Z2379 106),(R Z5778 u36 36),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3188,(R Z6746 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z694,(R Z4798 u86 86),Z694,Z694⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5238 u38 38) u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2606 49),Z5972,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3351,(R Z6922 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z174,Z3639,Z7115,Z174⟩,⟨Z990,(R Z4932 u84 84),Z990,Z990⟩,⟨Z2015,(R Z5395 u86 86),Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6348,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3827,Z7433,Z406⟩,⟨Z1298,Z5034,Z1298,Z1298⟩,⟨(R u108 Z2274 108),(R Z5617 u38 38),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4737,(R Z7665 u118 118),(R Z588 u44 44)⟩,⟨Z1465,(R Z5163 u38 38),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5802 u38 38),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u118 118),Z6808,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4826,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5269 u36 36) u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2656,Z6027,Z2656,Z2656⟩,⟨Z3415,(R Z6965 u70 70),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R Z6971 u70 70),(R u1 Z5 1)⟩,⟨(R u15 Z738 15),Z4841,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1761,(R (R Z5276 u36 36) u84 84),Z1761,Z1761⟩,⟨(R Z2671 u36 36),(R Z6052 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z185,Z3649,Z7125,Z185⟩,⟨Z1025,(R Z4938 u86 86),Z1025,Z1025⟩,⟨(R Z2027 u104 104),(R Z5413 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,Z6412,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z420 1),Z3842,Z7441,(R u1 Z420 1)⟩,⟨(R u82 Z1316 82),Z5048,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5624 u38 38),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6623 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z599,Z4743,(R Z7685 u118 118),Z599⟩,⟨Z1478,Z5170,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5809 u38 38),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z6818,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z6992 u70 70),Z35⟩,⟨(R u15 Z762 15),(R Z4871 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1815,(R Z5305 u84 84),Z1815,Z1815⟩,⟨Z2700,(R Z6100 u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3701,Z7171,(R u65 Z232 65)⟩,⟨Z1096,Z4962,Z1096,Z1096⟩,⟨(R Z2104 u42 42),(R Z5478 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2921 49),Z6480,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z460,Z3874,Z7568,Z460⟩,⟨Z1341,(R Z5065 u84 84),Z1341,Z1341⟩,⟨Z2318,Z5685,Z2318,Z2318⟩,⟨(R u108 Z3109 108),Z6699,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4762,Z7720,(R u15 Z634 15)⟩,⟨Z1507,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z5837,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6840,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z7056,(R u1 Z92 1)⟩,⟨(R u82 Z910 82),Z4899,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1894 u38 38),(R (R Z5343 u38 38) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2750 u118 118),Z6165,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z300,Z3747,Z7343,Z300⟩,⟨(R u88 Z1162 88),Z4983,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2171 106),(R Z5551 u38 38),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2978,(R Z6525 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u106 Z500 106),(R Z4059 u86 86),Z7596,(R u106 Z500 106)⟩,⟨(R Z1390 u95 95),Z5099,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2351,(R (R Z5759 u36 36) u38 38),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z6725 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z679,(R Z4785 u86 86),Z7767,Z679⟩,⟨(R u96 Z1538 96),(R Z5223 u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2547 49),Z5882,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6890 u70 70),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3594,Z7097,Z146⟩,⟨Z943,Z4919,Z943,Z943⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z5380 u36 36) u86 86),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z2815 63),Z6301,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3795,Z7420,Z353⟩,⟨Z1265,(R Z5019 u36 36),Z1265,Z1265⟩,⟨(R Z2214 u44 44),Z5584,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3010 106),(R Z6564 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4415,(R Z7641 u118 118),(R u79 Z556 79)⟩,⟨(R u96 Z1426 96),(R Z5149 u36 36),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2385 106),(R Z5784 u36 36),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3197,(R Z6777 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z707,Z4812,Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z5987,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,(R Z6934 u70 70),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,(R Z6976 u70 70),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4846,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R (R Z5283 u38 38) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2679,(R Z6061 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R Z191 u84 84),Z3665,Z7129,(R Z191 u84 84)⟩,⟨Z1046,(R (R Z4943 u38 38) u86 86),Z1046,Z1046⟩,⟨(R u40 Z2039 40),(R Z5417 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2865 40),Z6436,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3848,Z7445,(R u1 Z426 1)⟩,⟨Z1320,Z5052,Z1320,Z1320⟩,⟨(R u108 Z2285 108),Z5641,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3080,Z6660,Z3080,Z3080⟩⟩,⟨⟨(R u108 Z606 108),Z4748,Z7689,(R u108 Z606 108)⟩,⟨Z1482,Z5184,Z1482,Z1482⟩,⟨(R u40 Z2468 40),(R Z5813 u38 38),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3242 63),Z6825,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z6998 u70 70),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z4875 u38 38),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1848,(R Z5309 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2707 49),Z6124,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7297,(R u65 Z239 65)⟩,⟨Z1129,Z4967,Z1129,Z1129⟩,⟨(R u106 Z2110 106),Z5504,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2940 113),Z6492,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z480,Z3878,Z7578,Z480⟩,⟨Z1366,(R Z5071 u84 84),Z1366,Z1366⟩,⟨Z2329,Z5700,Z2329,Z2329⟩,⟨Z3115,Z6707,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),Z4766,(R Z7730 u118 118),(R u79 Z647 79)⟩,⟨Z1517,(R (R Z5205 u84 84) u86 86),Z1517,Z1517⟩,⟨(R u113 Z2526 113),Z5858,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6846 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R Z7066 u118 118),(R u1 Z104 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4903,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1901,(R Z5349 u86 86),Z1901,Z1901⟩,⟨Z2768,Z6244,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z317 15),Z3760,Z7352,(R u15 Z317 15)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4989,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5557 u38 38),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2989 u42 42),Z6535,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z4173,Z7620,(R u106 Z504 106)⟩,⟨Z1396,Z5111,Z1396,Z1396⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5764 u36 36),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6730 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z685,(R (R Z4790 u38 38) u86 86),(R Z7842 u118 118),Z685⟩,⟨(R Z1551 u86 86),(R Z5230 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5918,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3320,(R Z6898 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z162,Z3604,Z7106,Z162⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4923 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u40 Z1981 40),(R (R Z5385 u38 38) u86 86),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z2824 63),Z6312,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z364,Z3813,Z7424,Z364⟩,⟨(R Z1286 u81 81),(R Z5025 u38 38),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2235,Z5593,Z2235,Z2235⟩,⟨(R u63 Z3023 63),Z6579,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,(R Z4617 u38 38),Z7646,Z567⟩,⟨(R u96 Z1433 96),(R Z5155 u36 36),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2390,(R Z5788 u36 36),Z2390,Z2390⟩,⟨Z3203,Z6783,Z3203,Z3203⟩⟩,⟨⟨(R Z719 u70 70),Z4818,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5250 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z5996,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,(R Z6943 u70 70),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R Z6981 u70 70),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4860 u36 36),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R Z5289 u84 84),Z1796,Z1796⟩,⟨Z2687,(R Z6072 u70 70),Z2687,Z2687⟩⟩,⟨⟨(R u1 Z195 1),Z3689,Z7136,(R u1 Z195 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4950 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5441,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z2881 u24 24),(R Z6444 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,Z7453,(R u65 Z441 65)⟩,⟨(R u82 Z1325 82),Z5056,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2295,(R (R Z5663 u36 36) u38 38),Z2295,Z2295⟩,⟨(R Z3092 u44 44),(R Z6668 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4752 u86 86),(R Z7695 u118 118),(R u108 Z610 108)⟩,⟨(R Z1494 u95 95),Z5190,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2504 u104 104),Z5823,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3249 127),Z6829,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3515,(R Z7015 u70 70),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z789 79),Z4881,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1859 108),(R (R Z5317 u36 36) u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2718 49),Z6132,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z255,Z3724,Z7306,Z255⟩,⟨(R Z1150 u24 24),Z4974,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5522 u36 36),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2952 113),Z6500,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3882,Z7585,(R Z484 u42 42)⟩,⟨Z1371,(R (R Z5079 u38 38) u86 86),Z1371,Z1371⟩,⟨Z2340,Z5705,Z2340,Z2340⟩,⟨(R u63 Z3125 63),(R Z6713 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4774 u36 36) u84 84),Z7735,(R u79 Z658 79)⟩,⟨(R Z1522 u32 32),(R (R Z5212 u36 36) u84 84),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2531 113),Z5864,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6880,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,Z7071,(R u65 Z117 65)⟩,⟨Z924,Z4907,Z924,Z924⟩,⟨Z1919,(R (R Z5354 u38 38) u86 86),Z1919,Z1919⟩,⟨(R Z2776 u38 38),Z6256,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3764,(R Z7368 u118 118),(R u79 Z331 79)⟩,⟨Z1235,Z4997,Z1235,Z1235⟩,⟨(R u106 Z2180 106),Z5563,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2997 106),Z6547,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4241 u84 84),(R Z7630 u118 118),(R u15 Z519 15)⟩,⟨Z1403,(R Z5118 u38 38),Z1403,Z1403⟩,⟨(R u106 Z2375 106),(R Z5774 u36 36),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3177,Z6738,Z3177,Z3177⟩⟩,⟨⟨Z690,(R Z4795 u86 86),Z690,Z690⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5234 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2596 49),(R Z5956 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,(R Z6919 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3633,Z7110,(R Z166 u36 36)⟩,⟨Z978,(R (R Z4928 u38 38) u84 84),Z978,Z978⟩,⟨Z1990,(R (R Z5389 u38 38) u86 86),Z1990,Z1990⟩,⟨(R u127 Z2837 127),Z6339,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3820,Z7430,(R u88 Z385 88)⟩,⟨Z1292,Z5030,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5614 u36 36),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3035 63),(R Z6595 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z579,(R Z4734 u84 84),Z7657,Z579⟩,⟨Z1452,(R Z5160 u38 38),Z1452,Z1452⟩,⟨Z2394,(R Z5793 u38 38),Z2394,Z2394⟩,⟨(R Z3224 u118 118),Z6792,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z723 u70 70),Z4823,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5256 u84 84),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6019,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R Z6960 u70 70),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R Z6988 u70 70),(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4866 u36 36),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1808,(R Z5300 u84 84),Z1808,Z1808⟩,⟨(R Z2696 u84 84),(R Z6092 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3694,(R Z7150 u118 118),(R u1 Z206 1)⟩,⟨(R Z1075 u81 81),Z4954,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2083,(R Z5470 u36 36),Z2083,Z2083⟩,⟨Z2912,Z6456,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R Z7486 u118 118),(R u65 Z450 65)⟩,⟨(R u82 Z1331 82),(R Z5060 u84 84),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2303,(R Z5677 u38 38),Z2303,Z2303⟩,⟨(R Z3096 u44 44),Z6692,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4756,Z7704,(R u15 Z619 15)⟩,⟨(R Z1499 u95 95),(R (R Z5194 u84 84) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),Z5833,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z6835,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R Z7035 u70 70),Z88⟩,⟨(R u96 (R u79 Z794 79) 96),Z4893,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1885,(R (R Z5330 u36 36) u86 86),Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3739,Z7332,(R Z270 u38 38)⟩,⟨(R u88 Z1156 88),Z4978,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2167 106),(R Z5547 u36 36),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2958 113),Z6519,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z491,(R Z3987 u86 86),Z7591,Z491⟩,⟨Z1382,(R Z5084 u86 86),Z1382,Z1382⟩,⟨Z2344,(R (R Z5755 u36 36) u38 38),Z2344,Z2344⟩,⟨(R u63 Z3138 63),(R Z6719 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z671,(R Z4780 u84 84),(R Z7757 u118 118),Z671⟩,⟨(R u96 Z1529 96),(R Z5219 u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2542 49),Z5869,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R Z6885 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R Z7080 u118 118),(R u65 Z128 65)⟩,⟨Z937,(R Z4912 u38 38),Z937,Z937⟩,⟨Z1955,(R (R Z5374 u36 36) u86 86),Z1955,Z1955⟩,⟨Z2806,Z6280,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3773,Z7412,(R u79 Z343 79)⟩,⟨Z1259,(R (R Z5012 u36 36) u38 38),Z1259,Z1259⟩,⟨Z2203,Z5575,Z2203,Z2203⟩,⟨Z3004,Z6559,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z544 79),(R Z4301 u86 86),Z7634,(R u79 Z544 79)⟩,⟨Z1410,Z5135,Z1410,Z1410⟩,⟨(R u106 Z2380 106),(R Z5779 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3190,Z6747,Z3190,Z3190⟩⟩,⟨⟨Z695,Z4799,Z695,Z695⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5239 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2607 49),Z5980,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3352,(R Z6929 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3641,(R Z7116 u118 118),Z176⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4933 u84 84),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2016,(R Z5404 u86 86),Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6404,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3828,Z7434,(R u1 Z408 1)⟩,⟨Z1300,Z5035,Z1300,Z1300⟩,⟨(R u108 Z2275 108),(R Z5619 u38 38),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3051 127),Z6608,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4738,Z7675,(R Z589 u44 44)⟩,⟨Z1469,(R Z5164 u38 38),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5803 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u118 118),Z6812,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4828 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5272 u36 36) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2662,Z6028,Z2662,Z2662⟩,⟨Z3417,(R Z6967 u70 70),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R Z6972 u70 70),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4843,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R (R Z5277 u38 38) u84 84),Z1765,Z1765⟩,⟨(R Z2672 u36 36),(R Z6056 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z188 u84 84),Z3651,(R Z7126 u118 118),(R Z188 u84 84)⟩,⟨Z1027,(R Z4939 u86 86),Z1027,Z1027⟩,⟨(R Z2028 u104 104),(R Z5414 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z421 1),Z3843,(R Z7442 u118 118),(R u1 Z421 1)⟩,⟨Z1317,Z5049,Z1317,Z1317⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5630,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3068,(R Z6624 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z600 108),Z4745,Z7686,(R u108 Z600 108)⟩,⟨Z1479,Z5171,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5810 u38 38),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z6819,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R Z6993 u70 70),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4872 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R Z5306 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6108,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R Z7172 u118 118),(R u65 Z233 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4963,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2105 u42 42),(R Z5479 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2929 49),Z6484,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z470,Z3875,Z7572,Z470⟩,⟨Z1343,(R Z5068 u84 84),Z1343,Z1343⟩,⟨Z2319,Z5694,Z2319,Z2319⟩,⟨(R u108 Z3111 108),Z6700,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z643,Z4763,(R Z7721 u118 118),Z643⟩,⟨Z1508,(R (R Z5200 u84 84) u86 86),Z1508,Z1508⟩,⟨(R u49 Z2520 49),Z5853,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6842,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,Z7057,(R u1 Z100 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z4900,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1896 u38 38),(R Z5344 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2757,Z6167,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z308 15),Z3756,Z7347,(R u15 Z308 15)⟩,⟨Z1171,Z4985,Z1171,Z1171⟩,⟨(R u106 Z2172 106),(R Z5554 u38 38),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2986 u42 42),(R Z6527 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4121 u84 84),(R Z7603 u118 118),(R u106 Z501 106)⟩,⟨(R Z1392 u95 95),Z5100,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2352,(R (R Z5760 u36 36) u38 38),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R Z6727 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z682,(R Z4786 u86 86),(R Z7768 u118 118),Z682⟩,⟨(R u96 Z1539 96),(R (R Z5225 u36 36) u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2549 49),Z5890,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z6891 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z149,Z3595,Z7101,Z149⟩,⟨Z960,Z4920,Z960,Z960⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5381 u36 36) u86 86),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2820 63),Z6304,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3799,(R Z7421 u118 118),Z354⟩,⟨Z1268,(R Z5020 u36 36),Z1268,Z1268⟩,⟨(R u108 Z2217 108),Z5586,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3011 106),Z6567,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4416,Z7642,(R u79 Z557 79)⟩,⟨(R u96 Z1427 96),(R Z5152 u36 36),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2386 106),(R Z5785 u36 36),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3199,Z6780,Z3199,Z3199⟩⟩,⟨⟨Z709,Z4814,Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z5988,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R Z6935 u70 70),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3449,(R Z6978 u70 70),(R u1 Z14 1)⟩,⟨(R u79 Z746 79),Z4847,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R (R Z5284 u38 38) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2681,(R Z6063 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R Z192 u84 84),Z3666,Z7133,(R Z192 u84 84)⟩,⟨Z1048,(R Z4944 u86 86),Z1048,Z1048⟩,⟨(R u40 Z2040 40),Z5429,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2870,Z6437,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z7450,(R u65 Z434 65)⟩,⟨Z1321,Z5053,Z1321,Z1321⟩,⟨(R u108 Z2286 108),Z5648,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3082,Z6663,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z607 108),Z4749,Z7691,(R u108 Z607 108)⟩,⟨Z1490,Z5187,Z1490,Z1490⟩,⟨(R u40 Z2469 40),(R Z5814 u38 38),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3243 63),Z6826,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,(R (R Z6999 u70 70) u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),Z4877,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1852 108),(R Z5310 u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2712 49),Z6125,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3718,Z7299,(R Z244 u70 70)⟩,⟨Z1141,(R Z4969 u36 36),Z1141,Z1141⟩,⟨(R u106 Z2115 106),Z5506,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2943 113),Z6493,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3879,Z7579,(R Z481 u42 42)⟩,⟨Z1367,(R Z5072 u84 84),Z1367,Z1367⟩,⟨Z2330,Z5701,Z2330,Z2330⟩,⟨(R u108 Z3117 108),Z6708,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4767,Z7731,(R u79 Z648 79)⟩,⟨Z1518,(R (R Z5206 u84 84) u86 86),Z1518,Z1518⟩,⟨(R u113 Z2527 113),Z5859,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z6847,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z113,Z3553,Z7067,Z113⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4904 u84 84),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1906,(R Z5350 u86 86),Z1906,Z1906⟩,⟨Z2771,Z6248,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z318 15),Z3761,Z7354,(R u15 Z318 15)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4990,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5558 u38 38),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z2990 u42 42),Z6536,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z506,Z4185,(R Z7621 u118 118),Z506⟩,⟨Z1397,Z5112,Z1397,Z1397⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5765 u36 36),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),Z6735,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z686,(R Z4791 u86 86),(R Z7851 u118 118),Z686⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5231 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5922,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3324,(R (R Z6899 u70 70) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3613,Z7107,(R Z163 u36 36)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4924 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u40 Z1983 40),(R (R Z5386 u38 38) u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2826 63),Z6316,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u40 Z366 40),Z3814,Z7425,(R u40 Z366 40)⟩,⟨(R Z1287 u81 81),(R Z5026 u38 38),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z5596,Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6580,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z568,Z4637,Z7649,Z568⟩,⟨(R u96 Z1439 96),(R Z5156 u36 36),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2391 106),(R Z5790 u38 38),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3210,Z6785,Z3210,Z3210⟩⟩,⟨⟨Z720,Z4820,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5253 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6000,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,(R (R Z6944 u70 70) u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z6982 u70 70),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4863 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R Z5290 u84 84),Z1797,Z1797⟩,⟨Z2690,(R Z6080 u70 70),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z199 1),Z3690,Z7142,(R u1 Z199 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4951 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5445 u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u88 Z2892 88),Z6448,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7465,(R u65 Z446 65)⟩,⟨(R u82 Z1328 82),(R (R Z5057 u84 84) u86 86),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2300,(R Z5667 u36 36),Z2300,Z2300⟩,⟨Z3093,Z6671,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z611 108),Z4753,Z7696,(R u108 Z611 108)⟩,⟨(R Z1495 u95 95),Z5191,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2509 49),Z5824,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6830,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R Z7026 u70 70),(R u65 Z65 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4882,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 Z1864 108),(R (R Z5318 u38 38) u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2719 49),Z6136,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3733,Z7321,Z261⟩,⟨(R Z1151 u24 24),Z4975,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5530,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2953 113),Z6504,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3883,(R Z7586 u118 118),(R Z485 u42 42)⟩,⟨Z1375,(R Z5080 u86 86),Z1375,Z1375⟩,⟨Z2341,Z5706,Z2341,Z2341⟩,⟨(R u63 Z3126 63),(R Z6715 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4775 u38 38) u84 84),Z7737,(R u79 Z659 79)⟩,⟨(R Z1523 u32 32),(R (R Z5213 u38 38) u84 84),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2534 113),Z5865,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z6881 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7072,(R u65 Z118 65)⟩,⟨Z925,Z4908,Z925,Z925⟩,⟨Z1920,(R Z5360 u86 86),Z1920,Z1920⟩,⟨(R Z2777 u38 38),Z6260,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7395 u118 118),(R u79 Z335 79)⟩,⟨Z1236,Z4998,Z1236,Z1236⟩,⟨(R u106 Z2182 106),Z5564,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2998,Z6548,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z524 15),(R Z4243 u84 84),Z7631,(R u15 Z524 15)⟩,⟨Z1404,Z5123,Z1404,Z1404⟩,⟨Z2376,(R Z5775 u36 36),Z2376,Z2376⟩,⟨Z3182,Z6744,Z3182,Z3182⟩⟩,⟨⟨Z691,(R Z4796 u86 86),Z691,Z691⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5235 u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2597 49),Z5960,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,(R Z6920 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3635,Z7112,(R Z167 u36 36)⟩,⟨Z979,(R Z4929 u84 84),Z979,Z979⟩,⟨Z1993,(R Z5393 u86 86),Z1993,Z1993⟩,⟨(R u127 Z2840 127),Z6340,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3823,Z7431,(R u88 Z396 88)⟩,⟨Z1294,Z5032,Z1294,Z1294⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5615 u36 36),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3036 63),(R Z6596 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z586,(R Z4735 u86 86),(R Z7658 u118 118),Z586⟩,⟨Z1454,(R Z5161 u38 38),Z1454,Z1454⟩,⟨Z2398,(R Z5794 u38 38),Z2398,Z2398⟩,⟨(R Z3225 u118 118),Z6806,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4824,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5257 u84 84),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2647,Z6020,Z2647,Z2647⟩,⟨Z3412,(R Z6961 u70 70),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z6989 u70 70),(R u65 Z25 65)⟩,⟨Z758,(R Z4867 u36 36),Z758,Z758⟩,⟨Z1812,(R Z5302 u84 84),Z1812,Z1812⟩,⟨(R Z2697 u84 84),(R (R Z6095 u70 70) u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u1 Z207 1),Z3696,Z7151,(R u1 Z207 1)⟩,⟨Z1084,(R Z4956 u36 36),Z1084,Z1084⟩,⟨Z2095,(R Z5471 u36 36),Z2095,Z2095⟩,⟨(R u49 Z2914 49),Z6460,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,Z7487,(R u65 Z452 65)⟩,⟨(R u82 Z1332 82),(R Z5061 u84 84),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2304,(R Z5678 u38 38),Z2304,Z2304⟩,⟨(R Z3097 u44 44),(R Z6693 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4758 u36 36),Z7709,(R u15 Z621 15)⟩,⟨Z1500,(R (R Z5195 u84 84) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z5834,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),Z6836,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R (R Z7036 u70 70) u118 118),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4896,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1887,(R Z5337 u86 86),Z1887,Z1887⟩,⟨(R u113 Z2743 113),Z6160,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3741,Z7333,(R Z271 u38 38)⟩,⟨(R u88 Z1158 88),Z4979,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2168 106),(R Z5548 u36 36),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2965,Z6520,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z492 106),(R Z4009 u36 36),Z7593,(R u106 Z492 106)⟩,⟨Z1387,(R Z5085 u86 86),Z1387,Z1387⟩,⟨Z2345,(R (R Z5756 u36 36) u38 38),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z6720 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z676,(R Z4781 u84 84),Z7758,Z676⟩,⟨(R u96 Z1530 96),(R Z5220 u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2543 49),Z5870,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6886 u70 70),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7081,(R u65 Z129 65)⟩,⟨Z938,Z4916,Z938,Z938⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5377 u36 36) u86 86),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2808 63),Z6284,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,Z7413,(R u79 Z344 79)⟩,⟨Z1260,(R Z5013 u36 36),Z1260,Z1260⟩,⟨Z2204,Z5579,Z2204,Z2204⟩,⟨(R u106 Z3005 106),Z6560,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4305 u86 86),Z7635,(R u79 Z550 79)⟩,⟨Z1414,Z5136,Z1414,Z1414⟩,⟨(R u106 Z2381 106),(R Z5780 u36 36),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,Z6764,Z3194,Z3194⟩⟩,⟨⟨Z697,(R Z4804 u38 38),Z697,Z697⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5241 u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2608 49),Z5981,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,(R (R Z6930 u70 70) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z178,Z3642,Z7117,Z178⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4934 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2019,(R Z5405 u86 86),Z2019,Z2019⟩,⟨(R u127 Z2849 127),Z6405,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3829,Z7435,(R u1 Z411 1)⟩,⟨Z1301,Z5043,Z1301,Z1301⟩,⟨(R u108 Z2277 108),(R Z5621 u38 38),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3056 127),Z6616,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4739,(R Z7676 u118 118),(R Z590 u44 44)⟩,⟨Z1470,Z5166,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5804 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u118 118),Z6815,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4829 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1749 106),(R (R Z5273 u36 36) u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2665,(R Z6032 u70 70),Z2665,Z2665⟩,⟨Z3418,(R Z6968 u70 70),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35476 ok35476)
