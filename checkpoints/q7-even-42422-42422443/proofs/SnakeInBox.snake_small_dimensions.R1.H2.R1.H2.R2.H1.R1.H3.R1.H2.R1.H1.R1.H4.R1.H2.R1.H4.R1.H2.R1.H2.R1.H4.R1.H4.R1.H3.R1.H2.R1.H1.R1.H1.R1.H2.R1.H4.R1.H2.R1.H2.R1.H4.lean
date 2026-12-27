import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s22559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822122127965194256400) (lf 57349) (lf 57349)) (node (lf 91277957943850287122137102) (lf 9298113878533520130106) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 882806686598234124) (lf 121510330671253) (lf 121510330671253)) (lf 1056881)) (node (node (lf 1140973579) (lf 92362466721816) (lf 1140973579) (lf 1140973579)) (node (lf 35737953558569) (lf 12818284556) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297895580) (lf 1098959680724336660) (lf 138553297895580) (lf 138553297895580)) (lf 3506491)) (node (node (lf 116558702747780) (lf 7084306414808068325404) (lf 116558702747780) (lf 116558702747780)) (node (lf 1597507) (lf 108864469516336) (lf 1597507) (lf 1597507)) (node (lf 16040911023) (lf 97863514685490) (lf 16040911023) (lf 16040911023)) (lf 3252619)) (node (node (lf 1826971) (lf 9298023796645367906344) (lf 1826971) (lf 1826971)) (node (lf 131405666967751) (lf 1004418179583852624) (lf 131405666967751) (lf 131405666967751)) (lf 141303956283577) (lf 107215269134388))) (node (node (node (lf 872488965) (lf 9297942718657935556624) (lf 872488965) (lf 872488965)) (node (lf 32439284441139) (lf 9150666030031676768320) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 945870276460675084) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 1116988373152940056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106115288719529) (lf 1004400583371014164) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 101159096746026) (lf 1990891) (lf 1990891)) (lf 3342663)) (node (node (lf 1269787) (lf 1116978477548339228) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 1004418177570586674) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255332435) (lf 9002920936257845018680) (lf 8255332435) (lf 8255332435)) (lf 878287698908119056)) (node (node (lf 532513) (lf 9297996778346138517550) (lf 532513) (lf 532513)) (node (lf 7583965201) (lf 74770817318920) (lf 7583965201) (lf 7583965201)) (lf 16846315707) (lf 878307492936286266))) (node (node (node (lf 11208302727) (lf 7896071233846752313360) (lf 11208302727) (lf 11208302727)) (node (lf 64325524299827) (lf 1004384089891045384) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 936830091722620948) (lf 138003542139091) (lf 138003542139091)) (lf 3277077)) (node (node (lf 936836693155233928) (lf 954865381221548056) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126004372998078618) (lf 1099000914557960212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 107756703416368) (lf 15503777959) (lf 15503777959)) (lf 3391835)) (node (node (lf 18143888187405) (lf 8043735265026314502172) (lf 18143888187405) (lf 18143888187405)) (node (lf 13960249480) (lf 107764957872188) (lf 13960249480) (lf 13960249480)) (node (lf 68727329169461) (lf 111057654333500) (lf 68727329169461) (lf 68727329169461)) (lf 100059182293016)) (node (node (lf 127005338443943) (lf 9298276001523035996206) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056162730178) (lf 936823494652854280) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980549853) (lf 1135020368882270286))) (node (node (node (lf 92918464454789) (lf 9150666003643397701648) (lf 92918464454789) (lf 92918464454789)) (node (lf 101717107957927) (lf 1004413776705437704) (lf 101717107957927) (lf 101717107957927)) (node (lf 761941) (lf 936830091722719252) (lf 761941) (lf 761941)) (lf 3424553)) (node (node (lf 14161436819) (lf 963886874261880856) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 990896932522786854) (lf 516143) (lf 516143)) (node (lf 1974507) (lf 1098989367538040880) (lf 1974507) (lf 1974507)) (lf 3342691)) (node (node (lf 120957017759898) (lf 837761893560385576) (lf 120957017759898) (lf 120957017759898)) (node (lf 6241738765) (lf 1098986074036666436) (lf 6241738765) (lf 6241738765)) (node (lf 16712130803) (lf 9003002015344788996178) (lf 16712130803) (lf 16712130803)) (lf 107212853116956)) (node (node (lf 57728186064937) (lf 1117010363385823284) (lf 57728186064937) (lf 57728186064937)) (node (lf 7852499029) (lf 9003001974662858768392) (lf 7852499029) (lf 7852499029)) (lf 2056383) (lf 819734300642705424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297861653864642740240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 9150566947541339553850) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 1098979471933243404) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249050865)) (node (node (lf 5301723147) (lf 954855485616750616) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136297) (lf 108864469516300) (lf 66524279136297) (lf 66524279136297)) (node (lf 761937) (lf 936839987327270950) (lf 761937) (lf 761937)) (lf 3506497)) (node (node (lf 5838921751) (lf 783712100559470620) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 115461539381296) (lf 680003) (lf 680003)) (node (lf 62129454063665) (lf 891813885987225656) (lf 62129454063665) (lf 62129454063665)) (lf 3375485)) (node (node (lf 1564815) (lf 9150666016837537234984) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297806) (lf 122609505992784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140754200477880) (lf 131954482479156))) (node (node (node (lf 4630618117) (lf 927820693310439440) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319405306755432466) (lf 9298122896727891165262) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 991319) (lf 1098999263142838284) (lf 991319) (lf 991319)) (lf 3211529)) (node (node (lf 26939175837705) (lf 105557411659800) (lf 26939175837705) (lf 26939175837705)) (node (lf 105565532897448) (lf 891817739512496148) (lf 105565532897448) (lf 105565532897448)) (node (lf 7852597349) (lf 990902974870536234) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 10537361555) (lf 7084387479601361141788) (lf 10537361555) (lf 10537361555)) (node (lf 15503909063) (lf 122607895019576) (lf 15503909063) (lf 15503909063)) (node (lf 16443662547) (lf 9003002001051137835064) (lf 16443662547) (lf 16443662547)) (lf 878307490117713936)) (node (node (lf 105563922071696) (lf 9150449847353957941294) (lf 105563922071696) (lf 105563922071696)) (node (lf 131955422773392) (lf 6789068426640514777096) (lf 131955422773392) (lf 131955422773392)) (lf 9298289549712696230074) (lf 1116999922454822970))) (node (node (node (lf 13356032135) (lf 7896134284241535614992) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 122604673695752) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 6789203541226405904404) (lf 138003407855819) (lf 138003407855819)) (lf 3375389)) (node (node (lf 1812111379) (lf 1135009369000722456) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311931) (lf 860285396503117862) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807751488355205487820840) (lf 115454224334896) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375457)) (node (node (lf 51131384569869) (lf 8043744272225569259548) (lf 51131384569869) (lf 51131384569869)) (node (lf 58829979639883) (lf 122609640030268) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905641320661) (lf 990907372917112892) (lf 136905641320661) (lf 136905641320661)) (lf 107214866432024)) (node (node (lf 819750800968704134) (lf 864793387331960884) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8929206034056095482002) (lf 828737102253850632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1007735) (lf 1117010368419266646))) (node (node (node (lf 756683911430455428) (lf 783712100156669976) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 135802102669479) (lf 1004423672310235144) (lf 135802102669479) (lf 135802102669479)) (node (lf 761885) (lf 1098959680723976212) (lf 761885) (lf 761885)) (lf 3326251)) (node (node (lf 46731190542357) (lf 1135023662652096536) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564847) (lf 1098983323579875366) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 1098992666072973360) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 270351) (lf 1134999473396023336) (lf 270351) (lf 270351)) (node (lf 6241689613) (lf 990900782491205702) (lf 6241689613) (lf 6241689613)) (lf 16577880279) (lf 963877533110681628)) (node (node (lf 12416524455) (lf 1135043453861691444) (lf 12416524455) (lf 12416524455)) (node (lf 7852433429) (lf 1098959680723648524) (lf 7852433429) (lf 7852433429)) (lf 1958111) (lf 954842291477086224)))) (node (node (node (node (lf 1597573) (lf 8855193839290336739344) (lf 1597573) (lf 1597573)) (node (lf 35737416622097) (lf 8855392024062220468288) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653250196) (lf 115454224334860) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248952513)) (node (node (lf 9731956871) (lf 1134999473395925016) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023605) (lf 122609640030220) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 828753597881057318) (lf 876645) (lf 876645)) (lf 3195205)) (node (node (lf 14429642887) (lf 8855220867485170778140) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 134153237332016) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991730552880) (lf 101162049568824) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539325)) (node (node (lf 2214830097) (lf 954858784151732270) (lf 2214830097) (lf 2214830097)) (node (lf 663631) (lf 1098993770618060882) (lf 663631) (lf 663631)) (lf 8389615675) (lf 138551552344116))) (node (node (node (lf 13221568645) (lf 1080943082922737680) (lf 13221568645) (lf 13221568645)) (node (lf 133053390700723) (lf 9150566962934502342742) (lf 133053390700723) (lf 133053390700723)) (node (lf 696345) (lf 81367887331348) (lf 696345) (lf 696345)) (lf 3326217)) (node (node (lf 82209907356971112272592904) (lf 131948911951896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 136352328261800) (lf 1004417076045676564) (lf 136352328261800) (lf 136352328261800)) (node (lf 7047274567) (lf 101159096746032) (lf 7047274567) (lf 7047274567)) (lf 3539279)) (node (node (lf 12550627475) (lf 7600923335263932383260) (lf 12550627475) (lf 12550627475)) (node (lf 14027382981) (lf 1004411580903374904) (lf 14027382981) (lf 14027382981)) (node (lf 16846315731) (lf 945863679390810172) (lf 16846315731) (lf 16846315731)) (lf 981891930814890000)) (node (node (lf 1384581) (lf 8855392014166615818286) (lf 1384581) (lf 1384581)) (node (lf 102158438002440724053245970) (lf 747672308155727880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 14020102025499227619388) (lf 963877535526600768))) (node (node (node (lf 9739988966106397196292) (lf 8855391997673941401616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11363716799950966136852) (lf 1004403881100640264) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956933029609626) (lf 828743699323617300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522845)) (node (node (lf 10134659219) (lf 981890277923356696) (lf 10134659219) (lf 10134659219)) (node (lf 35738221977629) (lf 105014501015590) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 909834881834975280) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982089117834) (lf 14966128700) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355885498580) (lf 8117477227315245695044) (lf 136355885498580) (lf 136355885498580)) (lf 116553869975576)) (node (node (lf 1035927981531652230) (lf 954868679756480564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5704933397) (lf 9002839845076273135624) (lf 5704933397) (lf 5704933397)) (lf 2105595) (lf 1135026965952036954))) (node (node (node (lf 13624270987) (lf 927827290380009496) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 1099000913752653832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 9002902902068126203924) (lf 8389369885) (lf 8389369885)) (lf 3375413)) (node (node (lf 83418980840614172431630340) (lf 1135024762163740696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 96718788228421268288176160) (lf 14965768234) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449731119) (lf 7674674294856513683506) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 1319067) (lf 7822257249148155150376) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 1099000917913403462) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 1135014318951071772)) (node (node (lf 101166412513416) (lf 9298276005921082507318) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135043605) (lf 107756703318028) (lf 64327135043605) (lf 64327135043605)) (lf 2105473) (lf 1116971880478343184)))) (node (node (node (node (lf 1204363) (lf 7822203192758487072784) (lf 1204363) (lf 1204363)) (node (lf 62126769446953) (lf 8855401031261475225664) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164807) (lf 936856480001851404) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 13892706443) (lf 954858784151683096) (lf 13892706443) (lf 13892706443)) (node (lf 35737953443865) (lf 134155384815628) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 91266444918822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439)) (node (node (lf 1677893641) (lf 837755296490618908) (lf 1677893641) (lf 1677893641)) (node (lf 116561454579844) (lf 122607492366386) (lf 116561454579844) (lf 116561454579844)) (node (lf 140753663541456) (lf 7748515317645549535288) (lf 140753663541456) (lf 140753663541456)) (lf 3441023)) (node (node (lf 4362346521) (lf 6863008546213539004462) (lf 4362346521) (lf 4362346521)) (node (lf 62127843434513) (lf 1099000919389798492) (lf 62127843434513) (lf 62127843434513)) (lf 16980599019) (lf 963877534855512118))) (node (node (node (lf 1105927) (lf 7896044212248988041232) (lf 1105927) (lf 1105927)) (node (lf 33538930286643) (lf 122606687084582) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 81367887380500) (lf 51133398278219) (lf 51133398278219)) (lf 3375377)) (node (node (lf 87970662170760) (lf 954863182198259736) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 1004423673115541524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 945857082320945200) (lf 16040911047) (lf 16040911047)) (lf 3178841)) (node (node (lf 14698373275) (lf 9150449837458353291292) (lf 14698373275) (lf 14698373275)) (node (lf 13960265924) (lf 990896933730746424) (lf 13960265924) (lf 13960265924)) (node (lf 2007157) (lf 909835981346619452) (lf 2007157) (lf 2007157)) (lf 107212852920344)) (node (node (lf 88859811084653856798556166) (lf 9298122879135705120814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361361107) (lf 828737101985349640) (lf 133605361361107) (lf 133605361361107)) (lf 16980599029) (lf 1135014321366990912))) (node (node (node (lf 9740061028098951421956) (lf 9298122862643030704144) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 93696104730989123407855654) (lf 1004410478170505224) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761947) (lf 9002839851673342902292) (lf 761947) (lf 761947)) (lf 3522847)) (node (node (lf 12013723795) (lf 954876376337989656) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1004411579695415334) (lf 1564735) (lf 1564735)) (node (lf 1925323) (lf 1098986069003108400) (lf 1925323) (lf 1925323)) (lf 3195235)) (node (node (lf 121506840682645) (lf 7084333443002902364200) (lf 121506840682645) (lf 121506840682645)) (node (lf 6241787979) (lf 1004418178778546244) (lf 6241787979) (lf 6241787979)) (node (lf 8121147479) (lf 8117477228414757322822) (lf 8121147479) (lf 8121147479)) (lf 119859854393368)) (node (node (lf 57727649128487) (lf 1117005965339246644) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135158341) (lf 990866690986704904) (lf 64327135158341) (lf 64327135158341)) (lf 2105535) (lf 702640708586242064))) (node (node (node (lf 1140957189) (lf 1080949679992307736) (lf 1140957189) (lf 1140957189)) (node (lf 35737953558581) (lf 14965620748) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053717661) (lf 8117513229723985657876) (lf 139103053717661) (lf 139103053717661)) (lf 3408183)) (node (node (lf 117108525670533) (lf 1135043453861691416) (lf 117108525670533) (lf 117108525670533)) (node (lf 140750441922744) (lf 122607492284464) (lf 140750441922744) (lf 140750441922744)) (node (lf 16175194287) (lf 909824986230259762) (lf 16175194287) (lf 16175194287)) (lf 3178869)) (node (node (lf 1826977) (lf 7896071247040891846696) (lf 1826977) (lf 1826977)) (node (lf 12322920481182758551566) (lf 1004418179181199434) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 66528306077753) (lf 1080971124630487086)) (node (node (lf 10994736874783047434250) (lf 8043645209526441345082) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134704470319301) (lf 6979715084) (lf 134704470319301) (lf 134704470319301)) (lf 8658067521) (lf 702640710196887568))))) (node (node (node (node (node (lf 155653) (lf 7895909104260166680592) (lf 155653) (lf 155653)) (node (lf 104465350049934) (lf 8043744288718243676218) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206549) (lf 909828284765110284) (lf 134705007206549) (lf 134705007206549)) (lf 8657969217)) (node (node (lf 1140973575) (lf 819747494782369816) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558553) (lf 14965768204) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 828753594659766310) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 1237015) (lf 7895963154052764991516) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 122608834625584) (lf 565315) (lf 565315)) (node (lf 16040714415) (lf 1098976173398392882) (lf 16040714415) (lf 16040714415)) (lf 3449251)) (node (node (lf 1237135) (lf 9150539916047970631720) (lf 1237135) (lf 1237135)) (node (lf 114912858267791) (lf 990906280049344592) (lf 114912858267791) (lf 114912858267791)) (lf 140754200477940) (lf 113262784528436))) (node (node (node (lf 1409359877) (lf 819734300642934800) (lf 1409359877) (lf 1409359877)) (node (lf 30240126951443) (lf 9298239982621621616704) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553853078) (lf 990906273405468684) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326211)) (node (node (lf 1187857) (lf 1135002771930857496) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 860288693830090772) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 936849882931986474) (lf 1925315) (lf 1925315)) (lf 3375437)) (node (node (lf 3959660571) (lf 1134992876326256668) (lf 3959660571) (lf 3959660571)) (node (lf 14430101703) (lf 105015306682418) (lf 14430101703) (lf 14430101703)) (node (lf 7718199347) (lf 8117504242315940200504) (lf 7718199347) (lf 7718199347)) (lf 878297594512916496)) (node (node (lf 10805813393) (lf 7822284274044454305838) (lf 10805813393) (lf 10805813393)) (node (lf 16174948559) (lf 936823494652559368) (lf 16174948559) (lf 16174948559)) (lf 16846250203) (lf 927848738104918074))) (node (node (node (lf 13355786375) (lf 8855301925681393827856) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 860278797419986952) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 945837291111579668) (lf 121510733439131) (lf 121510733439131)) (lf 3293461)) (node (node (lf 114359947894920) (lf 963872580610506776) (lf 114359947894920) (lf 114359947894920)) (node (lf 137451705688218) (lf 105014500868134) (lf 137451705688218) (lf 137451705688218)) (node (lf 1108016365720617126) (lf 108856349261872) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473755)) (node (node (lf 33537050976269) (lf 8855392004271011168284) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 122608700391484) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582389332) (lf 1098989367538040892) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 100060054863896)) (node (node (lf 100616656707719) (lf 864791188308672564) (lf 100616656707719) (lf 100616656707719)) (node (lf 8043744303020015894674) (lf 945830694041813000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153060609606975708) (lf 963886881576763476))) (node (node (node (lf 9731907717) (lf 9298239956233342550032) (lf 9731907717) (lf 9731907717)) (node (lf 101717107957911) (lf 945860934235734024) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 945837291111677972) (lf 8389369941) (lf 8389369941)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 981901273039798296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 1004423674323501094) (lf 1581247) (lf 1581247)) (node (lf 2072811) (lf 945870276460675120) (lf 2072811) (lf 2072811)) (lf 3178857)) (node (node (lf 120956816408724) (lf 864783491727261736) (lf 120956816408724) (lf 120956816408724)) (node (lf 6241787973) (lf 1099000917779185732) (lf 6241787973) (lf 6241787973)) (lf 16712130791) (lf 878301993364799516)) (node (node (lf 57727649128457) (lf 1117012562409111604) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241820693) (lf 81367081844748) (lf 6241820693) (lf 6241820693)) (lf 2023663) (lf 837748699420622864)))) (node (node (node (node (lf 1106053) (lf 6420223621556246741008) (lf 1106053) (lf 1106053)) (node (lf 35737416622121) (lf 9298276008120105762874) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 107756703416332) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249050817)) (node (node (lf 5301723143) (lf 963862685005709336) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136281) (lf 122608834625548) (lf 66524279136281) (lf 66524279136281)) (node (lf 1056861) (lf 801731997163995174) (lf 1056861) (lf 1056861)) (lf 3522881)) (node (node (lf 12282159251) (lf 6862972507520915324956) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 120959097602096) (lf 1614019) (lf 1614019)) (node (lf 13577380161132323209296) (lf 936849882932019256) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3391869)) (node (node (lf 1826959) (lf 819750793317351470) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125265038) (lf 990907379560972370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140754200461496) (lf 136347495333923))) (node (node (node (lf 4630683653) (lf 954842291477315600) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 9298276019115222040654) (lf 102816619585683) (lf 102816619585683)) (node (lf 712729) (lf 747678905225494548) (lf 712729) (lf 712729)) (lf 3227913)) (node (node (lf 44531361882121) (lf 113254932578328) (lf 44531361882121) (lf 44531361882121)) (node (lf 136352328261814) (lf 1004411578487455764) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047258181) (lf 828760191729549360) (lf 7047258181) (lf 7047258181)) (lf 3408207)) (node (node (lf 10537361547) (lf 8855274910680699322396) (lf 10537361547) (lf 10537361547)) (node (lf 14430036103) (lf 882810542673657912) (lf 14430036103) (lf 14430036103)) (node (lf 16443662515) (lf 891820483057057852) (lf 16443662515) (lf 16443662515)) (lf 927848735286345744)) (node (node (lf 319523) (lf 9298023799943902789678) (lf 319523) (lf 319523)) (node (lf 47834460741651) (lf 666607515668217864) (lf 47834460741651) (lf 47834460741651)) (lf 2072701) (lf 1135014320964337722))) (node (node (node (lf 7305658333200028598407) (lf 8855364976076177129488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299797) (lf 860285394489851912) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 801722101559345172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 3422724115) (lf 927847081589604376) (lf 3422724115) (lf 3422724115)) (node (lf 33539064504349) (lf 1004400584578973734) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282160193960349040680) (lf 120952453562416) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408225)) (node (node (lf 85835946946058649289785356) (lf 9150548916650155622428) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410416439435) (lf 120959097602108) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104664576213) (lf 120953259130940) (lf 139104664576213) (lf 139104664576213)) (lf 105557411520536)) (node (node (lf 1035927981531660455) (lf 1080966172666970164) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1744981) (lf 7674674271766769500168) (lf 1744981) (lf 1744981)) (lf 1007727) (lf 1135024766928781398))) (node (node (node (lf 2885787659) (lf 85765396856856) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 105012488110088) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 7748515297854340235284) (lf 8389369885) (lf 8389369885)) (lf 3359023)) (node (node (lf 46732801155093) (lf 981902372551442456) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 1099000915765919782) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 1098999263142838320) (lf 7584211023) (lf 7584211023)) (lf 3342697)) (node (node (lf 221207) (lf 7084369471799921393704) (lf 221207) (lf 221207)) (node (lf 1495245659191197764) (lf 1004423676470984774) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 16577880247) (lf 981891931620196380)) (node (node (lf 11342766217) (lf 7822284278442500816950) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045637) (lf 91263491948556) (lf 64327672045637) (lf 64327672045637)) (lf 1958079) (lf 963849490866044944)))) (node (node (node (node (lf 1138823) (lf 9150341744470226436112) (lf 1138823) (lf 1138823)) (node (lf 62126769446959) (lf 9150539929242110165056) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 120952453562380) (lf 1761367) (lf 1761367)) (lf 1157563659344281792)) (node (node (lf 11745239183) (lf 95661001654296) (lf 11745239183) (lf 11745239183)) (node (lf 31339638497305) (lf 122610311200780) (lf 31339638497305) (lf 31339638497305)) (node (lf 876647) (lf 882796790993616934) (lf 876647) (lf 876647)) (lf 3260741)) (node (node (lf 14429905047) (lf 9150368772665060474908) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 134155384815664) (lf 1613893) (lf 1613893)) (node (lf 13577380161131920359472) (lf 1098979471933276216) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3359103)) (node (node (lf 4362346525) (lf 1080959575597154350) (lf 4362346525) (lf 4362346525)) (node (lf 5436465169) (lf 1099000918718709842) (lf 5436465169) (lf 5436465169)) (lf 8255266907) (lf 878304194132918326))) (node (node (node (lf 1220741) (lf 1116971880478572560) (lf 1220741) (lf 1220741)) (node (lf 133053122240658) (lf 9150666042126304673878) (lf 133053122240658) (lf 133053122240658)) (node (lf 991257) (lf 1098959680723828756) (lf 991257) (lf 991257)) (lf 3178765)) (node (node (lf 82209907429036952849072140) (lf 136347495333912) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33539064487979) (lf 945860935041040404) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 882806686598234160) (lf 7047274535) (lf 7047274535)) (lf 3162451)) (node (node (lf 14698111123) (lf 7822284264148849655836) (lf 14698111123) (lf 14698111123)) (node (lf 13356277897) (lf 909832140437930040) (lf 13356277897) (lf 13356277897)) (node (lf 16846315699) (lf 990899676335603772) (lf 16846315699) (lf 16846315699)) (lf 1080971122617221136)) (node (node (lf 1376388) (lf 8043744282121173909550) (lf 1376388) (lf 1376388)) (node (lf 120410953392339) (lf 6789149491433807593480) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672658288700) (lf 981891934036115520))) (node (node (node (lf 9740061023700435124228) (lf 9150539902853831098384) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499191) (lf 105012487749640) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 7231952420594004721684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359007)) (node (node (lf 10403094675) (lf 1080969471201902616) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311925) (lf 122606687060006) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181262891) (lf 936856480001851440) (lf 7181262891) (lf 7181262891)) (lf 3514795)) (node (node (lf 85837127663780156267462668) (lf 9298275991627431346204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1053955576127045770) (lf 134155384815676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554908754132) (lf 8117513256112264724548) (lf 138554908754132) (lf 138554908754132)) (lf 116561319460888)) (node (node (lf 1384489) (lf 1080969471201902644) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 882780298319200264) (lf 51132995625029) (lf 51132995625029)) (lf 2105591) (lf 1117024662070427760))) (node (node (node (lf 13624369291) (lf 954848888546885656) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 122605478772748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 9002920916466635718676) (lf 139103053766869) (lf 139103053766869)) (lf 3391797)) (node (node (lf 83418980840616371454885892) (lf 1117012562409111576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 96718788228421268019740704) (lf 107764957872170) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175194347) (lf 9002839868166017318962) (lf 16175194347) (lf 16175194347)) (lf 3482023)) (node (node (lf 1319063) (lf 8855274917277769089064) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 936859785985917002) (lf 61028197556295) (lf 61028197556295)) (lf 9150697582724241866934) (lf 107213658423336)) (node (node (lf 32438747488267) (lf 7600923351756606799930) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510330785989) (lf 111055640854540) (lf 121510330785989) (lf 121510330785989)) (lf 8658067577) (lf 1134986279256260624)))) (node (node (node (node (lf 1597587) (lf 7895990169053459496976) (lf 1597587) (lf 1597587)) (node (lf 62125695639569) (lf 9150548936441364922432) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 936857579513495564) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 11745222791) (lf 963865983540641816) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 860278798225293332) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 101158828245034) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 3825410069) (lf 864776894657495068) (lf 3825410069) (lf 3825410069)) (node (lf 1630279) (lf 882810542271004722) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 8117450199120411656248) (lf 1990771) (lf 1990771)) (lf 3506559)) (node (node (lf 270361) (lf 9297978763947629002798) (lf 270361) (lf 270361)) (node (lf 925777) (lf 134153237332072) (lf 925777) (lf 925777)) (lf 16980599003) (lf 1080971125167358006))) (node (node (node (lf 2617319431) (lf 9150422809263519252496) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 122608834625599) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388745191374922) (lf 882786895388868628) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3457297)) (node (node (lf 936836693155233928) (lf 1080963973643681816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001260109979) (lf 105013293416468) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 990893079265738800) (lf 16040911015) (lf 16040911015)) (lf 3211609)) (node (node (lf 1286173) (lf 9298023790048298139676) (lf 1286173) (lf 1286173)) (node (lf 114362498449544) (lf 105015709335608) (lf 114362498449544) (lf 114362498449544)) (node (lf 68727597867093) (lf 990900775847247932) (lf 68727597867093) (lf 68727597867093)) (lf 95660598911000)) (node (node (lf 88859811120682653817520134) (lf 9150566940944269787182) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410819158163) (lf 74770817613832) (lf 120410819158163) (lf 120410819158163)) (lf 16980599005) (lf 963883583041880142))) (node (node (node (lf 92918464454791) (lf 8855419019271705673744) (lf 92918464454791) (lf 92918464454791)) (node (lf 93696104730989123407855638) (lf 891817738707189768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 882786895388966932) (lf 8389369947) (lf 8389369947)) (lf 3162407)) (node (node (lf 14161207443) (lf 963883575726948376) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 1004413778718703654) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 936859778536783920) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 87971467575444) (lf 8855220874082240544808) (lf 87971467575444) (lf 87971467575444)) (node (lf 5436432397) (lf 1004423676336767044) (lf 5436432397) (lf 5436432397)) (node (lf 8121147447) (lf 8117504252211544850506) (lf 8121147447) (lf 8121147447)) (lf 136352529055768)) (node (node (lf 57728185999399) (lf 1080980466318344244) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734814781461) (lf 74773770502152) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 756683904919994384))) (node (node (node (lf 1946296333) (lf 1116978477548142616) (lf 1946296333) (lf 1946296333)) (node (lf 31339772813353) (lf 14965669900) (lf 31339772813353) (lf 31339772813353)) (node (lf 138553297944788) (lf 9002956945263654748180) (lf 138553297944788) (lf 138553297944788)) (lf 3424567)) (node (node (lf 85771907383428) (lf 6420223628153316507676) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231119008) (lf 12818284592) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943823) (lf 936846584397135922) (lf 16040943823) (lf 16040943823)) (lf 3195253)) (node (node (lf 1269911) (lf 8043645199630836695080) (lf 1269911) (lf 1269911)) (node (lf 12322920481182758518798) (lf 1004423676739420234) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8121131065) (lf 1116999921649516590)) (node (node (lf 10994736881380117200906) (lf 8855301948771138011194) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117112149942421) (lf 134148203610124) (lf 117112149942421) (lf 117112149942421)) (lf 8658034801) (lf 6715317483540607893520))))) (node (node (node (node (node (lf 286725) (lf 8855139796094808195088) (lf 286725) (lf 286725)) (node (lf 130854635823270) (lf 9150548933142830039098) (lf 130854635823270) (lf 130854635823270)) (node (lf 134704470204565) (lf 936849882931986444) (lf 134704470204565) (lf 134704470204565)) (lf 1056833)) (node (node (lf 3154255887) (lf 837761893560287256) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 107764957872140) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 91263492030502) (lf 1827031) (lf 1827031)) (lf 3408193)) (node (node (lf 3691192343) (lf 8855193845887406506012) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 122609103093808) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 9002947954557074407474) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075)) (node (node (lf 1564823) (lf 9150548923247225389096) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125297862) (lf 1004423677142073424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153058410315284664) (lf 117660831105076))) (node (node (node (lf 4630585349) (lf 837748699420852240) (lf 4630585349) (lf 4630585349)) (node (lf 32439284424723) (lf 9298276011418640646208) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 1098992666072973324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023)) (node (node (lf 26939175854093) (lf 100059182432280) (lf 26939175854093) (lf 26939175854093)) (node (lf 136901614297257) (lf 882810540257738772) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 107756703416362) (lf 1990851) (lf 1990851)) (lf 3391821)) (node (node (lf 6107144219) (lf 7084369465202851627036) (lf 6107144219) (lf 6107144219)) (node (lf 15503843527) (lf 1099000916571226162) (lf 15503843527) (lf 15503843527)) (node (lf 16577896691) (lf 936849884542795832) (lf 16577896691) (lf 16577896691)) (lf 878301992559493136)) (node (node (lf 12953329821) (lf 7896071250339426730030) (lf 12953329821) (lf 12953329821)) (node (lf 14027448465) (lf 990866690986311688) (lf 14027448465) (lf 14027448465)) (lf 16846250171) (lf 963877535123947578))) (node (node (node (lf 13355835527) (lf 9150449830861283524624) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 1004393985495842824) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 990873288056373268) (lf 138003542139083) (lf 138003542139083)) (lf 3326229)) (node (node (lf 1204243) (lf 1080966172666970136) (lf 1204243) (lf 1204243)) (node (lf 35738222026805) (lf 105014500917286) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642281) (lf 111055640952880) (lf 66528037642281) (lf 66528037642281)) (lf 3490139)) (node (node (lf 51129237020685) (lf 9150539909450900865052) (lf 51129237020685) (lf 51129237020685)) (node (lf 6107553867) (lf 122608834625596) (lf 6107553867) (lf 6107553867)) (node (lf 112434528969722038816768052) (lf 990906273405468732) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107214597963800)) (node (node (lf 127005875314855) (lf 954863182198259764) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 990866690986606600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1056891) (lf 1117009268907638868))) (node (node (node (lf 11342520453) (lf 9298275985030361579536) (lf 11342520453) (lf 11342520453)) (node (lf 135802102669491) (lf 1004418174752014344) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 990873288056471572) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 1220629) (lf 1080980466318344216) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 105014501376038) (lf 1564859) (lf 1564859)) (node (lf 2072817) (lf 990906273405468720) (lf 2072817) (lf 2072817)) (lf 3211625)) (node (node (lf 120957017759892) (lf 1080956277062271016) (lf 120957017759892) (lf 120957017759892)) (node (lf 5436383245) (lf 1004413780866187334) (lf 5436383245) (lf 5436383245)) (lf 16712130775) (lf 878307490923020316)) (node (node (lf 10920724719606218145800) (lf 1117024657037197364) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7852433477) (lf 828743699054886924) (lf 7852433477) (lf 7852433477)) (lf 2023647) (lf 864770297587499024)))) (node (node (node (node (lf 1138821) (lf 756683905725431824) (lf 1138821) (lf 1138821)) (node (lf 26941189333009) (lf 9150512907644345892928) (lf 26941189333009) (lf 26941189333009)) (node (lf 1098995421161226388) (lf 108856349261836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249018097)) (node (node (lf 5301985295) (lf 1080956277062172696) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542185) (lf 122609103093772) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585337443753263136) (lf 828753594928267302) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3547567)) (node (node (lf 14429642899) (lf 7084333436405832597532) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 122610311200816) (lf 1630403) (lf 1630403)) (node (lf 13577312605488242360368) (lf 945857082320977976) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3416479)) (node (node (lf 8191210140627507527822) (lf 837765192095268910) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 1004423677276291154) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056315) (lf 136347495456820))) (node (node (node (lf 10000343173) (lf 963849490866274320) (lf 10000343173) (lf 10000343173)) (node (lf 133602945163411) (lf 9150548947436481200212) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120885273) (lf 747678906030800916) (lf 8120885273) (lf 8120885273)) (lf 3260681)) (node (node (lf 44533509398541) (lf 116553870114840) (lf 44533509398541) (lf 44533509398541)) (node (lf 136351858475176) (lf 1004413777510744084) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564549) (lf 97860561813552) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 12550643867) (lf 9150422815860589019164) (lf 12550643867) (lf 12550643867)) (node (lf 15503777927) (lf 1004410481391730744) (lf 15503777927) (lf 15503777927)) (node (lf 16577880275) (lf 909834881834975292) (lf 16577880275) (lf 16577880275)) (lf 954870333050617872)) (node (node (lf 352291) (lf 9150512897748741242926) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 8117233999950018412552) (lf 63228026216531) (lf 63228026216531)) (lf 68727329235005) (lf 927848738507571264))) (node (node (node (lf 1122313) (lf 9150512881256066826256) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136882) (lf 1004400582565707784) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8191345281055680184474) (lf 7674647256766074994708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440925)) (node (node (lf 5570207763) (lf 954868679756480536) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860085) (lf 860288695038050342) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196222757368004648) (lf 6979813424) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440993)) (node (node (lf 85837127537679366701088780) (lf 9298122869240100470812) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129207314768011) (lf 122610311200828) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104933028053) (lf 1098999263142838332) (lf 139104933028053) (lf 139104933028053)) (lf 107215269134360)) (node (node (lf 1035923583082487942) (lf 1116994970222805044) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5704933445) (lf 8117396129536604045320) (lf 5704933445) (lf 5704933445)) (lf 974959) (lf 1080983770423492698))) (node (node (node (lf 5033271307) (lf 819740897712504856) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 122604674154504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 8117450179329202356244) (lf 6241820701) (lf 6241820701)) (lf 3162419)) (node (node (lf 46732801187861) (lf 1080981565829988376) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222010417) (lf 105015708942378) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584210991) (lf 134148204068912) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 221199) (lf 9150404808059149271080) (lf 221199) (lf 221199)) (node (lf 1495245659191197708) (lf 108864469794886) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 16577781975) (lf 1080971123422527516)) (node (node (lf 101716168335497) (lf 9150449851752004452406) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995510293) (lf 101158828245004) (lf 51132995510293) (lf 51132995510293)) (lf 1827007) (lf 981863889643962384)))) (node (node (node (node (lf 1204359) (lf 783705503489703952) (lf 1204359) (lf 1204359)) (node (lf 62125695688721) (lf 9298113881832055013440) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151175) (lf 6979813388) (lf 5839151175) (lf 5839151175)) (lf 3162371)) (node (node (lf 13892722831) (lf 864786790262095896) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 14966128652) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 891803990382575654) (lf 942183) (lf 942183)) (lf 3293509)) (node (node (lf 963870385950048390) (lf 9297942725255005323292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940565910645915652) (lf 860288695843356722) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194321) (lf 7453367412465659838520) (lf 16175194321) (lf 16175194321)) (lf 3383707)) (node (node (lf 270365) (lf 1116988373152989230) (lf 270365) (lf 270365)) (node (lf 7583965263) (lf 120959097700444) (lf 7583965263) (lf 7583965263)) (lf 8255135803) (lf 878307492667850806))) (node (node (node (lf 13221666949) (lf 1134986279256490000) (lf 13221666949) (lf 13221666949)) (node (lf 133053390676114) (lf 9298276023513268551766) (lf 133053390676114) (lf 133053390676114)) (node (lf 1549304248285167640) (lf 801722100888240148) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3195149)) (node (node (lf 82209907429036952849072136) (lf 138546787024920) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33539064487963) (lf 1004418175557320724) (lf 33539064487963) (lf 33539064487963)) (node (lf 7449927751) (lf 909828284765110320) (lf 7449927751) (lf 7449927751)) (lf 3195219)) (node (node (lf 12550627467) (lf 7896071240443822080028) (lf 12550627467) (lf 12550627467)) (node (lf 14027382921) (lf 936853738202202168) (lf 14027382921) (lf 14027382921)) (node (lf 16309182643) (lf 107759119401020) (lf 16309182643) (lf 16309182643)) (lf 1116999919636250640)) (node (node (lf 1368103) (lf 8855401021365870575662) (lf 1368103) (lf 1368103)) (node (lf 133605092925651) (lf 747672308961034248) (lf 133605092925651) (lf 133605092925651)) (lf 14020102025499227422780) (lf 1080971125838446656))) (node (node (node (lf 9740061028098481635332) (lf 8855401004873196158992) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339772796967) (lf 122604673794056) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 7674674278363839266836) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 12013707411) (lf 1116998268757737496) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311901) (lf 882810541465698342) (lf 68723839311901) (lf 68723839311901)) (node (lf 1958123) (lf 990899676335603760) (lf 1958123) (lf 1958123)) (lf 3539297)) (node (node (lf 85837127663781805736230924) (lf 783718697629237288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173196812426) (lf 1004411581708681284) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138555110105300) (lf 9002956971651933814852) (lf 138555110105300) (lf 138555110105300)) (lf 117653515821080)) (node (node (lf 31339370061863) (lf 1116998268757737524) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045651) (lf 909801896486076424) (lf 64327672045651) (lf 64327672045651)) (lf 2105583) (lf 1135039060579942512))) (node (node (node (lf 111061010333835) (lf 963856087935844376) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653868811560468630) (lf 105014500835340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 8117504222524730900500) (lf 121510733455517) (lf 121510733455517)) (lf 3424565)) (node (node (lf 83418980840616371656237060) (lf 1135026961187029016) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 141300197695649) (lf 122608700391466) (lf 141300197695649) (lf 141300197695649)) (node (lf 16175194343) (lf 882803388063383602) (lf 16175194343) (lf 16175194343)) (lf 3506545)) (node (node (lf 1319055) (lf 9297996775047603634216) (lf 1319055) (lf 1319055)) (node (lf 12322920481182758551622) (lf 1004417079669555274) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2039929) (lf 927848736896958504)) (node (node (lf 10994520702000933650442) (lf 7822284280641524072506) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134705007206611) (lf 114354578391052) (lf 134705007206611) (lf 134705007206611)) (lf 8658067569) (lf 6198808649475800924176)))) (node (node (node (node (lf 873778601320824964) (lf 8855220860888101011472) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 62126769446929) (lf 9298122889031309770816) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951430) (lf 936859778536783884) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 13892706439) (lf 981880382318559256) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 1004393986301149204) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 4026925098) (lf 1990887) (lf 1990887)) (lf 3260743)) (node (node (lf 3825410057) (lf 954848888547082268) (lf 3825410057) (lf 3825410057)) (node (lf 12027736550504854511682) (lf 1004410480989077554) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 8117477220718175928376) (lf 7852679251) (lf 7852679251)) (lf 107215269134371)) (node (node (lf 4362346513) (lf 7084387489496965791790) (lf 4362346513) (lf 4362346513)) (node (lf 663569) (lf 666607512983797768) (lf 663569) (lf 663569)) (lf 16980598971) (lf 1116999922186387510))) (node (node (node (lf 4764803079) (lf 9297996761853464100880) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 122604673400840) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765696388745191309338) (lf 891794094777827348) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3490065)) (node (node (lf 114358941237384) (lf 1116992771199516696) (lf 114358941237384) (lf 114358941237384)) (node (lf 104466155454618) (lf 122605479460884) (lf 104466155454618) (lf 104466155454618)) (node (lf 16577781959) (lf 101162049536048) (lf 16577781959) (lf 16577781959)) (lf 3277145)) (node (node (lf 15944730714125) (lf 7896134290838605381660) (lf 15944730714125) (lf 15944730714125)) (node (lf 13289160840) (lf 1098983324787834936) (lf 13289160840) (lf 13289160840)) (node (lf 68727597867061) (lf 945866977925742652) (lf 68727597867061) (lf 68727597867061)) (lf 107214061027352)) (node (node (lf 100617059377319) (lf 9150666020136072118318) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361377491) (lf 882780298319101960) (lf 133605361377491) (lf 133605361377491)) (lf 17249050869) (lf 1080977173353726030))) (node (node (node (lf 9731907719) (lf 9150566924451595370512) (lf 9731907719) (lf 9731907719)) (node (lf 93696104730989123407757334) (lf 1004411577682149384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 891794094777925652) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 12013756563) (lf 1117005965339246616) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 1004417077253636134) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 990902974870536240) (lf 16846250187) (lf 16846250187)) (lf 3260771)) (node (node (lf 990879889489084564) (lf 9150368779262130241576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6241738821) (lf 107764958167108) (lf 6241738821) (lf 6241738821)) (node (lf 7986798647) (lf 8117513259410799607882) (lf 7986798647) (lf 7986798647)) (lf 138551552344088)) (node (node (lf 57727112241161) (lf 1117009263874179124) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158293) (lf 1098953083654209544) (lf 64327135158293) (lf 64327135158293)) (lf 2056431) (lf 783705503086870544))) (node (node (node (lf 9887580933094851559428) (lf 1134992876326060056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772813337) (lf 122607492284428) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510666338460) (lf 990873288862040084) (lf 121510666338460) (lf 121510666338460)) (lf 3506487)) (node (node (lf 116558702747794) (lf 756690502795198492) (lf 116558702747794) (lf 116558702747794)) (node (lf 140750441922720) (lf 107764957872176) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040943791) (lf 945853783786094642) (lf 16040943791) (lf 16040943791)) (lf 3277173)) (node (node (lf 1269903) (lf 8855301938875533361192) (lf 1269903) (lf 1269903)) (node (lf 114912858300615) (lf 122609103339594) (lf 114912858300615) (lf 114912858300615)) (lf 8121032761) (lf 107214597963828)) (node (node (lf 1433647) (lf 9150449853951027707962) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 97860561813516) (lf 134704470319253) (lf 134704470319253)) (lf 1056889) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 548869) (lf 9150287701274697891856) (lf 548869) (lf 548869)) (node (lf 130854635823246) (lf 9298122885732774887482) (lf 130854635823246) (lf 130854635823246)) (node (lf 1098999269653364932) (lf 990893079265738764) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249050873)) (node (node (lf 5301739535) (lf 864783491727163416) (lf 5301739535) (lf 5301739535)) (node (lf 31339772715033) (lf 122608700391436) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 882796790993518630) (lf 1827023) (lf 1827023)) (lf 3440961)) (node (node (lf 5838675991) (lf 9297915703657241051164) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 114362027737136) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 882806686598266936) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 1826967) (lf 9298122875837170237480) (lf 1826967) (lf 1826967)) (node (lf 8191291231262545068174) (lf 114362027933776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905708437688) (lf 119859854393396))) (node (node (node (lf 1409392645) (lf 864770297587728400) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 9150548944137946316878) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 712789) (lf 120953259130892) (lf 712789) (lf 712789)) (lf 3178761)) (node (node (lf 26939175854089) (lf 102258474123288) (lf 26939175854089) (lf 26939175854089)) (node (lf 136902151184553) (lf 1004410478975811604) (lf 136902151184553) (lf 136902151184553)) (node (lf 133056612319426) (lf 120952453562410) (lf 133056612319426) (lf 133056612319426)) (lf 3457357)) (node (node (lf 6107389979) (lf 9150404801462079504412) (lf 6107389979) (lf 6107389979)) (node (lf 13893165191) (lf 105015708975160) (lf 13893165191) (lf 13893165191)) (node (lf 16846332147) (lf 9002947957855609290808) (lf 16846332147) (lf 16846332147)) (lf 878304191582781456)) (node (node (lf 12953329809) (lf 8855301942174068244526) (lf 12953329809) (lf 12953329809)) (node (lf 16174948497) (lf 666607514862911496) (lf 16174948497) (lf 16174948497)) (lf 16846119099) (lf 981891933633462330))) (node (node (node (lf 13355901063) (lf 9298023783451228373008) (lf 13355901063) (lf 13355901063)) (node (lf 64325524332597) (lf 122604673646600) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 1098959680723877908) (lf 138003542139035) (lf 138003542139035)) (lf 3424537)) (node (node (lf 1543675923) (lf 1116994970222805016) (lf 1543675923) (lf 1543675923)) (node (lf 35738222026781) (lf 122606686961702) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860044900) (lf 114354578489392) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3318163)) (node (node (lf 51131384569877) (lf 9298113862040845713436) (lf 51131384569877) (lf 51131384569877)) (node (lf 5302214667) (lf 122609103093820) (lf 5302214667) (lf 5302214667)) (node (lf 139104933028083) (lf 1098992666072973372) (lf 139104933028083) (lf 139104933028083)) (lf 102259078152216)) (node (node (lf 127004935774343) (lf 1116992771199516724) (lf 127004935774343) (lf 127004935774343)) (node (lf 8929206032956583854226) (lf 801715504489578504) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1056879) (lf 981902379597906006))) (node (node (node (lf 11342585993) (lf 756690501989793816) (lf 11342585993) (lf 11342585993)) (node (lf 101717107859607) (lf 990896930509520904) (lf 101717107859607) (lf 101717107859607)) (node (lf 1024093) (lf 81370840268820) (lf 1024093) (lf 1024093)) (lf 3244331)) (node (node (lf 29139004497941) (lf 1117009263874179096) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564855) (lf 122606687420454) (lf 1564855) (lf 1564855)) (node (lf 16913400042) (lf 114356189265968) (lf 16913400042) (lf 16913400042)) (lf 3260777)) (node (node (lf 270363) (lf 1116985074618105896) (lf 270363) (lf 270363)) (node (lf 6241787917) (lf 1004418178912763974) (lf 6241787917) (lf 6241787917)) (lf 16712130743) (lf 927848736091652124)) (node (node (lf 10920940896786848227366) (lf 1135039055815114804) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5704818709) (lf 81367887151116) (lf 5704818709) (lf 5704818709)) (lf 2023615) (lf 927820693310210064)))) (node (node (node (node (lf 1204357) (lf 7084306408210998558736) (lf 1204357) (lf 1204357)) (node (lf 62125695688745) (lf 9298086860234290741312) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002017000365523092) (lf 114354578489356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018049)) (node (node (lf 9731956875) (lf 1116985074618007576) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542169) (lf 122609505796108) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 7674674288259443916838) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 12282159239) (lf 7600842270470639566876) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 12818645040) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323012656) (lf 990893079265771576) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506557)) (node (node (lf 1318945) (lf 864786790262145070) (lf 1318945) (lf 1318945)) (node (lf 1712209) (lf 115461539561554) (lf 1712209) (lf 1712209)) (lf 8389615707) (lf 136352529055796))) (node (node (node (lf 1122437) (lf 981863889644191760) (lf 1122437) (lf 1122437)) (node (lf 102266796662930) (lf 9298276022413756923988) (lf 102266796662930) (lf 102266796662930)) (node (lf 991317) (lf 9002758786880050085908) (lf 991317) (lf 991317)) (lf 3293449)) (node (node (lf 44533509398537) (lf 117653515960344) (lf 44533509398537) (lf 44533509398537)) (node (lf 1116998273120780456) (lf 936853735786283028) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892455) (lf 936846584397054000) (lf 1892455) (lf 1892455)) (lf 3490127)) (node (node (lf 14698127515) (lf 9297996768450533867548) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 891817741928415288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880243) (lf 936856480001851452) (lf 16577880243) (lf 16577880243)) (lf 963877532305375248)) (node (node (lf 417827) (lf 9298086850338686091310) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 9002677715489687502856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 14020102025499227619420) (lf 954870336271843392))) (node (node (node (lf 22541666230281) (lf 9298086833846011674640) (lf 22541666230281) (lf 22541666230281)) (node (lf 93091568025198314593337364) (lf 860288693024784392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 8117369114535909539860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 5570453523) (lf 963875879145439256) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 1004403883113906214) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044840) (lf 134148203708464) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 9150566931048665137180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212802) (lf 12818645052) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138555110105330) (lf 134148204068924) (lf 138555110105330) (lf 138555110105330)) (lf 113262784528408)) (node (node (lf 1035927981128999046) (lf 1135009369000722484) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7852433491) (lf 828737105206640648) (lf 7852433491) (lf 7852433491)) (lf 14093889000144529899582) (lf 1117012567442522202))) (node (node (node (lf 5033517067) (lf 864776894657298456) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925158) (lf 1098983321566609416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 9002893894868871446548) (lf 68725718556701) (lf 68725718556701)) (lf 3227955)) (node (node (lf 83418980732527781374738436) (lf 1117010363385823256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96718788228421268288241696) (lf 12818284586) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960527) (lf 828760191998033970) (lf 7449960527) (lf 7449960527)) (lf 3375473)) (node (node (lf 10551816850932691550222) (lf 7084387486198430908456) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1495245659191148556) (lf 1098987173548294214) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 16577781943) (lf 1116999920441557020)) (node (node (lf 12416524425) (lf 9150539923744552026166) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045589) (lf 4026925068) (lf 64327672045589) (lf 64327672045589)) (lf 9445859000902036996286) (lf 1080943082922508304)))) (node (node (node (node (lf 1597575) (lf 7084333429808762830864) (lf 1597575) (lf 1597575)) (node (lf 35737416572945) (lf 8043744292016778559552) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839151127) (lf 134148203708428) (lf 5839151127) (lf 5839151127)) (lf 3187075)) (node (node (lf 11745222795) (lf 927837185984806936) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119897) (lf 134153237331980) (lf 66524279119897) (lf 66524279119897)) (node (lf 843811) (lf 990883183661121574) (lf 843811) (lf 843811)) (lf 3342661)) (node (node (lf 31337759285257) (lf 819740897712701468) (lf 31337759285257) (lf 31337759285257)) (node (lf 14295801989) (lf 1004403883919212594) (lf 14295801989) (lf 14295801989)) (node (lf 17248952529) (lf 7674728341350577111096) (lf 17248952529) (lf 17248952529)) (lf 3408255)) (node (node (lf 2214797329) (lf 1135002771930906670) (lf 2214797329) (lf 2214797329)) (node (lf 5436465169) (lf 122610311299164) (lf 5436465169) (lf 5436465169)) (lf 16980599027) (lf 927848737836482614))) (node (node (node (lf 1613957) (lf 7084387473004291375120) (lf 1613957) (lf 1613957)) (node (lf 1089973376620322962) (lf 9298276025712291807322) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 828743699055116308) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 82209907429036952849055752) (lf 864791188308672536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94902964506261946789871642) (lf 990896931314827284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6912794663) (lf 936849882931986480) (lf 6912794663) (lf 6912794663)) (lf 3277139)) (node (node (lf 14698111115) (lf 8855301932278463594524) (lf 14698111115) (lf 14698111115)) (node (lf 14027366537) (lf 945860937456959544) (lf 14027366537) (lf 14027366537)) (node (lf 9224480056519836713138) (lf 1098986069003108412) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135014318145765392)) (node (node (lf 30239724216359) (lf 9150548926545760272430) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211795902611) (lf 801715503818473480) (lf 118211795902611) (lf 118211795902611)) (lf 14020102025498824769596) (lf 1116999922857476160))) (node (node (node (lf 9740061028098951421958) (lf 9150548910053085855760) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 93694038668630720082395158) (lf 882810539452432392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869909) (lf 7748461254658811691028) (lf 6241869909) (lf 6241869909)) (lf 3490079)) (node (node (lf 14161191059) (lf 1135012667535654936) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810909) (lf 1004410480183771174) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056427) (lf 107759119401008) (lf 2056427) (lf 2056427)) (lf 3162467)) (node (node (lf 121506572230805) (lf 6862972514117985091624) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436432453) (lf 1004413780731969604) (lf 5436432453) (lf 5436432453)) (node (lf 2023543) (lf 9003002007648207601732) (lf 2023543) (lf 2023543)) (lf 117660831105048)) (node (node (lf 26940786663433) (lf 1135012667535654964) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995624981) (lf 936823494652952584) (lf 51132995624981) (lf 51132995624981)) (lf 2105567) (lf 1135043458626453624))) (node (node (node (lf 1946263563) (lf 981870486713761816) (lf 1946263563) (lf 1946263563)) (node (lf 1515577) (lf 122606686879756) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 9002947938064399990804) (lf 139103053766813) (lf 139103053766813)) (lf 3359031)) (node (node (lf 117108525670547) (lf 1117024657037197336) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272032) (lf 134155384815658) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175194319) (lf 891810587452342322) (lf 16175194319) (lf 16175194319)) (lf 3539313)) (node (node (lf 1564833) (lf 7600923341861002149928) (lf 1564833) (lf 1564833)) (node (lf 12322785372643846045710) (lf 945866985240674378) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 8121131113) (lf 878307492130979886)) (node (node (lf 10994736881380318601250) (lf 7896071256936496496698) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510330785941) (lf 120952453464076) (lf 121510330785941) (lf 121510330785941)) (lf 1056893) (lf 6420169578360718196752)))) (node (node (node (node (lf 1089541) (lf 9150368766067990708240) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 9150566950839874437184) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 990902974870536204) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 13892968591) (lf 1080959575597105176) (lf 13892968591) (lf 13892968591)) (node (lf 66524279021593) (lf 860285395295158292) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 114354578391082) (lf 1892547) (lf 1892547)) (lf 3293511)) (node (node (lf 84626873552489231146975240) (lf 1080949679992504348) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12027736546106338197510) (lf 1004411580500721714) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679219) (lf 909828286778523704) (lf 7852679219) (lf 7852679219)) (lf 107212047581200)) (node (node (lf 270353) (lf 8855274920576303972398) (lf 270353) (lf 270353)) (node (lf 7583965201) (lf 828737101985054728) (lf 7583965201) (lf 7583965201)) (lf 16846315739) (lf 1135014320695902262))) (node (node (node (lf 4765048839) (lf 7822284257551779889168) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834773) (lf 860268901815189512) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 909808493555744788) (lf 121510733439179) (lf 121510733439179)) (lf 3195157)) (node (node (lf 114359947894926) (lf 864793387331960856) (lf 114359947894926) (lf 114359947894926)) (node (lf 137451705688242) (lf 1098983322371915796) (lf 137451705688242) (lf 137451705688242)) (node (lf 16577781927) (lf 1098979471933243440) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 33537051025421) (lf 9150512887853136592924) (lf 33537051025421) (lf 33537051025421)) (node (lf 13960265864) (lf 1099000916973879352) (lf 13960265864) (lf 13960265864)) (node (lf 66528305913909) (lf 990902974870536252) (lf 66528305913909) (lf 66528305913909)) (lf 13086654488)) (node (node (lf 96218610196615) (lf 9298239972726016966702) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092909203) (lf 891787497708060680) (lf 133605092909203) (lf 133605092909203)) (lf 17249050845) (lf 1117005970372755534))) (node (node (node (lf 11342520455) (lf 9298140877041540218896) (lf 11342520455) (lf 11342520455)) (node (lf 93696104730988573316399126) (lf 909832137216704520) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 909808493555843092) (lf 68725718605853) (lf 68725718605853)) (lf 3309863)) (node (node (lf 14161240211) (lf 1135020364117164056) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 1004418176765280294) (lf 516151) (lf 516151)) (node (lf 16980517099) (lf 111057654333488) (lf 16980517099) (lf 16980517099)) (lf 3309923)) (node (node (lf 990879889489084564) (lf 819747494782468136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730061) (lf 122608700686404) (lf 5033730061) (lf 5033730061)) (node (lf 7986667575) (lf 1098992666073170000) (lf 7986667575) (lf 7986667575)) (lf 878294296783290396)) (node (node (lf 31339370061833) (lf 1135023662652096564) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241820741) (lf 8117504215927661133832) (lf 6241820741) (lf 6241820741)) (lf 2056415) (lf 79168327057424))) (node (node (node (lf 1171471) (lf 783718697226534936) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 122607894986764) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297944732) (lf 9003001981259928535060) (lf 138553297944732) (lf 138553297944732)) (lf 3359035)) (node (node (lf 116558232961156) (lf 6862945485923151052828) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231119008) (lf 122608700391472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911055) (lf 990889780730888242) (lf 16040911055) (lf 16040911055)) (lf 3309941)) (node (node (lf 1564827) (lf 9150449844055423057960) (lf 1564827) (lf 1564827)) (node (lf 131405666967755) (lf 1099000918181838922) (lf 131405666967755) (lf 131405666967755)) (lf 136905775554745) (lf 107214866432052)) (node (node (lf 26941189349415) (lf 9298023806540972556346) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206597) (lf 101159096745996) (lf 134705007206597) (lf 134705007206597)) (lf 8658034753) (lf 7600761199080276983824))))))
set_option maxRecDepth 524288 in
private def p22559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6215bc2dd056d0ae616e82b89c63120c718459d85ca1672080c483020101a60f5806885f70b8c17d4e1986163862706c2e51c1938561888e149bbf067c6ef4db98c0a36e2037c4d300dd37960d38de49bab14d46ea4629860a18a26e0c4831b811bee17486fa9b470b946d14d8b88ee362a102c2e904090e36243838c8897120c225431986160c621a8c30f06a10d3e187834e870f121c1c34385890e0e121c5c487071509be173826e84e70b9c139427585ce09d21e0c311078135f617282be857b0b9415e43c986220f221e1c311078510962428424884712142114421890a1082136c2e704d909c61738270812f025c6be432f861a0cba1a9c30f06a50d561878354878f0c441e3441d890a107220fc485083d0be617182f885ef0b8c17b44538906114a227c483089d1136241844c88a3120c2284d73861e35ca716c30d1c5938461888e109c8f06946f14da7890a369a6d5c2e71b55365601a8d948c8f1c0c3234e459b0e0cf2721c9dd086222ca720c49d0a9d198638186608cf71c0c33d4e3f825a056a71ec1c91c77002c0d94e398a8a0c5434a86fe9c6f032c70b4e3588562782719c1a505f9190e32186fe89bf137c2534e31826e0402717c04100920cf2716c04909820cba04dc09b012e007218ac303062931166228ccb02862fda715c1351ad5354e1e783e907ca31aa1eec3dd1aa538a60ca86d5029e194634686508b3b167415f4e2789ea13cc2534bad975a389c44382851105389e14e828b12d52eb614f8289053622da5cece27175a051c0a48b9c975b2eb40a18ba49c4f2eac5d0814517b1389663783d11aa9358663f8d5707b6358270bc303005603c46f5831493db27b470b4e2386220c2c2064e218256056a70fc4850ada0ca42114e1d95822e4c1ed8b629c3701ec3f842c185ca0b02034c02f008201a2334c6830cd127b64f68299050625b24f6c97f050e27b270cc0370631385e45e888f0502235270ac0d7078d384e02081ce9c23120c24283c0897f12fc25d85ee844f06bc1134e0f842a26a2706c59d05810bee30582fa878b0c441e24e0b896200f426680550d331ba4317c6c70c5d19ae34c866a8403021410042c385ca0b0a704c2e50b3a0b0a703c5f30a7a16ca702c1a3017d082617482089c070b8c0d282f69c0312ac26641f5835a01ac0fa4dff840a37f628084fd094d10d620a843483f706b403581fa9bf712ac18a4df983d209c40e84b9f973e2ee40558bec973f02b40578b9e9bef30dc08c8bb89beb35ec6fa8df713860a744e34df785060a2c4ea4df59af622cc4528285115137ce01980fa9be3176c2e885889bdf0b94293852b057d01be0d6806f03f51a5636386949bdb00dc0d946438d8e190a6f5c6970c8b1a0c3224de9893612742d44d878982361a6f3c0ed029d189627686249bcb024c05f4de38c160bf26f0c5f905dd377e30083a1091937760d382fc9bb7165c30385ee9bb30c342438485065d19b608c83e901e107e603781f881871c1433640bd818605d405e4dd7806606ca40bc20f0432205a6eac0e10791096e16f825a9ba7162c3484db985b636e2022c30d008a027c1974dd1803a363411682709b9f1214088801d025206326e6c7150cd50536246814d1b971b2c2ccc70d0c95165e2cc8597094d372626e834f0b3e129a17fc2e305fd371e092843c9b8b13b410785109b8713b40db82008713121c04f83889b83167c1dc844e9b7f06846dc8dbd891a1a24368c6d30da136ee0d380c09b7306841794db785ca169427985ee9b6b120c17285a70bdd36ce29a80e1046536c60498daf834e02e20b2c525094e158c2a8416382c605c40b24dad84860fc406580f28c5312dc01f83208b171c1c31445878b16174c2c34dab8ae2044c1384da98a66169c11a4da78ae2044c21046418dda19026d2c17502e608242f182728df713e410441018b36113a07ec101001e03f2310cda101f5186e25486290c5e186c31086fb0dd2151424a84cc9b47169415f4d9d800a000c6ce4da181a603440c643898a060e226cfc2e90a060822103c2e9040d367628f82268ddf121c1c4469f8d8e1a7a34cc7150ddd185e30b86988d4f1bcc3534d9586163652331c7050cc5366e34f84cd0c421ba235bc6e30df2365a30ec61d0d6d3666258831e8dcb186c3724d97899a12542a1469b8c361a6a32ec7070cb93656202831884070ba4101465b8e0a196a337c66f0ccf1c043334d93896613326c8c19b073a013c24680b71b1f1b3c31dc6f30c750446086811100393636087810b00390bf617182fc9b17166c097844e9b13021410880b49b0f01240e742f185b60bc26c2c4ed1b070e6c6c0c601033e35fe24686258d9e1894378850e80c30354119405b80b6018400e4d7d8bb217541034d7b9af635f414b827f116d35f66bd89ed04fa23526bdc29104f20a3c45e4d79886210bc21388ee979b301c0548bcc9aef03546bac52b046534760b9817b02c1345668a8d1b06be347268ac36106d234526b9c12b025e0d526b8cd711ae633c41208d269ae7091c11c8d049ae333ec685823d1a8d35be0ba817d02c135b613082aa9ad717642e882c28ef317642e8812d05811c8e39187b50e5208543bb47238e461de410887329ad3035400e84a504691c8e109821d0e45359e109821d103d35962eb85d10272113a6b1c1a105dd) (ReplayFast.packedGroup 6 0x1e2a26fc45508b2137a3c6c0810c7a24843008e4713d2119c24686cf0de2143c275878b874a276231ec60108d2123436786f1034e0bf42ea850f09d613b44ec8995012a081a2aec1ed04110ad614c88b2844b069c6f140b78d821aaa041c12d1c1102060408e85016e020473189d50c0a20cc0cf863d042226546e6848d0d961bf46e68e6313aa1e3c04b80831399025e66881751d15020e3028591059216d2040c63d1066067c05b878f0f1a1e2c4f2821d0c02086c10a89d512ce265417181a51c06391c17e8277054227a42ea8e7b012e271c45989cd05be04142c883a908ce027c6ef8dc904121b3436486cb0d9e06d40df867b0dfa1bc412e82570b5e17342af855d056a089428589e10c4612a42668dcf01060204371801f0c292fce5fb8bf106ba2fca745c12d057a33440ad80d50066026a6e6c4671d0918f631e8e85016e20cc31e8e6313aa18140cf8467091a0b6c367863b1b9a37fa744c5690bdd3a1e1a28e8389e20de273fc5a1058214be29785ee9cc7069471ac61105f9337608b88b28c7b20cc0cf863d19ab37441d441e5813e140c10481b50c02119c2c88ddf1b921b3436782c90cc219ec37889d50a1e380c2e6827719aa259c459804f03c9335613b81b5037a271c459810504b933460968e768c7b18f44ca46f78dee0da41b08cd08def33541af8cdc8b4b1694161463d93ca20cc05b80b59b4a275430084ed010a143c37a86f70c7a1a2c05a8db91b9b04744594da59c8e27a40d286011b2218946ef4d9188aa116c26fcda502c102de4908469106601ec0c884df12ce39fc05b89d5042e1814741848d09f21b3c4ca863b1c6902de73f84df12ce2484234883300f6064430882fd05f205c40b9817511660ab405b8de11329358e4e68e85032239f431cc2cf1cc502de027820d1b2202dc2e385f70c7227a46e68201036a10c42158e0913ba358c4f044df924211a4419807b032239fc26f89d50c0a123474286cb0b32064416a8e6302a22734090812513c6169c1614e838322181424686cf0c7638d44ca80b300fe081a71ac085042202ca26fc92110661e3c171861105fa0be4459817502f209dc15089c71d06265427c86fb036a070474389e909be165c2f785691c693a1e082846900f606442fb8e7d0d9a1b2c33d86a50dfa0e8c12e836d13b2155c2e483450bde16d44f185a7059e2732741c61111660be415082fd02e23a0c742c4e513d13a0e04289c7020a0b7c0c88e7d0d921aa431183a3024a048c4ec89e3139a13c41bc85a7068639d2740cdb308a539fe490883313ca0ea42348ddf0d9e1bc431d860100f639fc10a89951ba3027c6e84e7f832202cc287807f010a13a410389949cfb11ac2fb848c9cf717442ea82c302fa081a73cc6cf0de218ec3648dcd043602142768dc50402077405a4e77840e17741614e7588a639ce6d982c09ce3184428c4e6f8b6a1a1637e86849b9318046e48dde9cdb16541a2843c9cd7024c6fa81bd040539a6046837a9ccf169c2294e6588a611441d984809ca339441024e63824611ac0ca86cb0b3201ec0a84e51837a37d2178c211010a0bc472880b29cc3389c28c47118b6a194632887109cbf019c05e4e5d8126381272ac38f0722276427b809507160c8c72a4e5b808207326c2cd8513b139666e4848c9caf275472b89669c9b06547264e5791660ac414c8cb68a27178c211450d8a26171c2864e5593c210ac4594e53833622ca728c63d0d11393e0498206805f00bc0d94e4d9bbe372c0a84e4b82a2372c2464e398d161bda712c6150d1d37fe36280b5132a01fc04382070a0627626fdc6d10de937e60498de189f2081a6e8c503040d37262da8dc38dfa1b2a6dfc6950cad36b633486589b4b04bc4f14d9982de1b826cbc4ad1c71362619184229b0b13dc28c4d638ae2369c1da827501c208d25d6c4f9040927b607085350469205e6fc81cc8e370b9c6e847198952365a38bc4591b091c561748dfe829b06540a646b789521ada389cd531c4919b6011866c8e1b083c6e142db85b636fa385c0251bf508061708200857f0ba415f4707975a27b2382c21b102d1c0e16d8de083f3134c0fc470182ee3692379c3051b311b4e1878dc88d8f00ac6d642f385b60bca0fbc1ad03ed1b160ce8d88863b0c1418e4321860a0c8212ec2df04b906ee0d581ba837306ac0dc425f85be097a12cc2df04b1095e16f8256845306bc114468d85b6358a177c2db05dd0ec618483b0863f0c1418f43af86120eba32ac68d0ca91a2e346868a82df1b4c0b7464f8da6193a357c6d30d5d1a0e36986c48c7b1b4c31e40098d060022318c6830c61187e363861e8de31bcc37846ad8de61ab233ac7030ce91bf6386870a8d831c3436046a58e1a1a92339c70d0ce51b7638a86dc8c471c5431146bf8e2a1afa354c7150d5119fe38a867e8cef1c5433b46ed8dda1bf235ec6ed0d7918de38086368d771c1c35d46d78e0a1b5a30ac7050c291ace38286b28b9f1c5c2e746e18e36173a36fc7190b9d1b7638985ce89331b7424c46db8db6126236cc6d909311b5e36b84988cb31b8424c46578dbe12620b7c65702dd195632c816e8ca719540b746238ca605ba004c6230011187e30f80088c33186400446158c2a0022325c195091a1b2c386864b0246053c38585910b661b2438a867f04860ae2724c0350802)) (q (ReplayFast.packedGroup 6 0x11e423a89ff13f217dc2c78477031e068c41b447788f227fc23a89f90b1e17dc20184550a7222fc0cd8477106f20dc1ce8e9888ef163c2fb815b02fa11dc74cce8d1d2f1b2c37e85ae93cb116c2c785f7032a39f416b89e49d2b181c2a685849d27023c048801c9d23048c2c882b89d1f15bc13a4e8d8bee116c2464d5b88b20d141c88d5a9d0b157c084825c9cff069c6e1c2a71cfd1c4647c8711118d16de6e185b69cff183c17f4711859e1c4273dc111084539de089842490fb116c43e4e73859e2782094c58f13c1037e094815a81b7037c06d818c9cd70eec23f4e59885221d272bc46708d211644a84e5587661072729c46708d221f2721c46708d211844a34e0d83320b4c2fc828f05dd38161ce839110990e2604e84f7071137fe2e885189b9f21141cb8a0c9b9b21941cb8a2a938f04244e340c180ce03026ddc39d073621826d2c12d1c19194e29585508167363c059463d8212157c0b7867d04b5052e2e8863c814f0ecc21040a582460b740c880a70296029405486530c8e047a053c64d0c92191c31180a7023d06ee01d81ba939b140c4e64d91829e05ac08f4d85832a0e6c73e4d6b842a143a419c833029d359611a8da90a6a113a136c10b04d9358e1bc8cdd8d5a1b3a5d1cccf182e02a45ee4625842a1892504c0d5045d27a6089842293cb370c2d949e3810e02144d649e18bee39624eec09b04112766188830f089927562158a30939b027c10449c78abe096a4cac01501f51ac632a86b092cf16442c78a088f1f0a8417f85d30baa1e3a490c65102a120ce32786808e23048c2c8871102a1192e235864a8d4b06f410282030bc61a923c7c1bd04121a960c182728c7b04e47398d648b930ecc6d344df8dca1a4205dc1631ade058405d802d00ba372223bc38f1c0904fe1728e7e810311dc4f2813f1caa020223bc39b010104fe419839d0101025e06a80fe810304fc04b81a3010238140be815b0f1e024404780bd005a007407b8e42827f025c09f8477044a020405e84e513ca275410c821312ce265404985c888ef025c04080bd027e089472b8067012d04fe49089e909be06542388097010211dc16a82cf13aa27340d38ddd0f1a0bdc2ae85f10ba2279413b8995091a0b8410786c912ce0a844e388b3020a019c09f8dbb00fe188a23bc92113d211dc4ea85f9010211c46a28195091a11fc36586fd13aa17e42da858d0b2227342e6c139058511de23b84df832a025c0408cc705aa27543c6863d13c911de04b8081017a37943c6899513ca083c033896687130c9c1c5436f825a0b0a0f2c6c10d9502d63278688812f07944ea883306de02d410e89e50422265427289e90bf2067c3c78097139a0b242c88dcd1cb102d60408bf5198e27543c780b5132a025c4e682c913d213944f2838908aa118422c84df06d2058c4ee89e302e2334c1fd8100871302046728ddf08ee1b244f186bf0b2a049c736843d13b20d0c1c440b5833e02d44f284e50102067c05a89e513aa181466389e9059227342338ce5091a0b6c36486cf0d5218ec6ff86a5025a02045fa8d6b0b991a960408cdd1881173604280811c92334c1af8e831b090dbe0f289d5106624841b7821d13ca020427289e905aa01ec607436f9b9e20ca15ac4690919079641982b5034a398c4f28e471c0609dc0cf81e50436259c15089c711660b7c0828215132a27a40408d911bbe1b3436486cb0d9e191c35486a50c7617341b7836d06260d0c1c489d909d6021c1bd80b106360cee026833a8b9b02940548623023e0484072815a83cb069417e85f11cc627947238da5132a15744e689e91b22377c36786f10a1e13ac0f289d8856b20cc49082b513ca184417e88b302f205c417c819f17461b34364867b13c217344ca855d1ac5173635482770c220b8c1708085041a259c15089c7020a188c092812313c627342d382c1043e36cc12d84530aae17341a185ef06f213dc4ec4ba39cfa3a124f0c08113c10ad64198921056a373a2aece7b05fa05c40ba8e76856b086c4b382b5132a067c0408e53139a048c03d84691c9a377c16786c913d239ac305807f010e029c17c89d91746140c2ae4e539cf6394c745c17505f939ae16e8123059e188c4f4860b11660be408282a1138d394e73d82f903d2080a6e7c0811242278603d8bf4856b020410a8cc70c022fd431281491bbd020604083a705691e363088ddc8b9307ac10142b593ca020415a85c913aa08641098967132a024c3c689210f17068c3c5478d856a27942e489d50426265410c8967034218040408469091a1b543458e6b0f1a1a340b882c705aa273470489e88f1b024c3c5c0670171172672989e501020ad40d382fd0baa1724490878b0c0208944f48467091a1b2435481a7041e259c4598067017201fc6b7809513b23a1c4f1843108ea27722e4c081034e0bf42ea85c90f17393c4ca45c98c02020411289e908ce123436481a705fa174417b827705c2083c4b382a11166271c082813f0f16188a09fc9c70d961bf435286cd0cf60484092812313c62734160821f1b66096c22985c9068616d409f836c856b394c04089e513c224840d1878d13aa180426f82db1afe265473582b512cd3726094812b003935fe2768cd18c0235fa4f0c60108d2123436786f10c0202044f089951c9e13a428749e18c0213b4287478b811a) (q (ReplayFast.packedGroup 6 0xec23a0c4b1064210545c584290bd5050601e81d30bce2b140c2842305ce0b8c55d8ab30962105419086170dc605042be82ab15451cee2ec85e702791bce19083b10c7b187434e45e183f62b14544413d83d2162207ac0c11c32010456285e10bb205fc2f38d951c920fec2c1844f027a03d45b68b6f16d215dc56281e9165e04742f5c45911e5133e25484cd0dce1bb4233854281eb17640bf85e1089e179c2c18ac5030a108c2678b95171e105431e85d90bce160c17382e301e9133e01e85d90bce160c0e98ac5030a108c17382e3096217ac5c884150642185c37180f502830ba417184cf136e286c10981408bd712c42548577099a1b8c30b86f306420dc420a8a4316ee0d14157c42b11e504f62ec817f0bc2113c2f38583030a108c39d404183d6010203bc1fb0182386456285e10bd606240bf80771c920fec227813d066e2b2209ece1907f605fc2f08e49089e36542ec82e70bce0ba41718583027a07240e5801309360d5438382af16720d84599413d9b2a38641fd8e490bb2179c2c1817f0bc2113c5628185084604f439dca5b14d629bc5338a630aee1aee20a863d88b228c209ec1d302790b665978415166d05064778a1b14620474302845905b504f6562818902ee02e409e80a916022c3c5848b11007a12c420a84a90aee366c190413d8bb2179c2c18ac5030a108c17382e3019203d6155885a8193215c21587f080ef07ec0608e1903f62b1403b8abb155e2aa419b8a3f004203d4064811d154607a475740f583a637b2064c03d0962015431386170642105455983f9157e031e25485771c1501de0fd85eb0bb2179c17482e300ee010419b806703da14645838b87166a162408d857d11aa359c47b40778bce07ec562818508460b9c171807714b6031c08d8a4f0552046c0f48a4e818f29ac01385d90bce031c0a28a6707fe0fcc537858314c615dc20a88ee818f29ac0bb85d902fe179c0638a6307e60fe40ae8a6f0b062b32063c3cb02ee05fc20a80cd10ea03bc0ae863f07fe1aec5378577086901de0c280270bce07ec562842307960b942ec82e705c6046456881d30e8e00f402a86270c5a185c320874300ee031406480c7027a03d411781e90b1235ec58a413d8bb20b9c2f382e3028201ec09e873b05b209dc2c48df485b307ec16c863d04ae1bcc24b867c8e7706240bb82e701721f8231ec1e91675125e046816e827b06240bb82e901721f7203bc617060a009c16c82e705d20b8c07780f1028204f403b8615092e1cec3aa87410e960c7c04682790c791d0e01380550c5a1904065874300ee03ba3a3cac5031217640bb85e716da07a42c48b2f01722c042be80a90fe11d0e06581af05ca0b9c02a86270c5a185432087430e8e08840784ad185ce0ba471e4acd8aee21ea564c38b1706290c1b08b7294eb046402a49cf8a3e262a060ce19071e2b144e780c1148629d454dc5e102fe0fe41ff844e81832a6c24480c0958b0b9c1748ac3898201240e84a9b871e273c0c285e707fe0fcc2108e2d14eb0e3c2ec89cf0bce160c19f804100ce07b4702885b90b615f42bd8b9a90b72cec2bb8b3c81830e3c17380c11b0e010419f40c1871e06240bb80c1172a17641c789cf0bce216c53381ed0b122ce42be8e0490b72e540bf85e108a217641c785eb0a322c2c05785091096356c42d4a4385ce0ba41a783510936004c0e849cf8bd6062417382e907160c9419381d0931715dc1f485448cc70b94173863581c214d411b449189b2139a176c64301e107ee2ec82e70bce0b8c4c581fb158a0bb453a8021148607bc56685891af50bb624881fb131629d40108ad114860bb40f78acc89230b9417382e3139212447538a09159107ee0fd849089a3274c10889928923124453a8a9b05ca05dc0bf82e315a2056c0a1891905ca0b9c268449195360b941738ad109221346125823f15d22b24249c52b0461124653a8a9b15a2050c0bb817f02b60b8c48d8a9b02ee05fc1748ad10922056c48484e5158a084c48f4491828629d211cc2c7139d07ee0fd8ae905ce0b945048ac9131606240bb82e905c62b0c5688ac504820acc4e4898d05da0844566882503de02e20fdc1fb05ce0b945048ac913160b8c5618ad1158a29d4159806b15aa2b8420180fd027601f40548a4303de2b3411c82ed139107ee17382e514122b2431986350cc61b945688ac314ea0acc0fd84910926134453a898b03a62b5457084030b82155427385750a0e13245724ec3803203fa56ac3691b2a2b52760c2e71d7f0b8c15549238a5217042a949199236246416489229d7b160c2bb80809d7712c401e83209d7312c47004eb78a463ace06783b09d53035c07f498b9d660b9c17482e313153a9e56882b31585262e75389c312be3aa44c54eb385ce0b8c1548eb29d6b00c418c4eb39d4e0b8c5668eb19d620a0414388a89d63220414189629d5f0b9c756c2e305513aae2ec85e70b053a9e7538ac905ce0b8c6eb8a9b04760aa45664ea984162b12753c2e505ce08bc00781b280830b9c1748041039135ae2768d6a9d4b0b4c3814ea385ba164436e452f8a6614ba12cc55b044209fc12c4ea18b2216d274fc09b040d1c5e10a87169d3b01ec0c881509d07152c6fe4837811a3a0a23bc477125220dc74dc9fd086622fa74cc3a9068120de2a689ff05ae272223bc4550a72) (ReplayFast.packedGroup 6 0x171c28d86d895cb2d8c2bb84a9060e121424184871c5a2d5425882af08722d641888dd5153e2c742e3851b035e1b6636c86e5099a28c60e9802e855f121424182af1461088e3428b6307c201b418385e50bae160c242848714b200841118ad70dcf38b419e422396c615dc2548485090606ac25981dd0076133437186e90dce196c30a862f0dda1ad402a8a6d080e0c446ea8a9f163a146c1118544959b0da40014a27890a121c5758e2d16e1171e24284870692289c21585c6953f12142418a9e80072af43428b7b17322b940018acd0d0a2e6425485d70bca2aa45c685830aee2b5424284870de610545b58e2d06662b8c534803b03ba1334374862f08560152379c4850906121c5188345144d000e1e58ad50002000c014802116b629a45548333171a2dac28e84150de52b965bd8acd15c300d418c4ad5890a121c25984b115a32b8c7168b6a957b2ae46ca8abd159a0d8455ecabd16f52ae655c83611559131e37284c6959b0d7c5ad4abd86d22d5a557c52b152b035411a4a7d83de00ba536c433090a10ac5164a6382f206042418d9514c51a163428b5f14862abc5be468594fa2e2454a868514862df41b08b971c922af419b811914d929f654a835b14f92b262198a26958b0f0c7088015093a3762021c0431bb12afe1fc8a6695771704241840308f52ade0bc81810906298a554c3fb14bd268e29582348d0b120c3428aa90b5611ec5218b7d13460ffc5af8aaf86be2a522e3c487155d022e2e3848c8113022404586149553120c2438a4316fa2aa447a834511bd2aa65218b7d0d0a17044d1c9a30bae1794243858315520d14557c42911b92aa624189a30bae17942c18aae94ff120c2438877068a21c2342cb9709062aa453f88568b631a142d84ab3890a120c52d4aa982f206040b08aa8955f10a44794aa99552177c2eb85c3172e03f42028b5f06d22a52554cb51172e05e40c08483157a057c0a38aa388b221da42bc85708ba11ac47a4a9785fe35ea53fc1790302058253eca4316f91446288848c94f337ac0774849890a121c1ce83911091273e30083a11bbe14466fd85109347121c24288db090623ac521834516f91a5634285b281e72a5425580f314fa2a8c34a857d14fe268c18a868f0cb6375c03b81ef14f629dc51e8a79096600ec0ff81b89347009451e81ef1bad1a560798aa3152e29f454a83030bae17944e786e90d2a1c2c51e8a43005e268c0f78a930b121704201855495470f2c1e68a5f15212a5e0798a950bae179454c858307ca15dc54b4a9f81ae0f2254dc6ed0dcd2a5e181808114fa273c37486950e1628f4541802f048e07bc53f4a7d83a6375a079ca950bae179453980f31532160c2bb808104962a0a079ca73152a0f9c0798575005612ac18a86910dca273c0e9802f147a078c53d40f394e600ac25583e7062a1a5c322831314fa03cc0404a7d94e600ac25583e7062a1a5c322831314e62a2454b80f3950629cc53e80f2952f10cc0784a7d94e61214241823f14fa14ac2a785c1081203841e44a89890a120c06280cd01962a4453e8535079103ce2aa85510b8214a42958a93152229f40a380cd047e03ca52fc4850906297a537c0d51be529ae1e583f107b62a645488a678a523842531c15b08f9297e06b83c294b70c446ea422784a6089a319c4cb0c66014a525ca8b1c5a29da521c483090e28fe26c834e939f12ac24284871d722a2c7168d9314ed268e1ae86ff86d22a322e6c5a70b991be625686f90dfe030c34a8d9d06291bde37b8bf290fb2f8c61f835f1875216e1d1838a90af21f443b47558c1a16223a5c4ab0afa076c26647478866032201fc03f03710ebe31e83ae8e87166c225474189b20d4a39dc12f08a51af6258803d063d1ad625981ba8d3b0984119469b8ae239da336c32f00860d02321c135057918ce10a81b88c3b0b941738a088bc3046c07841fb842a087444a4041804a0c546e980528013002402081fa899f1a7c32b41c989a636b403740418082072218ec49b09cd080610a8d6b0cd6080216cc21d042a268a0f9ceb112bd072e1f88e3683932b1419e41418942153a09ec0a90c2a18cc03e40f58016005407f40c19b7e0c5203bc1e91bad00260fd8ac5030a0b942ec82e70bce0ba41718e190082108c03b81c903963abc01c8015093a12bc2c482370e0e2bb458a8b2f1676293c0608b3705b2148c00440c187f60fe45518b3d0196090c0a086430cd9002618283cb06421a8434e861d00122a8c1fd8eb3166d00260d682e505d2008c06581190012230c0f9889a80ef07ec70c804100ee179c562818508460f2c2ec81d301ea17840608a3f14d6133c53783f907fe2a6c531813d147e033420a8a670962124c525852307621ad434d831d06e2290c52f843911d610cc518449385ca0b9c24944cf896212a42bb84cd0dc61b9c35986ed0282292c3318a63082a033428e83b0828312a412189ce8183030470c80f503a60f2c01e873b02821af455d8abf096212a42bb84cd0dc6185c19084151566198c1f98a9f156e147c26746bd807a074c1e582e705c6008c08c80550c5a190435e874105562e6c08c82e705c6216c59d84351af62e3c336866301962c8a3a0c1d3004604640638a9682831cec0e983cb07f20ffc54d8141004600f408c80550c4e185c3598741171e10540668321092a)))) (q (q (ReplayFast.packedGroup 6 0xabe044831b067a123c07842238a56153a078ca7701e22b5c521834881e329dc5218adb02f2060400180e501e22b8c0ae8223028a291408c8a7e81e3000c0728a4315b602242eb85e514c62adc2c180f107e60abc37942ed82322a8a157c41515bd088e19b835915b903c62bb8aea81df03bc1f383e916c503be1e880ef0796299c1f38b5881df0f2c70c40898446022425582af006e0c6404484a9144e12ac15784390a361b8c242848707fe2b4408c802301de18fc6f6858b03a61aec02c80a90bc102260788089144e10e428d86e30bae179424381190aee160c46e83911bda22cc12486d905da07a41988adc811303c404483cb0a361b8c21c80230086121424383ff02320eb47168b6b01de18fc3728ded03a607a4266857d0db10eb628d86e308720224078811907fe0f2c0118ae301de18fc2c58ded15b2146c3718439023203c401181d300b20cc456e80af0bc103c60788487090a38b41578a430d760d261af8ada81df125407781470931088e11184388113386404480f18a360cf2044c4390a361b8c021898b14be0c2411180f1006e0222078c4390446262c52f83090a361b8c021831901130abc385868f0d2e191418484950dc6008c07884850906121c08c88e111b2238c3a880ef075a105c04486d7068204940ca834909de0e3c2e3498b890a120c56245e1890a121c5818e2d158d0abe2428487055d125606680cb1316297c29a849484470f2c1f483d10445146e2f0851a9317121424180c5019a0f2452f45e1890a121c716833515ba17842848ac68bc3121c2428e2d06662b5c21c83e7095600ac18a86910dca010c51884ca818703341e885e0808712bc25984b101861b8c02184b30962030c371851b95b2123e0f5802e818712c425780c303a6078c71d8dd91605030e06184b10966123c24a851b087208fc569451b896612c424784950a361b6424384851c5a01340f486db9bda0cf228dc0c3047610e2247ca6d009a12c425984af0bae12142f28483090e146c36c8589023a123c2be88e7144e14ac36d8e2d067a0ffc2f58ad48db7061c2f28ad904e6376400a82328a3710e425984b11566297c066811914da12bc28d802301ca05e40c086bb02b6050c43380ef03d218fc56c858b146d146e25984b1093312142438aa8892b1214243898a891f030c124843885db2b64113c1e91bd9088e5138a6714bd03c62428487147638b451c40c3896612c406186db144d030e53682ed096212cc2478495095e121424180f114be0c446ea849914ce0fe429482230a360f2401580c5002a0c5470b8dd90d1e046456c8a5d163e030c11340f185da12cc53980f1087200dc0d981e9023207bc52240f194e629b417684b1096612bc55586e3087200dc0d981e9019a008c0e98ad901e228dc556c58b0c7d2aae17684b109660ccc56c81ed1bd9089e11386b095532d147168ad2953b039421c4a738a3629b421c848f092a03340158e17062a1a3c359842b076129b625884b314e629b45134a7387d210e2536c3cb096212cc5338a5f07a2000c35d42ed887212cc25886d90afa17942eb8589090a120c243811b0eb60bb406680cb14be37544c5cb1f1c5a2b2a176c4b109661b6408d85e50bae16242be848511de109c24188f3091e125470b851b08b22b5453186bb144e009c176898a94bf12142438adf1c5a2d9a525c61b00a928de6ec803900a91b8e242848714ba38b452246db8a72175c2f28ebc8db312142438b311c5a2b3a35dc485090e292a358c1ed1c251a8632d86268ccf18c43504543890a13262148433115d12661fe8a5e81e703cc54344398872000c53980f31c922a1a21cc00314e62a4c24c835d08723654543443989320d7434285df0bae179424185c3150e2a0c54c8aa90b5a2a442c184390aee28da24cca4315190f3e22c8a368007290c00141f987ea299a0e4c4df1c01001e00c80fa800b035407d400380061aec36c868503f2001400380291c922d5c5ac851b16860f3c1e5840316c612a428e857715ea134c0e484990dda150c1668544879f1b647248b590d0a175c2f28abb0b062d8c2bb83cf14da239a0fcc0030d7639243428a9d09521b642ef818b030213243588b5716b22bfc28d83070a3a00cc5a1807505862bd40d684d303921b6c1598667163a07e406a8d69045e07fc0d981c315ad1ac60c58179090e0d941af8b75075200cc05c8067036513260018507153a1aec34286e306be00cc36c8b7907b21ac425481b30aee074c26484df06291b8e2838e490d0a12a436c8b5716b2146c183851d00662bd40d684d30dae06cc371857703a6132254fc35f16c52a7600186bb153a2aec5bf4a9d86be392455d8b62898f131c34841b9896600ec0ee81b88db30fdc52f46bb80062ab436c86bb0d0a175c2f28a6315822adc2c1857707e61bcc20a8ab494c70ffc53146d9955a2aac36c8aa706620d6c55846d986be2ab235dc35f154d000e0018ab88447121424384b309622a747168aaa8007000c55e822306c21a145bf86d90aee1aea36cc5d70bca160a35dcaa916f21b64242848306621aec5b246d986ce2dd2358c485090e12cc2588adb1c5a2d922e3c6b106f1146e2428487096612c4157cad71c5a2d52111c003157a1a142eb85e50b062b345ab8b630aee088c5728ad7055e12cc0d5857709520c1c21c8b59153e) (q (ReplayFast.packedGroup 6 0x1aea5cbc42d10352b7614e821115b92e5607083c69447288c5ca8845052e1f925cac28f05221fc2511c081104e0a743ef4a19944608544d549b58bee0dea404c80905a60b543fc480990120b4441a45ff842206742ff886905aa228a4d2c74d04221cf2431c86310291346268821d042a263a431c8310426209a3f5c8210426218a064c747019210a43f548559442210621981fa90372154420881a90ab215410a8211143121564d2821d13692106420821310a92e4646a8211114128865c88b95144208444de4b959ace383a5c8cb9110c11fbe47b88a1042a1fc20fdc7ef03f61f9410987dc8fdf234c3f78211113d2e466b38844971f10cc5c6c42b136d2e2e06b840697130c9c0254b8790ca11ac4034b839a4e31541258d0a970321bc142886c96fb1e541428744906708844194b798f6e0a0c3ce44bb80ce12ea02dc13500b52dde30182ee96d307bc0f58272966309c40f68274956b369c15545ff8bfe0bba25dc5d51bba12ec28a80bc879f119c1e744bb817a13542ee85e3074a141425c84bb146e297c1618b3113da10940aa48ed91da2ad2461c429099223c4461864b10e928ce215894b157228d20aac155146623b621988ec946705545198b6882ab05542198429119e084c44d415596d210ac0aa4b7389720cba35ac65b0d6927ee5b98452870f02541c3492b9256274c4fd82cb126d2dce22883bb09012db64958b6c96e306840ca819b10dd297e0b98a5e96d32da447b4b6f847e33ca5b6ca23126e0b3c4fd4b6b9a2631441218cee96d3235410988a08a7f14fc29d88e896cf2bd473d4b658f021edc29e87b8925f0b1416882d3125d2cc615581e904e9064e59882aa82ab26dc1098a1a816b0b440c980b502a92d7e16882d312a52d5616882c5125924ae495891f058e272a495c2d1058a24aa5a8c221138d12ee25d81f0968b10a44704b3d846a09d259cc42909312cde214889a966b102420885290a9d2cce1c887ac96631e3c13a4b2f852e258a591ce470e7123b621488ec960311d458047958e9a0a2c3ca4b1f88661d3258ac4330e3d2c463368338836f06dc742419383260b441774b0f893a128428245cf916616542e7410f84e209bc08781cc814b0b2c0524ad7876a1082237c17105f90ade2378ad684b3088436686c90cf619fc12c81ff056d2c2e09182cb1bcd2c2603381f0960f27b46d347099d46164416787090b65173e36085ce90671d4416781231065105e27f8416960714fc62c4b018772171a57ac311061a1072576c63f043e0b02574c11304ea369c3c7c3110a6a129a380c2a10f1e06f43804047865e011c13a4ae7865e0cf2572c3b508392b8e25383b51b4d2b7e23382d31b7a1c0a560c1a105a22b0256ec29111252b6e1478080816f22cc05b89228a7714ec29e88ac95b3163c0928ad78b661946328814e95ab0e441bd4ad38c0a06642338dbd1c192ae60738ab895a3044c13a4ab985ae2ae2567c5fd0a7a16de235870b05ae16da4a1cacf1286247a567c0e701d2276a4a1c0eb12852b36714848c930b10c44a2469f88562612333c03d1d76199c029403f8d3e00fa565c35d1831186618d86ba8b17014c2c58618958f1144225813307892b062348ac0958b1814560cdbd0d1904566d08114957f0c8c2824abd827204c41e344b7822609ca0b3cd8f016100fe25b803e82a7054c0b3815495770644235870b15721b3436580a90c8e16646c84ab988d61c2c6e58154956f17dc32540459c5a01141014ab591ee28ce2158a3280b704c402d4ab195622f3c0ec8bb29563078c0eb8c90955727b413a4aa984860202551c43114252a4602481cc90970e444254a7791a610ac50c4a7388660202536c5d50bc61622533c55b020a366234fc65f0d3e18a252fc183017129760d382fe948b17542f185829477024c101450b8d9e1bc42854a39853a22c251bc17102fa02e2350c025007606e435080529463068c0ad4a278a3e365a4f4cdb30841262e0d180b88c6700ec34786970d22196c31886e50c6525266fe8206927b17746ff471b894a1c6a094c45b02510806276820085e30674178464b859a192a3a5c3e50db102ce0cf80b2855f1174157449789661d2a170c2e1092d248e0468e869167049c736470d85c21c3242dc3f51245212630882fe8387043c0e146b583ba1ad23abc4f710b51d461678e908e17065473e430386061c2a346c6050d190e261d183888de7120c6c540f181e22b9a371c3e706291b6625683148daf10fc1aa40bb834602ea35dc57113d1178623a85e08c7f156c12d437b891a33741bd45e18766171e097844e8a37178c2ee85371c4d070e0e1827286ef021c1cb837689f714bc11a44998eae129a24ac193033a06643ec424f8442093a20bc4fb094d02ce10a8085074202cc6ef42db8c0a0b6a1d6c087073213ac1bd43218c0e160a176c4eb139d0abe0928151832a0542028c2af157e0bb40288a63171901461768089055e010c20a848502f206042438a631b2a10e40ae8051127a0e445c2833714d2046443a40519526009c0c5817900f601445348337170a02fc4244051807a0464190866700a10bb604482af02f2060422a82ed082a36540ae8469090a120c22c894885db11541578abf02f20604548800301ca05740a28483075a0bb453243ad866e0d9c5c041c983920c521a4c5290791) (ReplayFast.packedGroup 6 0x5140a48c38926324c44f982cf141d07864808981059e25ba0eac1d503c232624a5ccd717f20d7c66f46e380461b8a49fc56915ad249e2b48ae4922713c4734474b804a1d2a25bc571096d23d62608a9086c70da41b18c0491e315ec2be8cec919f10cc59c48c588662d1244bc89707ca0f9c62347138e26354c1f383cd18f522ee1d380bc915f024c05c488b87e6386234fc88d110e084c43f450f8a1e223c214888a8a1f10cc34f42f38a1e0bca285c6010a16123242ec85d12f922ae5dc8cbd03ba320a282c4b907021412451c577144d143e71c850e913738c43a046a183fe0774350489799b20fa461d4877841e225242ec973058e2412429c02b07e2365a3f2c53517291e563f2829d170118663ca86188c0731e41ec8c6c85e7180c179479596fa0a743ca450f8c06143a286cdfb0a19213608c8c50908b28b421588e68fdf10cc2178b4486af0d5c1b183591a590d5e69f83571a651fb6186830b06791f9e070840c8ca3164409186510b691f96493828310f51e2e049878a8fbb0c44008830b003603ec204464b81ae14da053c0a708fd18e609989fa8c332de43ad45ff8bfe0b2416a892c8bff254c1638a0a87730ee424045c989722afa26dcbd1015230221bfc4db06fe0d3a25dc63f02d60ae2157c9b1043a28620a8c681015a193c0a84259833e17fa05ac5d5016a38cc12c84f709ea13cc2ee84e509760abc4df8b910b9226942f98619112a129c0cf839d08ce123436486a9124620dc46883430e760ee41de8d79119918662ea8e330b92021c5c885f3134a17742748211033a0e742538467091a1b24354837906860d1444e873b07720ef46bc8898855f12ec12c84e5055d12ee12c84e50baa02d471984f709ea13cc25d85dd0c321fcc3f2871f0fba1fc43f384670be606841c884a7091a1b24354883712460d0c3f6873b16020ef46bc87e88c3312ec12c84f70baa02d471984e50c710ad61c8872a855f10cc0cb85d5016a38cc12c84f709761774274839d055e0ad44f186190bee119c1a18d63091918e65118433108a020230cc39d055e27c404040b5816a139412c45ff80f611a472545c9912e0844465448b980a02a45e5437b908e0b5c41342b5909a26b41088a0c855f2f3c43240b5816a096415a848b0b920abc1ce85f7033e13dc2ff887110d2021c27b887109d2178c214842f10ea21cc729848d06f61b2418d86a91caa248c43b45ff959e1c2c366867b08d617dc0cf85d50bba13a42f188ab0c72021c1bd88a706360be417e8277054205c40b988a50582087c6d989c7084a22ba157c25909ee12ec1ce887b1142237470d82ae8b93122c0cf825911f2228c1ce80850bfa13dc46f84e90bc610a421788f111d2394c1bd848d06361b2472a86a9124623d2245c25909ee12ec3ec87dd0fbe1fc43f987e70a7a17f404683910baa1f7c2ee84e90e16192c4f286c90fc61fb4354813906f20be4160834305423a0215ac433056a02d412c84f70102278c245839d0b92244c27b893f0bee066c27485e3085626144a58467091a0dec364831b0d523954491894e8b93039c16b85d50b922aea245c4f713c6175425d8dcd0916172613b82f88917254c2ff842b0862122c51a8a2f00f627a415085c908fe301a2ffc08112a613dc515819b09d201ec23489e906f6186451942b58866096425d8807103e21945c384f7109a02342fb819b09d2178c21888530e8e3814385837b0d920c6c3548e551246217205ac5dd0976096427b82b509d202d42fe87ef137e17fc465886f1152021c1cb853d0c961c2c4f288bf0d922344354813906f20d0c2148e65119d17fe56e82110bfe21a444b8689072e1b4438547ef89d212ec12c84f7056a10cc05acb7101022e445f98bcf13c6039c16b85f708d602d45068dcf06f62aec18d8df508561aec50d40b588d617dc16b80e7051e02d40568aba856b288c5b882b50fca1f643ef87f30fce3a9434486d107221c2a15ac4331546020212cc4bb0baa09647198a210baa38cc42042598baa096415a82a105f10ad625d885484b31fbc4db84bb15be2ecc1ce85d503f60bf40b8819f0bfa1774161889b113e21e445d88c502460b2c12c82b495bf10cc3f749b78baa12ec3f7884105fa05cc56f47ef8976175451082fd02e61fba44dc2150852226a3f7c4d50976178c3f78adf0856324461f89b6992310ac6c489b695bf13542f180c915be30fe70f850495bf36240644a1185960b3449d49bf9146084446b483f85a60b344fe46458c8a1baa05ac0e701690b6616c883f142126c650c8211137d20fe10889b09067039c4194819903220fa428cd250aee349a40cc8510426206255cc4d509cd26764d5898f059a26723f5c7eb108d226e44d85d51c6621a42f184691bbe1b2435482fd02e6108c6c4831b075a225a422c84510ca38140d0860515bd2a8e4228865170e06843028ea50d121b44702848c855f1754719887b010217742fb82d70c961c2c46386c90d961aa42cc82f905fa20dc15782a102e20d0c73a88f293e3066c2fb8ad308ce26a4506848d0d921aa44918a1f025e114423a8aa293d3066c04085dd0baa178c0738ab913e204140528a0b14660bf40b8817313d20b024dbc8ed042a26da560c60515812fce49c82111225059e0b3848c979f27041088a249767224c10a88b097370a5c0fd4b998646))) (q (ReplayFast.packedGroup 6 0x65430081bd087a231c2ae81e711a910f623583ad859e3a821d0c5d51c66096446a42ed89f223dc176887b1c8e235410e82190fe21e2c44742ed8a06237427c88f7072a18040ca848d0daa1a2c17687f1043a23542ae88c70102048c1658e1b1c990bb627c88f7044a2354040821905a22ddc6bd888f04ee1a9212cc4f911ee08743f88219111e140c46e839505d628ec0de80811bea1e2c560887a849b157446a8219042e23dc6fc87f083cf0bac0408df51d4904ce09983bb0899079664d8cab056632c20b6c02d141d052e16f81050ca9048622c8345016312340f2843c80b30484472805911121de4439814b0fd2064403d839d08d222b427288e9090217dc38586cf05ae332c6a582590c76078c0b680b080b30164473860f054e0be2090c77910e6052c3f481910742180409089f50c4a2264456855d11821de443982cb0c021442090c7791331016629d88e9049a14ec474860b024222243bc887302961fa40c885fb098a086c1d0805905f20bf413b817508d20bb424688d90d9a367c33081b503cd01660a587e90742222426285fb1132371446280590dea15c408986bb0d5e362418d83ad11b114ee29d88ac8a7f184417c453b8b56048444485750ef221cc0a587e903220a5429f82d70aaa344c156846b0a76231446085710226362435d855d11b20c6c44c8087072e13c44da453b94fe22e43bc887302961fa455b88c5072e15c40898d8911b10486456877910e614ec460855d02420b5c474814b0fd222643bc887300f611a4059824d89ca2392090c53b118217f412682a1117209dc3bc887302961fa40c88259073a11a40b58121024a123447186cd0b4e19ec576453b8bfa22b40a587e90ef221cc09182cb04b30e7412c45118ef221cc091814b0fd20e8412c424d93f623a42ba814b0fd21de443988ad0aaa14fc16b824d1182157444c82f9199e184410a88e4849b1de443988ad02961fa41ce8ab68297069c17b8511044a23a436e88e70ef221cc15088ad11720b5c12688c1029614ea288c5110a771e344724511911214ec44c86dd11ce1314107853b113213b411288e9154a1de4439839b0a2114ee36e88e7044a23a42f98aa50ef221cc04982070aba22b429d84e911820b5c12687091172156447086bb1b620cd46f246dd8c1e37720a5c8e70ef221cc0a586c91b09052e2ae889909da069c17e88b90ab617d42d582df0ef21b742c788e30902052a552c77908e221ca549c4ab00811de63bc88e7150b183c7194a57893a154a286c3a10a1a377a3bcc1a51c8e23a452b87e91bba0bdc54282a1115a22e453f88c1025a1de40ad80d5036203fa542c1a51c6a239452b87e9150a22647238889041e239444484c50aea23a42aa853b19d92a160d282f71bba175471a88e50aea391c4748093115e157410488ad0aaa14ec46081ed059a22242628d4e94af069471a88e50aea391c4748a570aba23045428889043622b42aa853b059a333a542c701117222b453fc2cd0499295e71985d1034a38d447285751c8e23a444c8215115a155429d8ccf059a0dbc460499988d221ca02cc4330fd222e4444889907420162446c2a30ace1622087c49b094208d4087466589b20d5208ac1150319197625184e68c3b1aec47a84b689271834152858884ab37240ad41f596822bf40bb817f05d22bcc4468a8503ea2c6c249861d16c22a940ad824b028624220faca8500120b940bb817f05ce0ba415981f51332199412a865d1656295c6eb8aa502b6050c4854a57801207bc52b81b916b9223600481ff15e5052601680fe828f05245f1814717dd02fe54e84390d0a22341c785e90316175c0bc8181161a146428480bf152605745a680ad02862012446cb85111a2d6c53f8a4316f529fe1af8a9294d32ab402a488d82f2060419b8a6908722a7408c8a9302ba290c5bd8a7f02862d3233bc4151d7519c61cd89f48977223448280e712c9093613f82210b2214f425d8671049912ee33b867f09752b5e2a484a6959f0ba428085ee958b068c0b04a2f826e28ba55fc60f0b112aee1c78338955712842a94921924216ca551c1a705ed21260ba88489523149c29485c6827304e42d382c0946b0ce475a833e946725642948525030a1082517c133003928b61c78340800f0034003434d8766249c72a841f0bb615b40bd8111094e0d3422942ef9cde0bba515c59b08a5168e09c8e668b3f167c2d184a6944f13dc3774a1b80e60d5250cc3f71c291ae635986b8941f035c00e49fb8c160be20fac2b303fe07d24fac601091927ce0d08ac493e3151c20b49e985ce159c2f7425d8aae178c12e81b5041126c627084a692fb15b421142698a5e08c20e7c1cf04d217ba296c5310a5a17ba4adc5690bde14c421249598a4e14942f7486381ee03e404d48198ac61584253481189c6129a386c571136119ae2b283231b12060c1c540858a9a0c8202cc4c50bf602146e2866b0e19015e2a383208003016400080569017202c4ad8811042225f216cc2d9103112f625e85ee901f1344431480b901e0874109880a901f256410a880e869310441a4840893c70b3416989f48d2b0b4c2fc86951c1926fe26e834e936f2c1c6d549b182261aec6d388f5155526962e885db0b05261602886849303183428c45118c020654288490191f62414109890092e705ec0c180748293) (q (ReplayFast.packedGroup 6 0x223417e872502e6157c212872e8727180422a836d0e42065404f872b072a123436884eb061a0c442ae872705ba0de4370855b0ab21c9434d872e86f30c3c188858d0b22165439b87310c1611bc229436d950a0db200bc079002e0db43078e330e3e10c43ee872c86db2c5439a401780f2005c7238e630cb90d5e252830b0622153c20342fb834a0bea0cbc7d50f561f043e887d70eba1e7c27585fb05ba049c0438595032e299a00bc01700f1052e09187010322027c1ab848d0daa1df43c1873f010e052a1abc5f10bfa0be41538080829b174417e40c188561ce200bc14d013e0c2c1878017039e13941d4839d018201ec60e8acb1845073e18783110e85005e32e861109f2157417484a5002e128c24f8e350a7e05c40ba817913b21bec2d481ce86771644235414d829a0cec32e8e350a7e05d40f486fa8677027c187860b05fa05c44ec84e50f9a2aa43de414d813e1574283814d0cb902963c882210ee2006c008875d01f60414073827d014a30d20a6c507061e182c17e817107522764060814d0f4e356c3d1414d86160c3c1cf835700f60b2c60e8783068a1e1a060c30f0ece356c3b5408b98522f840548cea80f301e427c833a80f30e6422a8729013e1eb41c9819f01161ee42fb848d0d961bf4188830f00f21ecc2d187a10b2216d4166878081170c4418780790f66168c3d0848307321154394809f0f5a0e4c19d82e90c121bcc2cd84730eca17bc3d7807b0246022c3db85fd029a03a43a6408b8aca109c3d8407987321154394819f013e1eb41c9833b010e1c741808437068a022c1b6836b00f213943dc847b0bee3a342c783cb0d921b2c35486bf0dfa0ddc1bc843b0b5e12d4277851d095a0302045c6a30d4e1aa4367808b06f10e66394833b013e1eb418783990f6611641a28c1f00f61d946b78de0873327640be8de0856f03b42a082b686771ed4394809f0f5a13ac1cc83a90c020cec32e8ae3813e1eb418886f301061ecc3d0845901610cee3008729033e0e64043830b061a1d94234807b0676059a56fc41f0f612b7656887b0813f140c04f4ad58f42163c2d187b2813f0c34187809f0719057e0bd817302bd2b462b28af4958313dc1c24aad825e27623e2c43308562ab43e285650f852ab62158af50f852aa61d48d5a954b304c699835f1a7d2a464d189ed01ba040250ec39b19a124be16a8168847305a44978238941f0d7c6a042c99396274c4f382c913e527fe2df85bb0bdd029e053848093eb0df43a043c78a5a0f1a4a0c13500e9118622c846908c22502235c46b032a27824b5c28f04fa25aa26ac4d509ae17ba046c08d09e22b524d3c963101a08444aa49998b9a11fa4bdc87f042a1f6a4bbc3290ae22ba24aeca1108ed24a62948552923325ec4b788b312ed2226217888890f3250c43c80ed1161235e46b842b143923e621588be86af0d5c6a28d2f06d2303a47bc5b90b761042479c5bd0b7e1042471c5671d292386303858891132224219898291b310cc49c48cd875e23160708da691730edc439c10d0889218e2a384a690870e74418481d91ae0b3445f481394422e5c0fd478d83f61e2e215881a8ef310cc59b47118e22316c1f28c688e230f9c1f48d368e170b5c4ff470992ba0854409470598de0f8463646f58ba609d2361c48108fe10fc20646ad9cd6120234cc63908fd1a2e25087148cff0c341948ae28cc31c14330820d0416210a330c81d042e269a32ac095011e0d4a1dfc30d0652043421083bf094d189627c80b48be70164466453b8ba6178c28c451189ee2dca236c5650b1111162b28420887b065422e848c875f15c456843a1875e3aea1cbc69909990ae622289be85070a0c10982f284af08744154169923224bc508892882a3095c0b488f702a21fc410e88d51c8e157443d88c70102386c09182cb08d239320f3c4851d1105a6272815182d223e40a888d504ae1fc410b888f03ce21ec23582d50572027c46e83971ca227ca0f3c16903ce0bb60ba820683cf054446a82570fe2085c44781a111f217dc15c809f11ba0e5c1d0848d0daa1a2c17681bd03cd0e860be875b08aa118c0ae886311cd0bb60b48204857305a4103425782d2393a0a8c16902a2393c3f8415191f217dc0cf855d118e16440a886c90d9619fc2cc86fd04ae21ec23582cf02461d440a78aa90b65095e2ae88c70b2205a47318e0311ee09dc040821b059a223c38088bd02d708840b541518aba095c43d8e6311ee020410d8151111e1c0445e4257833e23e42fb846b0e1602b4388415191f2157446382cd0442054443d8e6311ee119c6ef415188d61c2c09181510ea105ae36686c90cf619fc15c816b04ae06d410242598a5e08da126c46d161505a60b488f908ce093427c88f70a0623741ca85d509d233440ca81a110f638cc46a4169849a13e447b850311ba0e54274825919a2067c0d087f1044a2352058c3450b2a049c45980b10d8605a4356837884b3096443d85dd0baa1d6c22a85c31d0637f44738a9108ae23ca12cc4f911ee140c46e8395032a11a412684e919a1093612688f905da096446a8e4708d221ea126c4f911ee140c46e8395074221ec12687f1043a23542ae8510849b0e8443d84f911ee140c46e8395087a223c1268511918e2adc040443d89f223dc28188dd072a0e8443d8a3b0e161b5434586cb0dfa) (ReplayFast.packedGroup 6 0x388c16b854d0eb9033e00881b306160c3406781ef067902960ca813b007e08a422a84a50036128c24f80a51be6388c29c854d0242126439f87490eba0b2c09185f70b2207dc4904121807e10ac3c287a50f960b2c0e740cf861a0c446778d091a1a10d420a80cf0a461ae41d840a5807e1f2404087a90596049201fc455094a006c186830f06221a6c57a841f15a202942ab85d30bb6178c081817b02e6060c2298121071a00fc219811f0f9e08cc04082c10f52088412d867d0d0622ca01fcad10eb60c34188869b15ea107c0bd85db014a08a4252801b04661cfc1608749044229fc01f875d08f21ce2114c229032e08e6218823884532b440fec4a50946127c11481fc849b005c39e4239885e1d6a0e7c19b0bee1154187831101ce2b643e385a30ca21e920a5c35f1a85049609281cf029508de186831118ba10546314229884e065a0fec7c3086212620fbc125039f0d7c185830d062234c420a8d2a82970c341888c0d082a3042059c07b01650496186830f062234e420a8d3c807f115409d803e814b0c341888ad10d3602943a2412184ee052a01fc433061a0c4420f8183061e2bd42f1838d02f6176c22981030aae2b4434d84130eb21d143ad874f0e720e440ca81250bfa0d1424681210d9a1b242e5867b0d5218fc12f892306ea0a2401f41978f8a1d4a0c8c58f0bf216ca0b7c42b0eb105ae25284a3093e12643e387cb0b1e1a520a9c1810bdd01be06782b3045219bc037414f825a0af20a5c2ff0c3104264978238820b398c03c40b18c1e0be204fc5670925021e22c80b680f3027c043830d061e01e2043c0b10f66021c3dc810502f6073c23987af061a0c442138ade81632ccc3d680870f72005c3bb8459068a248c05b86ab0d521e8436086c90162020c3b240b19b8e171421e409f81621ed439480170eee027c22a80b30e52021c3dc831102961ecc37981088297005c3bb80b10f6a1c5c394410980f61d9204fc0b10f6a021c3dc830b0622073c3d9809f08ae2c7c3d784070a9a1eda082c30f062228aa058c08709ca1ee2043c0b10f6a021c1c781091665021e043810482130c341878ac0820b0c2c1868338810f16ac23380b10f6a17dc04381090d961bf42d7874d020a2d92084c4670bee12340cf83a70e5104162158adc8163141c2d5865c813f005c3bb84ed0a0e1ca43918d82810f0c3c188859115a901e61d28386802f005c0588781002e02c404f87ad00f20e546fc87b480f3005c03c808701621d94188830f020a168c3d981250f72163c2fb82d7032a0adc3d7845f159a279407281078a72388a082c01700f2021c05887a10f721d9404f8b33156d02c60d382fd0baa393a043c017044a02c404387b3039e0c3c18884730f5e11542d187a100f21d940ca86710d9616641268780810f021c058c4e50f69021e04f87ad166604142dd80790eca117400b8093094a006c00884eb0c0202c43d082bf010e080a082c0790eca049422e8195013e1eb438e801703fa0c04185830d061e0c4459983451ab635446ae8d59074e1ed427586010a1602c409084ab096214842c98659195219a40fb4087836606f41194079813e005c03c87ad010e13943da84eb1cba0e3c3008ae2810f197400b83a71cb901e60088153093e024c6ee898b1c0617543588208802f027c03c801708aa0ad40438107021204140a587830f1213ac0a78773043638cc30789cf098a02020a7c2b502961e240d284551c8e370c3c880810ab617d404f878309d615743bf8ea30d92377a0a5c253056a115404f830f062215747018e471c6609dc2e885d50c1e1cec0cb814b0fa61ea44b38ddf059a05aa0a5ca7f08661d22082c16f020a0a9c0a54105856a04243b6876108aa377c366867b020a370c0a5c76f08661ce2082c1750e72041413e843304ba2afc3b741098212398c3af873908661dbc153853e8213074c0b74107810e01e400b82b508aa041c0848739034a157417e873f0c1e398c0a7814b0f35053e6ef86cb0dfa052c3cf87930f3a16441668e0682971294251849f061a0c4434d849908521d6a084cb23020f0db43b18e330c1e0296219879c810f01e400b82b508aa027c18683110322052c2ae8109014a08dc1b687970efa1e4c04382cd01ce0b740918591029e192432786230e1e040c0838e070f321e742b28424846f00443cf81538e0206ca052c1090aba0ad404f80a4823f10cc21587bf15a21eea052c01b094a094c11b813b023e02943d5411f820a064422a83730efe0b5c073827d023e01ec0a9411f8c9a191c08f804d0fd90dce08282df0322115409182cf10661e0c04386230c923a72084c2b5013e0424043874e82130ad4084874506db1c040b7c011036504262ae810902461d22084c55d05be06443ae8749021205bc340875104421cfa084c4a50946127c18683110206042420f849882cf178c102414b89ca01e400b860b05fa05c42ae82b508aa027c185830d061e0c441d4839d00f6303c60d8c19183a30845fa85c10b763094229851d07b2059c3de87a304360b2c0a5877482cf01ec0c88087068a0dcc3e687590c02059c285842b07410ad622a836d0e420e4c399855d0e4e0de415a819509ca39cc39b42b5813e0ad21c9c36d0e42065404f872b08aa13ac3008395091a1b441c987350c1e0c34188855d0e4e0b741bc86e10aae))))) (q (q (q (ReplayFast.packedGroup 6 0x61c4c281b504e608c42ef8181058505760ae823f0871057610f8427000602fc2ef81810872090c59482c116a607e453e8b4914aa008c34289850086077401d815d07a2015431386310cb61a5c0dd830304422d0c1ff88c0893707c46f64499808618cc37144938d0a292457f803b09561b8c244cdd3079911be0fd80eb05b111ae05486a115ed117e0058994884f10e41248245084e26145a9442784ee17940c381b504e6175c0bc8589152d072e12181ca874f0e9c015802514810e9e553802314b10d1e20a83470c7a3ada1acc02d01f50d1e20a862882bb046452a40f383b2077452440c7947e2d1a001ca43018e0d840798a43018e0d841ac800302ba2a3a0d7c485090626ec44e842d136505761988a8a828b051432f40039486031c1b0800302ba0cdc51e415d86c20d6454740038636290c06383610d0a000c026815d130a10e419f802303ba06ac01e8307090e0ea405180530c4e185c35e8347151218520aec4391486031c001802301ca1a1401e830708aa175c24285e5090604642c1842f11da17ac2058577098a2acc1e68b250c4e06bc06586170c2a0d1c35e41458c5e0f32063c0c70dfe2d5a063c6850006121c063814507520cdc0c58179017105165ba85091609031e0638a61066e12245ba40c7800610e454e804d08aa062c0bc8181160a2a3405c815d0152051440240038bd2175c28c80c7090e120c22f834f08aa05e40c08b05084e2d5c1d3833714c22a3400180a901ca051408c815d0fb1109e06384870906117c1a786fe811300ec01e8088818f0d741b0850708d6031c2138337150d109e34280430bda17a42ef85d70bca29ec0798a3d0662078c2618a8b084e00f454c84a909961ba431783cd0871031e235868506c2117c22a81790302120c53d80f3066e0cc415a8a3d1516078c21c8a9d1c32008c08c815d018e215c2a58a9888d717a42eb851888bf126c250831088bb15dc1e740c18182244c357867c886322244c18431111d116e17186110a5910f621e88dd0852236a21ec42b15910ec606683db076110ee1fd8ae0886f1a4c34886ed0dca1c6221ac4f707461462059c46901650f6610a84ed033e0f62217c7ef1af22112213c1b5130a12fa04ec09d00390c7e267831e882f236443743d988ce28721e6c02314e90e8625c84bc802300444314399802220421cac01113b90e4e008868a82db00440b6439180222b5a1c3c0110b3d0d36008834c86f300445174255802209521bac0111cc10dce0088dc886db004440c4357802227c2188c0111361016e008805a861f004420b430d8022146a05dc01101750c2e0088e828603004474f42ff80223a4a175c01112910b860088dfc85bf004471342dd80221c52168c0111bb505960088164857f00442cb42b780223632088c01102210076008801c856b0044253425f899202020a9c17f02a50426175810884bb121451940578ac2015a04dc0110135096e2fe88c2849f0bac3ca424d8bee16da11cc56b0e3508de1628a10845302745c440459ba201120fecc8f194607fc65b41f78baa3a2a0a6c2bd02e205346be41cf839e0f341e88c52839f315c1f38d18836f159c15441a18a3e1be42a2419787fe0c620cac5150a2e25620b5c02b02d506462b184c282df00ac066816b94f20c520a3c1471889049e23b895d024b0b3c4eb41238cc2202a090c453089a166c240411f823e0b4c1688946823f277c16a891c820f00442a48948820b18342c141038bba170a067c56704e5029668a8c06810f176c2e1407985ba17ec27585ce807f0e44043401b834622ba00bc293053e0202008c01b06160044188803f014a065c20480e501f60c4401f830b00f202940cb840915a2005c1ab40a580f22b4411c401780f22b4418683110d3600fc252801b0616004407f8233080e369429c801704ee0bec6fa4017861a0c4403c841f007e2bd42f1830f03060e3405285db0896040c2ab8ad10d36033c3ad879d0f9e02043d4819b024e088412d867d0cf20b84339877b049e0b1400b40cf861a0c4403c841f007e2bd42f1830f03060e3405285db0896040c2ab869b086617f43a287590e7e1d2416f8595044218fc33c867b0ce61b7c12784f1058a0932060c27b036d01e601f830b061a0c440fe84070a72033c21580c10fba1534556875d0e7e05bc22d85f7150a01e40d082d303221c3c3688abb0919033e01f8311061607f42038539094a128c24f849908661f243ee854d155a1f2c3c287c708b605ac5428078818310a406740a5823e1d3a037c52300dd00fe25284a3093e00fc467822909460294083842b01821cfc23c81250eba139c1698104820f00440d9803f04521294251830b093e0c343c284990ed211e43e5833d067207bc1c78e0315a601e2052c03f014a041c188830f094a006c11a85a3046600440d98229054a238c09d803f0452006c185830d1be6388c29c8121085605bc3ae873f15762792090c4a50946127c3c281950931029609d803f0452006c05281231be6388c29c854d024210ac3c281958f960b5c0e74121803604ec6f984a50946127c186831109321cfc0908237047633f420a8cf6824700fc083c7c9019f10ac3ad40a5814a00fc2ce80cf0f9610ac3ae40cf84520f2c01f81230276006c16b80cf085637cc08381ce82471e14215873e824304ec00d8df30e7e) (q (ReplayFast.packedGroup 6 0xde450d41b7836e160a1dbc987085622420a2c14512fa0ad214dc01705360a3414a88d485370a6c040410d821a0eda25fc56d097d0a6e14f829b11510d8e1b18d2306ca301a2b2c2e500a1115e22b8950807700f401d8c948ac722044438291111d158607b855f85fe262a2aec067117515661b48cba8aaf046c08e8ba68a8b12c41384543896209d21dbc3b7083d1506443842b12f10ee61dc847e8a5f0f8c63f452d822e04f420644c9918a36aa061c2e500aa030c26445238bce0614211452186da160a06dc0db079114760c685a8820b0db4082451b832a154a279c1170a9d128e27984a28a1338bc0e8418982ee062405c45018962015227ec2a914d913ee34c801c89df10ac42c44df94e6220226ec4f905d218341b6805487db0fb411044d584420fc46b044cf81c60072266ca1708562342265c4d70993168415a41e783ce15b415a44bf8652130a25ec33d06820e8c71644b59ba23a621f4c32306790006054800087c70f9c1f483e31aad12c62b7856b0569129e1c3837908a112661cd8498894b140427e84a38722291224fc6070afe05740084499873a212a24bc57f0b020152249c94310f20162243c4870afa15ec6a7448994a62bbc3508b4e80b7016c16144879a2615dc688448589860afa241c1ef068111ae51b8a3088b7116c60740238aee008a183c305060e34e222dc0ad01522f5a21cc84d179109ae0da800901e209ac0c682b48243048423e40c786da031a21bc5bd022d10a61c683a8884f15dc1f284370e950fae49e82c287ab03340e840ed86da1d52075c3f9125103a61ea80e90fbe03b43ec40e981d203ac3fc43d58fd220ac073880087a70de422743d180ea00721e6c38708950f1e07182c304610ec60788232874f0e1c22843a1826a0e5e098801c86a310a421988ea81c3038429a869c861312a46c942d183c612cc319426987e21b1c6f586d884b3108408680fe8443088412c8c7b07d631aa12cc3d307aa31ba110c60318fd07e60d28e3e83970d4c1a884dd089d07260288373017d06ee1fe89288007000c22d41b980060e820cac003032906be0018268831b000c26a418b80060f1a0c3c00313fd0456001811482f3000c12c415d80062b3a0a2c00312b504fe00184fa827b000c296411780062562079c00313d103c6001852e81b7000c06d40ef800604fa066c003097d031e00182d08187000c6db40bf80061882044c0031b41015600185ee80a3000c0c6404386da1612011c4a90a8a2a6c2664003800629f406385d70bca150c2c480808007000c24280c70991000e2f280430bae000c2c280c70101000e3428003017e07e402180c700a210e454e80cd00460ffc59683a714b22d6408d80c303b602245344023808610e40668003017e008c5318b2c8047010c21c80cd01de000c05f81f9004638645ac402380a2077421c81170112008c02a862d0c82031c06140ef808610e4066800307a202fa066c051000602fc0fc80ef019a12ac0ee813c81df014400180bf03f20f2c06680890606077424440cd8056031c5288a65092e19140614043818e121407781d30d0a10e402180f3005612ac06683cb09920722066c003017e03340fc80ef03a610e40f480f101e60514342818b0bd20824063815d14ca0f6c4c881ff148d0576255802b0931033607781d3087207a407880f3028a1a14255802b008603340c083f108d629aa066ca7107e2033453884ab018e057428f81cb0866214a066c51d019a12ac01580c7062a385c429868f0d6610b41d841458626124a079c003017e03cc53180f3028a03bc21c81d316261a145248089018e175c24285e50b0635e42bb861b079905160bc80ef03d203c40ff8145006e03bc0c585e903d208243428003017e175c2f28483090e28fc0cb8a610b0629c42bb81af068a26b20a2c0ef03d203c40ff86850872074c0448145037105e607784390d0a074c5238037000602fc0cb8af70112008c01b80c706320f2c08c8577149503ce57f8a590316031c0bc8483090e02e454380a9147e20bc414834516ad03be3428439153a37b40c384ab074e03bc0798314830f1a1406385d7090a179452c84c902320204440858303ba2612079c4df1bda121424380f30dce03c2079c0c70a861a1402180f31c0106060ec842682bb12142418a4d14b6299209ec6850112010c2428439079a1fbc1cb40c782ba000c05f80c7027a07e45598b24827b031c0c3815d000602fc09e8b25164229f45268685130a06045318b1c830307740218a9d02ba2a8401184ab07b60c0c3198af8827b177c0c082c30442031c00180bf0906121c3428439093e128c0dd8037147e065c5bf813d14e106ee21c802709461a1454e81bb17262bdc5388b631c3a0c2406681ad00d602247128302894729f40c3449f8bbe060416180c7153206ee0c38003017e14ac0dd44278c660c0a1e8ca6314b104f60a1802700da2e4c0668309030e02241e881e915d62c4c0d5813c87a337b454f4221818e2d4c2958187000602fc2ef8181058606ee4d18231001e06cc15285c10a9d031e21c824b1506120c2428187153a06ec52d843904962d24066851d06121a142548043004e2bc40d6806b018e195c30f808914fa2952063c483090e134c06341bb82ba2c641258aa0830f109c0c38b3f1652092c21c4187884e057458b852b0bca) (ReplayFast.packedGroup 6 0x28541628a0087bf0f7c1f08d368c3b174c30e45318b9a1f9429843e59a9a0f9469945319afa0af42988abc8c7b13b417945ff868217fc19e461d8bb6178c0f345ff864a0ea22f9c7e50b9a27b2231cbe706be317a09bc13704622c3c0d74137858604dc0be8b0f08c50c2e271830b0c45179e4b2880d12aa02cc47e41359afa0af409a84ca8b5f0b5c165863c8b4310ac3ec45958bb6178c2f381e68acb136450d44b78aca08ca22dc991123a276c059882a873706e415a42cf923e279c16789ca85230e6c421427f92c223f4163896284f30e1c229423d84fe08f4148827913dd09fe11e89eb04fe284a218ca5315f602a4540428599622f240548bfe847b02044e88285138908ee11d8249047a312a11dcc690476340a1bdcbd30152302a1aec45b015a02bc5d0429b97de331c0558bba81df03bc1ae429981aa04fa146c8e70be60a44456428b877a0c42144c80906f61ff2127c24f124a21bc145893884fb119c2c7425d830615ba0c2c36f0b9a26fa0bcc2410496312200bc27d002e0a22061c5a1018607c414684e1053612c429f8706818707c41a0833d03b6145c28a850f0862138427284bf096e0c442b4825d076a24fc1df80c3081a101c0c281790b2a03e40d9428d8a1e0a64146441b8a960ad2053c40d0836029a14dc75503b614fc14d45578fb6221c108887e84fb09f414444f981ee0c02262c4f907290a061da840c83e70a040f9448b884625cc5b342879a3e15dc69041f3850e07ca232c5571bed118e06c823288332e7c2458cb686cf12c4139435d8b4a0ad2053c40d082210640534299896e1bec4248706852f01540dc8572852b12c413742938c3a097a146c50f09be187413ec27d111e09fc441427d852e09f2143c29306b90a06146828711520a04452428785320a1c4e1427b81b208d200bc017052a09ea1b1c36706c6345a1d8c3b11b660354205440f85960b5c50540db88fe036c20741e183c22db42ff84c50b5d115e232846308ad18f646486298856281a2d7c62913fa0b3c512411f823e16bc4e841178b02045c31e452f8a5e0f8a2ffc1e116da13142ff4645870e062a320c39d019102de50689a9143e02dc4fe463f89da13ac487463d8b52125a25cc05709721472319c4e30a3918be097815a8c5317fc49c46238b7a16e427d46218c260632141c17b0505187e34c84088bdb269434c428981020a24040895f051622022d1cc39199e090c65643ef9882092c67443dd8d3e17b444f820b11a5036606c85a287af12fc15f4269987233046678269195908861ee822107de0f5a2f6c21910ed0d764418279110d0a7e30f8866814b345405285ed06ba300a144c29f0511187e4408885156e2242149c29312d5093612689028c3720e44018ab710b1124e3ef842b1059039e24980e68ab32fb42ac8cb28bdf06342f7456581ba03642b28230869311fc1a4427b84f622f213ec01704fa25b2146c293051a09ec45b44bb876e0b4c2a040e7841e12ec4bd80e70fea085447d449381d2086c24945838c16160a2f7c54d09cd16d6587811687cf0f9c2da422d845a09d21e1c43f078500a62f7802b00522f8a30cc14109cd158e55584e6853b0a6c2b1829d165e25fa30ac54d0b0d182606a87e6841f083c4b2880d042a2552107c20f041a086c4c9420f9062083c40a428985122292303c479080d175e17385670319144e2c085d6828b144c0a2460381920e7c47645f997ea336c1b08ce48bdb3454600421392de084c4ab4523866a10a20c3c4b1030d140629181e689f70b9c280405780ae0e62228c37908a201d427d45e98bda17a410c89008bdb17b449b43db996630dc1ed8cb88a3b181c28e45e58bca331a2fac5f90be917ee4788cbd0aee32fa2fcc5f9041e086c40f45f9937a083443045f58e122622170c30f0715082617082088bdf2fc40138c3a8bcb2fd462081430bc917b6480820b122117a6480820f121917966698caf19d209a462044a18942139a2efc26101e20b7a263ccd919c20d7c5fd43158956131c18a45d78afe06341c844d3996a2fb41af8cb2863f134c18f428382e6056a0b7c3db02dd06660cc8282894713d42514269805609a22e7c4d90ca91716032805f003903360da80cc84b710cc12d428389da0a0a2dbc9770d750b7e18882df098504c609882c28a5f0f7c29745b587ca31fa1f1c3e30e0914be1f2852e824f042409381688b671034208847507910fc668b8c5507e2349a2d8c9f311ad0fb6229845107e612021ebc3d707da35522d7ca1505ae24ca2cfcbd91996078c6a54443890211fc221840c8b33114c1f983a6807f234445f8895007e232a1b3c3630b320d9c600455d8aba167a2d1c0dd00a1168627080ec8b3f00bc45d41db956222aa0eac1d5190a076c666459b99660d945f6459986c6346a177c19905a617e417745978bf216c4381459588fe0fdc1c38536824b04944e44237846e1c2a26ac11108410f766b084d507ba08820f0c10903c1164e23384691275163e2fb8e9709190a7614e8ada83cf079c02a458586da0212190c36d064114761b685210b720152097c12f0a39160e2cd80548a3b05fc0a9812d0a39033600480cc888f24fc5b9402d82c2058c0168372826b127409a8447003a04c46f4456f82f601d415b411584aa0dcc08a4137858604c41d88d7c826b04dc09a85a88ad7))) (q (ReplayFast.packedGroup 6 0x186c107814b048633e45fe835f19e908b611682d790fa0b3c231837a859f16bc218821b05ae0eda116c61b10fa08b4107c5af0b41045610780290bce0b3c300848d09261b2c73c86fd0229039e30782fd02e238cc4d284a109022b1c23083c10e26116c18480e718ca313c1208c7e81b70ea41f480da81170bd40458c650482313a1d6c7e10fe21f8c53f87f281b7061c01580db07510c9e265814d026208ca17ac08b0496090c67f4115932e24241d6898c81b70c7415082a7094215cc171833d07060df419381b109ce135c0c682f5022a114405f80db085d061e0c3834088af339461180a917bd061e25a802b0c160b8c0c385e30bba1412218c911041a24120c3c02b05c6138c30582fd02e60ea422b84310a4214cc0c382ac88af0c8c0a2443180560a9c150838f096a182c17e817104ee0324476825f0bfe14cc077845507cf377c30086cd0d9e19ec3788d6b0ef22e3447788c716a222f21f1c08709090f860a58577182a283c69a43d988ae0f9c1f1414b829634da1e8cbef19820d7c662430385a20c0a18fc411080e0c1e06b8df2858f28dc2af8a30858b03e427c425793b6095c4e842bf89420c74275856284330aac05a84fa842717a4163821310ba082c4cf42138432084a134c8f913ed08b66188c5b18ce2eac3508c2c8303305c5d08c1518162fac2548025030108865de81dd190d01de0198077097106760ce8c4d049634120cec23f048231da08fc11f021214c4110403b860e00ea0b7c399057e14da01dcccf199a2eec64e8cad190a330c66284a9007606b428f84b3063d0386321864c808312c402040b788f2058a02bc3ef198d01065378df301a209d2015c02b00ae158c05b8057146e00ac01c846b086226941618109090212447218aa4807300cc07e80ff158a035c2e1847a805702dc0c4805704d205bc20680b708d6104402b847f076628dc27385a509ae1ab424883cb14be0624051822d13da042401481550aea03840e981b103d20bfc2288039033a00ac5ee8d4f152634da015c02b194a2f4c6498cf5023207fc1218892805700ac25686d900821a445da82c517b506766348c5b18ce2eac254804081c30aa42b380e104e900a60148ccf0b46333466088a3195905be05b8a370312015c019856104d2050607d80d7080e170c23f40b780ae02dc2b180b7045a015c13b8141091226941ec813b06de0f4444b819d07c2168c61c8ccf199a2eec66085f3095204640b78cc887b30f6416c87110e2614c408443d9912e047c61c8bbb01d2046447288e907b22262244c0b708630ac415581e90add050605b822d00ae00cc03b80ff01a6035c0a088730f1a0c2624885c308f61bda0a0c0ff01aa0aac06fc3af085d02de02b80b701be0c240a085490afe160455c826902ee18ba133c22304cd09a618e84a109d5037e05b822d00ae09dc18484a109ce135c1b783d108221154206813b13da09a41a0833d071e0ea416d8323133a16cc06f818f1afe29da1e8c1fb06820cf41d483230f150c2605b8341067a0ea419383d0816f015c05b81410afe16042f781f5861207d20a0c22302820ac41558491096206c40f4865c83eb00240fa8afb08621222133c1410343150c15540b78bda08b402b81a1036210342088443016d068620684110796048c15882a90aea094c4cc810913da33346608ccf195a168c25481a081c306cc005840d01c2099c18e88168bdb015c019807714de03ec06880d7080e124431f85ed055518fe13a85db0d3108b602b822d1572393a116c0570c7e08b425082eb0a2705f40ba815a845b06a4289416785620aac0d881e902ce08b231fc077157208121c1c34107060cf2289c5130681129625282048abf03dc07c855e816f0d0419e80b70751141628283408c0f325c5ec8d33194e1a846a544b9840a0b7410185e30bba026c06a864a83931294180405789c6072415580570bfe062425c407180e21d020e4c63f03d20a940d881c90adf1954217422d85ba080c0c1822d0135072627184b10cd2072451b8a5f1c1209d44f6855b081a1704204455b93da2abc30380048393072447988f70ab60d020e4c34105ce0ea419e837d07060c9c2b781c907a206a2334c4e309620c2c10181830136182413a463f89c60b9c15884b989720cf22adc2e709621416282833c8a2722bc66a42bb9bde153a028c26304ca0aec0a9805089d7144c2a7430985c60b9408442d785ae19a203cc55b00f10b5627584ed126218fc16a89ae858b1b941844237903a0b1416988c882d30b3416288d6824b35f4084c12502d2042411b4125821204940b4466f9aee36cc204424d876e10ac1264669859a23fa330cd870cfe38b21e8c0f901ee0dcc1e8465f81320e3232ec25d04e902de35683d0813b0b6c01fc0b7086600fa04cc099013914160c6850500a9040e2ea81028cb7175426140878ba6021a24ac49505e5196644d8a3e8caf03341cc41598b2a10820a5c14b182d055e0ac815700a119561d786518be6369a327c70d0a62369a0cec82b13b60e7c0ce463d801a3b0a088c0750221170e18e83e5892209e21e8c32707060df41e8419d905627444c889db033a18f21efc3df07c914ce2ff82bf0b85018650480610a660dba15dc051057609ea326c2b704e912162e185dd0909192663e8143184d0f5e2ee83d68c8f36a42e343e193c6) (q (ReplayFast.packedGroup 6 0x916040880f0bf501de122807684af0ea424c83f11706095c65b435b863a12442534355848623b410080c8838f071c025423b84762daa098c233026208c2120ccb1197e090465543218ca236aa124cc7306b62fa2122c249188e09146674249848e092461c42ff973628820b3ca3913a504ce51082d908de2c0a03bccb1197e092c61b4057804600ec16882771bda089c1508de302e238240b981f70c16138c17180770c06015a03bc14507ae17240f3405784be085403b805708aa0cc41f1407791da0f9c064403b80460b44724843b0076391c2488ab900ee38cc68e8d6f0ba61084095c215075901e6194841c80770b440118e49087600d400280fb00320344069812b09ce170c6d18ded044e07bc03b82a100760cfc0998323093201e40a58e5708ad01e624c80811cae01e2099c133027f086c06441338c0608b201dc035000a139c6d180fb08761244068838f06620ea420f8371045a085401d412b85a2008c724843b05c6138c04381030c16160c1aa815905fa05d41d68207042904a619284ff07090266095807480df0b9c132818c80470b4419084e7157212440118167027e09dc0b180371bda089c0f78e19054a0e4c2058db31b460424037821b0132051c2d187f8813307ec407805908560bfa037c38f07520cc41798371026600ec72b812880470b4419084e709ae128455c8491081e0f640b3813f006e37b411381ef1c32222c15283cb0046144c1b786ef046212640378cc680470fa434c80990466008a207c2d10642139c26b84a1157212441ec8167027e00dc6f68227054a0e4c40783e90a260dbc377823107df126402c43e98d32026411980588643059c271832087b30b440b3813f148a2694755863309220ebe1e08513075d026634c809909310eee5df8bc317620d1c5db43af806e0e5634c82f28717006407183bb06a90d766578ce7188233a46638bf5193e0acc0a185771259008e6578ce7191233a45e0851f09660774011433b99a224aa04cc099061e1bba0b3c2b104ee0b4409f838102ce07a4155803703de0e2c25084e715721244173839506760cfc1ae8da7119a0ebc2b8832b07b227b21aec2d1027e0e040b381e9055607bc13b80370716124455c84e709420e5419d82e706ba097c132864100b10cee13b833b06620ea4059851307190e561738a2103f60e5419f842d103623341d78571065608d41ecc18d073f38ac00e439586762e5a1c5c4e3016e16dc1c580b304be23b4064839f07de086a059c38f11da032412184ed092a02cc20b438b89c616dc409407988ae01e21c0ce1905a10d7631084e681572f140558bf686770cc435d413f827e375a179c3310cbe0ea212cc56904b104fe168813f09ce135c250803507160b4409f84e71b46392421d849115720e0417981091ade0f04037c6ef093201bc67442f397de332c1b08cc484a70eb46b78109199a333c22e8cca80df32bc66d8ce3193e0904037413f85a200d418c84e30b0a392408185ab07020f2c21d81d304ee0aac19d825305ce369c1ae800501aa191c1ca81ef1ade020c09f85f1075a35cc0b0818f07b20e3c06488ed048613b4179871709990f6606488ed04860e7c1008bc119d2339c2bb86b50d6d0eb61d683c1866210a21d6c6ef093217e20e8c30103a10e2e002836f15290e06168838109ce00d418c81e9072610ec724838b0f1a111445c8d1d1be50e2e0fd82ab1442369c5cb438185a200d418c84e30b0a3924081843b0556369c19d835d01aa0e540aa435d85ce021c13a817b02e6060c0b080be86770aac6b681c502df021c0b742d782062ae20cdc0d101ee0b5a094c29b03f627cc0cd812913c216444fc432781320e2a086c10d04bd0c261bc827885ff1264335881a842b090c064821511d90bd624c83230c0506660cc891e85af0aac0028b3080cf019c01742d1805200bc0f780288333242448d886b0332245a167c8b10fbe085444942af9442203c29e829b855e1faa101cc5b02322f4a0fbc20303ee08120a5c14b030d090e5c78779114108b612f825b0071086e1ae829a841f02a45ea41f99716104203cc823105220944188079105d067647e8969067625820c3c80710ca2adc41d414b88660eb2060c87510da21c4060886882831fdc30d87fb01821ffa074cc7508ae03a202cc19d18c2351c1218cfa8073103c4a982cd125900ae2cf8b9d028e078c3244029805600a46ee85d10ba60894250831d0dba0b8c15f8db11b5e297c51b849101220b0c01c8059055a06cc0e6800f167901662358ddd0ba228dc1618daf0dba089405181e903620bfc34c8639166a118408a83d900b229cc219840f128900e60158029146e089417182bf006600e41638140822b181c37b40e78866229a06dc6991be500a6014802b05c60afc1a0802b00520b8c1d4833d0bfe0e0421b839880530d040c3802b0752036c01482a31bae06cc00780e70b9a07e45cc8349085d039e18e83a91ba206cc00581cd001e128411a83af01ce38cc14186f481cf06cc00784a1046a0ea46e884910a1e23b412f80c905ae086c10785a28053036c1d4818709420c74015833d06460df46c3832700560ab430782fd031e38cc1d489cd071e12841188dd701ce0f2c20884550366007c08a822d0296083c014837b1746090c36c84ad191634041688bc6841f092c16784c68297) (ReplayFast.packedGroup 6 0x171401f80d5124e10741a684231432347201fc51509c207bc07c8373058a03dc1c781eb011a02640a18d6f00c2115423a813504be04340648243042200fa046ca3f030a11d46b282951bea156412f80c90486084446b846704d205a4687407f823e03e407b82cb0a2a1384011833d00fe19fc194832b055607440f8407f823e03e407b82cb0746145428b838f09c2008c25e81a5098a09dc15582e7096213ec12e82751b52296c203845502ae01fc19e831b0192090c167821111ae17dc21e819f01190b3e21e819f05b613c44da88d684bb097415c8d1c85232454166890a8417082c169882084d72034413820b1029092e28b8515074613ec13586d3021d02ae14284db04962ea40548be48137115c04d80aa820b04145ec428d85a613ba0f3c9970422275a08fc2cb023e008c0f382b11c6a05d46f082ad0c9e10ba145c20d1211079e08f82cb09c2008c53e8e1909060cf428b851505160b8c71a8173085e03541df832903ce19140ac428b8596047c0f484e100460aac2db842e823f0b2c08f802f1c32030c72283210979047e165802303623864146853f051603f408f428b946a14ec1488163050611ec217832905161082148c2cf085d0a3670c81b10a7e138428b851507460bb402f833505220bbc08fce430902047c1ef8c651a1e046c14642ef850609540bb8145085d0a4631e8ea906a60a4421742ed81860cf40d28e2f0982035419083bf03a10b866fa8d0e859f18f475484d48597008c00b41058152304a011c1050046161c164cded05a1008e2c382a7004604162708104818f138c06342b5859625d2159c36d0b110abe0b48433085628120b5c4ab02d50a4e2438239073a0a22148c111083d09ce49a82cb13ed09c632c856b061e0c9c1708183071508ae115839e84db144c04c425784ba033a123c46318b509162a585b90b7a195a118c2bb0211047e07e811e845301ac0368ca88087138c2df8042843b009418140798ada01e2100c3870b3107de14782ee834b1b9c0f8416780d20d020a1c25d06cd04ce265836e822305ec0c18110821f12c402c40ff838a130a073c37302c1037604c80ad81f203dc00e409b815e02b45d2408390aa32da02cc25d04e1015e0f68340807708cc11880dd1c1100de04d82ea802f005c02b808305a2139c26b836f1572008c0d2803b1c420b8c24884a114fa089c70c803702c6144c1418e3304aa0ebc1f9827b0ba608a426a849900b2097a041c01700ae139c26b836f1c062ae424884a101ce2a5407f81330102203c041810f1c92134a07fc0570942005c27384d706de039c54a80331c06036c6e880ff097104ce70181331ade050c17f829b055e119c69441438482043403a83c11ae104ce7248855021b09041e88247098d039e70184a102c6144c22a82eb02660a44407810d01cd04ce701821c821f32c465f8cbb0b5a043a073c2db0592263c0738826825727044d48ad31141020e040808308ce043e21988b4821b288c268808308aa058a073c4ed1b01020e14880811446059c0cf850d1b0215e42e584ed04fa265a02bc01700ae391c011405780ae374400b808305f6036c0738dd700661a9425c8a0901ff01a41d484990832342c6518cf11ae20acc41240e785f602dc70c825681b70a743528df480af005c17d80571b7621042fd40d58ba6165203ac39d1445015e00b808305f6138c03a8ded1c3211e405b80f70206021c68e83fb0de6108412f878d1a3a35bc1d68d73147e05840bb80571af61514139814301e206d42f8835480af0904504823501e2090c47680c900ae09ca03ac01705f6091400b82fb09c601d4019885505f6035404182fb08f2156c68e85590a8a35ea06ac0ff01aa03442a28df5048101d617d8077016e0bfc0994057836a17c4100402988ca224c45882010fbd005e03a80e700ae0c7425084e709ae37b40d9802f1bae00a4005800f05ee0be40b881750ba60b0c175810f039a005c0ed8a2d09be0a7c03b84330be9015e073805713f501d6073807505a200ec02b82a10922128455c84e709ae04c40a681ef0362089c70c81f701b6043419f82f500b104361c782f3072a052c31c8e570115036e040829101b60a4c1ae40db85e60cc4086407581ce0bdc0b882f90ba20b0c4fd8491036209b425085d50ba605d40b9807501b601dc15a827102561bbc1f742b5894204c411a84c90429036e040829101b60f0411c40db8522036c138812b0bca0a4e21982ce82570ea4291838d158607c206dc23513da1824389845a80eb0bdc0ba817100ea0be42ea85d10ba627ec07e80fb01b6035c18f84d5025509b607382f90baa0bb417b40e78046039c6f6802f1bae12d40918077052601ea11cc23910a1094e2e685651c1108e62bd857d1abd050e25882b5061e071419284c281cf050c01180e70d4a08740d881a90046039c35282e708be00146f980bf04da006406980d1014201a40e28239057a15141c18399061e042426c8e4906b6121c5108252870b11a422c894e86e3132c16141438046039c352824481cf008c0d880e700f6050c10ec85500ed050e03d8df5000a2154120407b9bea0a44407819917da11a403d82db104d039e6fa8dd10752126460280e71ae229bc5c140e79bea342c65b808101ce31540a184170ff2087448f40e79946342c0028df319e2034c15982bd01cd)))) (q (q (ReplayFast.packedGroup 6 0x452015c5750a0e00ac151810907a201a44d3824d053d00ae283804f0056119c1db402b80e60cf418d86f7005616bc148820d028100ae249802b0515020600181b3003e00346f68a7d03ea138423f85cd06820cf428b8515074606544fa866109e60c4425f84a5092e12bc2c6857506820e3c22a83cb0a0e14e402782a3024e0f44034829f033a150434a83b6809f0d041d1838f0a0e0aa471a818f009e0a7c040824d033902062c78907056a25a2027c04f00e70f44034c06917b6075c64c4069862a0764649404f867a0c6c1a0838f009e16bc060858f08562532027c493002e0834011c94b062a088200bc58f132d000e011800309ca005a025c635038a1e3a01fc2bd0c860e5a01cce5910f500ae0158b9d009e394a00ac44f07a6112c039838906a5000e165803f0a7e29f4165803f0c22398c29f811f09c2008c00182ad1bae37b41a08b35081a145423f844109f5000e165803f0a7e38d40b981710c22398c08f84e100460a8421a8039036207a4001804b1ce224f419f83750c4a111c161893f002a08bc320835c80970c4c71a81751bc205cc3088e6305c60e3c28a8331028a012c04080f1035e0ec4034813081030b8c0a6808104be052c045825b08ce11a44a9408188aa11fc02485db08a20d0c121836b0d461aa441b843c80071844171833d06820c7c20680a70a2a11fc2208003052d00e6165803f0c2210d429f82a11c6a05cc0b88e63023e0f2c270802308be001c1a98df314de07a406b814d061a0564738838f00721004198844d1cae01de116807e80730f2c19e832f095e097c0a58039045a0f8201cc03907a206041bd835f041d01a62d3847e807f00fc017803f023e0b2c2708023056201a403acded068101a61d186db06621984061404980aa130c1c3404180ee020201fc2cb011224f429d808d0082047c01f802300920ccc03481ef052602040f582df0a6a049411d40698a76102c20e845508fe07bc0268293010201dc0f586250b9a2eb428c81090be2043403a8068809302240468041023e00fc18b82cb09c2008c19f80ab07e60124155867f0192086c04d825f1ca6164c2198b5e809313840f882930092130404083cf0f1e026c144823a81570224165833f011a010408f803f062e1384011840b08fe0124155867f0b9a042409f404983e20a4c024808106f20fac069810f043601d421c87f081130234020811f007e0c5c16584e10046145c28a83a3066e0cc4055847f147e102c04482ab05ce12c409e8311038a0b7a044c4e10112035424540ab8a2a145c2708023069a022415584b109f603fc1c3408d807e047c020816307e60a0c165808d0a76008c05581ef0842097c5b48df5026902ae01f811f0082058c1f982830596023429d8421127a008c1b7825f027e0abc11b408d823e01040b1803f07e60a0c18b82cb09c2008c28b8515066e0cc40ac80d10113138401181f1011237d412f807701560322044c1c50495010601f811f08020b2c02083fb062e023449e853b08be001c07d800503520f4c332830d0a6e146418885d90252022405081c11759023601f811f08020b2c020893d07f603dc2e38d6f011a0ccc2e28757147e0262046c11f007e0fec16580410a76100468e8421127a171c011836f027e04ac046825e8257026c064410f84720204069821b1446342a069c237107e2194512828f083101fe67f8d491a760d1c64b404180460b2c08f803f062e0e8c19b833100fe0e3c270800701f600141a980d300820af408740418556089c020410f8212043c2438df501020a140c3407f8a2a145c20083fb09c234740ac80f7080234746b7807f030a04b40778941038e007203fc4011a3a03dc270807f01a30aac17384b10bbe089c13a408d846e05a422c842b140501fe0f881b500120c0414c85451bea097c12080c904860a1426d8211179a16b446b403f8596047c01f833901a201fc1658023023e034459a840d025600fc1a0805f0672144428c86ad0b8a38ac08489ed03de0232068c12b059600fc1a0806500be24f429d8339023e008c00380fb02da001406980d1033614dc1608b31062204246fa8293064a3814685412b859600fc1a08339023e008c0958b35081a11d409c807f850201fa09cc53b14b60a0c59882ab1bea097c09ac641170504ae165803f0682017c49e853b0672047c27080ad02560ca4191867f0bc20c4451f83b5127e14dc0c18941141104ae08f82cb007e0d0402f80ad009a14ec19c80230a22146416285f11c5629f40f5812b08aa101c68e89ed166237d41b1412b84be01a403a859b021a08dc1ce8746821b323465081ff048501a611c812b03fa288c0cf848d0d961b3c37e863b0d8a28944fe883f1d4100fe01f82cb0a2a145c08f84e1004601a459a840d08fe1ab422083b9076613ec11982ab02720424046c23b04bd01a61d1800706a601a419e808d01f303541df8df280d3117c0038065066a0d640b681f90d3211fc2ed830900d2130a046c4bd034a018602082aa807f047c16584e1007e0a0c03080d50502108c03fc3290621018616584e10746047c011803f166a11d42898283081a145428b8a5b00c2017c032825502ee14b418882eb00fe07b474782aa80ff097c03b823b0192090c0b4814f04223a6a030c4bd0342069201fc2cb0746047c270802301ee03e403f805f066a) (q (ReplayFast.packedGroup 6 0x7cc6ba859d003d003614e85588017000c01480eb001a002c0118015003a1a940d88563020e15240e4840502fa060c6f883c68053002c0118015003a003400181b11ba212842b182dd006e07ac45c81a4803b000c00e8d95000600342b180030046152400e8403006606ec0058015001a0c7424884e70052159c0e18059005a29ba014c3cd1be202c409880291b46017c015802d9ade0372015c0fb1cae042445c878d199500a628481f0803b000c00e800b0362065c0b1800d002a03ac24884a1063a139c30c83cd09ae02c401485670bae070c02c8e57045604240234029816204c46d18109009d007600680030ac6000c0068619002a002c05884e709ae128418e8491079606c4015813b0506058c099885b088a007409889a30ace175c12b8b69018a17c40da8167071e00a43c68465199a33040b58c38805300b42328237005100b6407829b059a0b4c23b402b801606c4001800d0c32139c26b84a10922005401581310ace175c0e1822b134627b430f402b8c3202c418e84e70922368c084802b0a1207c402f802d094e013e72b80479a1e332c632811b03f500b630c831d09220076015850903e2017c00e402b8ace0162011c00d0c32000a005c00d005e37b425a80030366003c0058ded1bae00bc00a800d063a073424886190ac602c4091802301620a0c06781f309a5008e058846506820cf41c783a906460d242e68109053e0754658401f83b607941ed8970803b0fd4184847f050609b400e40178ba6196a00ac00d00060b442b180eb09220ffc202831d057e0f34171817f02ee0b940ad801e801b005400684e1000603b42aa401580561384011831700060fe41ff800d01da153c29380151b2a14fc00b854f0a7e07c40da82bb02c60024084804f032a086c511402b9bda008e00684e10006008c015805f00ca03b42a785290a4e011c20180150a9e1494111853f03d600b41378df4805b153c29f804f005a05dc0ca8362809f395c1188d0e808f0034270802b0006008c0f580ed0a7e153c292822304de37d415d8047009e08c4141893f0c8233c462a823f04bd013e6838d0b06ca2ffa023c54f0a4e14941c785170a2a065419a850102a605dc593815b045900ae001800d005e008e06181b50012008c18881950681008e260833c803b0dcc26740178a9e149411181eb0576058c13781091cae0b82006c003003a06ec6ca80230c1a10d4006898106820ce427a84a3029221cc336400d8046183421a8003003a06ec270800d0aa603f431e851b0a4e0d4c0bf81770e7611ec0b0400d8006008c00e81bb09c20e4403c8403079614541c7800d013e35dc3068435054e365407282770a7229f401981e9094a0cf418d832d007e00ac05680e71ade02640c781770686125c2c68017008e013c02b8bef06d2330202bc37b06d22e8460a8beb09560872027c49304a219d4343827d0d1a235a023c047009e119c46b8db90d121abc1bb8a290856237a027c49302d209f441e4047808e119c0f388d702d208444d0404788ce1fcc41a828d11ad005e00b8ccb020a181a00bc0170b1e08dc0b486288057001c0d481f5014202fa011c003003a365400684e10906153c29385170a2a065427d8ebe803f042472b8b4a803b0034001801d003e15fc30680231c32120a011c5530a4e145428d815302ee29f470c815b03e9007e00e85550005007600e801f0946260200fc00d003a1384001854f1c8214a400f8ab509c2003400e893d000614ec2a78e41003e008c1ff8529062e00540f4802b1cae057c133402b862e000c1ff83cb0006153c29482230556099c070815f0212032403f8d4519960ccc0578bd88047153c29482231c820d0419c805700ca099c15582b702e6060c089810b008e38841a4834b144d007e2948e351cc61844738817102e610d4312815916220ffc6e08e570c82339200ec00d04ee13840018539071e145c28a83a3004600ac1c8809f054e064425f833506620cb40d884a5003a10243378163007e07d45b88109092e045c2c68449003e164c72986050b2e10ac101885913720da4178401f809e332a00ec391065a15242bf82770a72115442d8069069e11fc097862f050609b40c78177003a125c071858d043e163c46b82db0c0a123436686c90cf61aa400f82111336271c4dc401f90be2084491884e802f163c00b89d7003e20d2034c4550afe09dc29c84751b6a07d45b88109092e16342c785b080573b04279402383d2003200fc21105b500366eb84e100060034731801f0aaa154c4948a5702ca1834293852b09ba008c0158519146a13dc27e80479b4e011a011ca571cb623d4015833e803f000c270800d1cc60ac4306854906ea0e8c2bf84a3072200bc757849700e60b7c25f82050662058c2c6860d09c215241ba838f072212bc2ba83cb08aa11d415c85a91cc609dc2838539036638fc00f818f004601a41e889a70aae15040fb83b680d301a416d854080d312ec4d34023805e008c03480750102085c106858f13550206105858f108d01d600b820d04d501ce260833d07fe058a006c02f001a000c03a802b8aa6149c2aa860d0a2a146c0798eac801b29f46f683410102000c0d9801f001e00346f68a7d03ea0f2c2708539071e145c28a83a3032a13cc1a98311092e12bc19e84090b1a198419483c9094a1734015404f820a) (ReplayFast.packedGroup 6 0x19c5d5805118ba00f45f38021186201ac05180530c4e18b431586310c2e1bb431b86970dd601f40218e190796319c33b8c6307e60fe4632802308e215dc38c404380062f9c0338bab0aba316c12383690e961244021802280a3000c03380bd17ce2eac2ae8c390662319c62d824703c60da424885ab0086109c011404f8006019c0c4403180621242003cded000d01360bd8173030603641318e09045d00262e0800880871704632403f8126082201bc5c100c5009604982ea804700c402182d1009e2ebc6238c5903be010c6378025006232045f48c33015206b403586a1009a30bc1af836918e631fc24880230b7616fc4fd80cd073200fc638803d0cce00dc5498413018a0eac1e583c318f500fe26c837d007e000a021c043009e2eba021cc4717d232040288c7304920d8463b8c7f008602a401081e30cce10544458c7a80a33204054802103c600c424884d9009a0cc46388667082638640018585044a00242e7815505ae081a026c04d00a1010e1988c708033136421f86d706fe00640c585bf0a2e1242020c0430139001600282b0807f15746fa829d09f606f45874009801216ec2df80cd08f2019c2718399005600fc717833d005a03e4140403f88e6002402f803f00560e9451f85bb0b7e03341cc861514ba11e4033831708020cc44938ded0aba05540df81bd1bea01740208287087a0d141a8404184be054421c8b55085609ca01fc05f0c2a16fc00485bb019a019c1cc85fb017a297c1d2893f1c5a0cf420080408053019c01f40098012019c19f838f0b7e018402f84e3056611e41128b7108e61154033855d074a297c51b8a3b06ce382438381db0052123436486bf123227cc10982da80c708942df803e80c3019c023cb09002f0624002400980be2c246eb85bf00be297430a829d08f2019c00b8331081a018417280091676293c593866303ba011c13f406189c610342df85bb03720e643c782810092097a02fc5bf00ce089401f403581e200d202ec3a11c11016630e841c80af157407e801b0ac5014605e8002809f019c00140498476011e0bc8b6f18b1006e001801b004f11ac0d1806300ba095200dc00300ce000c00d85bf004d006e02480f50006006c0d184e5008e0b4427180b914be06246b785bb0066375c04b81f10a8a0f52024c2c70005011e00180471c9202ec5628337146d011e0018513016e3ad44c5404388b20d444ea85ea807f00fc00281b7056100fe1738eab055500e61a780a4806b014425b40318aba000a015ce5f002f00bc05e401187ee3aa2007c05504ca06ba003c4e505a1001605e855d000a0b1c1c04005802e00142ae8e7f000e03f422f83cb03d200cc6f98a6f146e0b4401f8e4901ae0e941988a45001e06440638010804f068c51b81608023395c084807e800b02f41c780170aba28dc52f82d11c922b8421d80350662107c1e58ac508be00140f4803f002208942718060802315740088076803b098425b401783d2074c2ae80a3017a28dc52f838f00560b1c00e833100621244273831d0b4a005c100840b1cae27b40138109034e370c17e85d3084608b2013cc6517b2325c6098cff1a76009c0d58229019600da018c0bd003a0cc40158a5f03d2089401880870206102c04284c303d2138c0c94031817a0b1c1128b7106620e941c78a5f146e07a40e9855d014611542dd85bf08e628fc27180390b0a28ec16182ab096213ec13a84e9161e08d419d80c517de32145dd8cc5198600c40d5806d006d00e62df85bb03d2138c2c28a3b043100762ae82d0802f11fc1f9820107da005c2ed801c806f0c1401e858a806300840138ba6805b0e94573402b8aba0e02014c5fd0c022622011c5c10085007622985dd0091005606a842480230c7424883cd1cad003e0e5844c801b06341cd400b869e0442001c0030016003400a8e19001e000c00584e30b7216f4006801113f6036c00a85510b820ba421b850309ca0ea41b14015848a152c16e401180220db40ae400f8016000c27282d10b720034271849f001e0054155830b037a194c06f40158006002c6ca800d05d216f42dc84e50b82391c17e817102ea0bac2a58529086e0c642278cd50a0600c4230849901d1003e27282d1001e0c2c70c400f8b72138c24f82ac801b000c00584e309ca170400681b1001e27ec00a8d951c32153420d82450a960fe40f8802900be0ccc19b8df5007609c400e8082802b002c00784e3002a007e1b688e0802b002c00789fb001a06c400184e309ca170400a848f0052008c2a885290a5637d400f8259085d007e0b181cf08b60b6400f40298362138c2588b6904de050c08582531345008e2a5841b13f6170401d8df500460ff403c82150ab1008e6fa816300f6007c05a84bf0429007e6558cb1047e30da00ec129093100562de85b909c613940f881b5048a00240b28504801f0034001800b0b7a16e427184e50b8209dc1688a7d1b2a38640b1854d08360fe403c800f05560b9c31181b9016a02cc19f400f8016138c00184e505a2386420d83f900f2152c2a683cb1b2a00340f48a7d0b7a16e42e082e3054206e401d8163042a051c1dd80390232310c61e8c2b068e30d2006c00b09c613940018dd7059227ec09181b3001e37b42e089fb005e16f42dc800d0a9a00442a380cd08da0f1400a862306ae3a6200ac9fb005e))) (q (ReplayFast.packedGroup 5 0x1e00180070dba000c1688067001e001430c4007800a001c30986190052000a003c003002a00162718007000a014c0088a44800b002c001822500ce001400880078016138c001822500ce003400382450a9a0aac52f8542801b002c168800300ce003a005c00b001a0046271800300c6019c0278a5f1c320cf400983990a5201542928421008900360058e19002e000c004808709c6007c0058011044a019c027852f067a0ca41cc8a5f084200341de823d0071005e271801f085e002e00884e30006006c1128067009e00241c7801706620c5c00f8019010e040c2058e4f001628dc52f80211c120074023804b0a8a093c02481988017108c030800a804305540a3401d8bd211942fd887a8033091424d40178822004c20d401189c6000c00d822500ce00241c78a3700220cc46ca843b00b2040c0808e4f0b0e2dc40aa824311da17ec276838519a10046001806714be138c00480110732387c009801f00360c7c217401380ce018c2dc80428023138c24e80110836015a008c49d003629bc183816e8013000c0088013002e002407e40178006019c009801109020fdc23f831d146e0f92009c0110006019c00985c1092211fc18e848107ea28dc13c40138006019c1d280170b7e16ec00484e31c32010c00e80190e82297c00981590059007600b800300ce16fc2dd80091c32010c1cc801108fa0e9451b812100460ef4022833c802f000c033801108fe0c742408017006228dc1004017802211fc00e80030b9a0e9400b8aa308aa0e3c22186c31cca12845b88067004a06940108b6d05aa142c2c381e0804300841e883dd023610e200ec4d709cd005e008800300ce0b4400b83ff001d005e01b84808023000c00d831d03460e9403380b9146e02440478071002e02b423d8033002209e200bc0270005005627384d700ce2ae41688051001f005c6f6400d8f1e1512003c01d02e605c411282770a5617042de85b900760094161826500de27b4548800f001a0054187802b071e001c152803e803b1574295801d0b8216f42dc803500be0134132806f001a00f401782c313da2a4400a802b0b720b0c1c782250aba09dc1688e19000e153401fc0b5008100be0be805d146e016c017401d807e024c00e4035861e025401a404380860cf2031c5bd0a2e139a030c34d0631013e1d28002809b013c0264019809e0062002c04f000901660278058801f013c0074035809e00d2006c04f0019017e027813680bb013c13d4055809e16d2029c04f0a39014602784968087013c0dc403d809e0152011c04f161e04f2010c0030aba019c5d580211872077c0eb8c51185a089c16840218006) (q (ReplayFast.packedGroup 2 0x157405e800d0016001c0018005063a019c0048a3709220dc41d38ac50212395c6658bd91a7e304c68781df023a0d7c0008d330b0e189c19880eb1a96185c69d86771a910036003800300ce0024002800b0c260c742508025146e2ae42488ac501de0e9c0848e571996343c6fa89b702a9002e0038aa30005) (ReplayFast.packedGroup 0 0x300ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22559 : (runProg 6 (evenMask 217) (s22559,get4 s22559 0) p22559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h48 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s22559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1154,Z5692,Z1154,Z1154⟩,⟨Z2180,(R Z6972 u70 70),Z2180,Z2180⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z302 15),(R (R Z4923 u76 76) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1399,(R (R Z6058 u70 70) u94 94),Z1399,Z1399⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7171 u116 116),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3595⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5062,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1659,(R Z6366 u88 88),Z1659,Z1659⟩,⟨(R u127 Z2850 127),(R (R Z7585 u94 94) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3854⟩,⟨⟨(R u79 Z750 79),Z5267,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2009,Z6632,Z2009,Z2009⟩,Z3110,(R Z4380 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4812,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1236,Z5750,Z1236,Z1236⟩,⟨(R Z2238 u108 108),(R Z7016 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3326⟩,⟨⟨Z349,(R Z4964 u76 76),Z349,Z349⟩,⟨Z1425,Z6120,Z1425,Z1425⟩,⟨(R u113 Z2534 113),(R (R Z7423 u85 85) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3651⟩,⟨⟨Z618,(R Z5113 u90 90),Z618,Z618⟩,⟨(R Z1789 u36 36),Z6428,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2929 49),Z7666,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3980⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5453,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u48 Z2050 48),(R (R Z6720 u70 70) u94 94),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u127 Z3163 127),Z4472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4853,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1295,Z5960,Z1295,Z1295⟩,⟨Z2327,(R Z7088 u88 88),Z2327,Z2327⟩,Z3417⟩,⟨⟨(R Z404 u88 88),(R Z4995 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1496 u94 94),Z6168,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),(R (R Z7512 u88 88) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3735⟩,⟨⟨Z682,Z5173,Z682,Z682⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6494 u94 94),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2984,(R (R Z7709 u94 94) u116 116),Z2984,Z2984⟩,(R Z4069 u76 76)⟩,⟨⟨Z950,Z5508,Z950,Z950⟩,⟨Z2130,(R Z6799 u88 88),Z2130,Z2130⟩,(R u118 Z3220 118),Z4648⟩⟩,⟨⟨⟨Z179,Z4901,Z179,Z179⟩,⟨Z1369,Z6000,Z1369,Z1369⟩,⟨(R u48 (R u38 Z2359 38) 48),(R Z7121 u94 94),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,Z3510⟩,⟨⟨(R u65 Z452 65),(R Z5036 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6278,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z7545 u88 88),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3774⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5223 u90 90),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u38 Z1933 38),Z6566,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z3045 127),Z7839,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4136 u90 90)⟩,⟨⟨Z988,(R Z5575 u90 90),Z988,Z988⟩,⟨(R u44 Z2148 44),Z6880,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3256 127),(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1180 u88 88),Z5700,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2184 u108 108),(R Z6981 u70 70),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z315 15),(R Z4930 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1403,(R Z6066 u70 70),Z1403,Z1403⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z7313 u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3618⟩,⟨⟨(R u15 Z531 15),(R Z5088 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6378 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2878,(R Z7634 u94 94),Z2878,Z2878⟩,Z3873⟩,⟨⟨(R u79 Z754 79),Z5310,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2027,(R Z6644 u116 116),Z2027,Z2027⟩,(R (R Z3122 u108 108) u116 116),(R Z4412 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4818 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1260,Z5827,Z1260,Z1260⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z7033 u70 70),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3352⟩,⟨⟨Z365,(R (R Z4968 u76 76) u90 90),Z365,Z365⟩,⟨(R (R Z1441 u76 76) u90 90),Z6134,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),(R Z7464 u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3680⟩,⟨⟨(R u79 Z645 79),Z5127,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1799 100),(R Z6452 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2946 113),Z7684,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4008⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5462,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6736,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3175,Z4508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R Z5976 u88 88),Z1304,Z1304⟩,⟨Z2338,Z7095,Z2338,Z2338⟩,Z3451⟩,⟨⟨(R u1 Z411 1),(R Z5001 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1504,Z6242,Z1504,Z1504⟩,⟨Z2669,(R (R Z7516 u88 88) u94 94),Z2669,Z2669⟩,Z3758⟩,⟨⟨Z691,Z5178,Z691,Z691⟩,⟨Z1885,(R Z6512 u94 94),Z1885,Z1885⟩,⟨Z2994,(R Z7719 u94 94),Z2994,Z2994⟩,(R Z4076 u76 76)⟩,⟨⟨(R Z964 u81 81),(R Z5521 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2135,(R Z6818 u94 94),Z2135,Z2135⟩,(R u63 Z3237 63),Z4688⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4906 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1376,Z6016,Z1376,Z1376⟩,⟨(R u48 (R u38 Z2363 38) 48),(R Z7127 u94 94),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,Z3525⟩,⟨⟨Z472,(R Z5041 u76 76),Z472,Z472⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6290,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R Z7551 u88 88),Z2806,Z2806⟩,Z3799⟩,⟨⟨(R u15 Z728 15),(R Z5234 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1942 38),Z6586,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3056 127),Z4168⟩,⟨⟨(R u82 Z998 82),(R Z5586 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u44 Z2152 44),(R Z6900 u70 70),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3260 127),(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4781,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1190,Z5735,Z1190,Z1190⟩,⟨(R Z2188 u108 108),(R (R Z6986 u70 70) u94 94),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z331 79),(R Z4936 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1407,(R Z6080 u70 70),Z1407,Z1407⟩,⟨(R u49 Z2510 49),(R Z7340 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3633⟩,⟨⟨(R u79 Z556 79),Z5099,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6398 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2884,(R (R Z7640 u94 94) u116 116),Z2884,Z2884⟩,Z3879⟩,⟨⟨(R u15 Z760 15),(R Z5424 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6670,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,(R u63 Z3128 63),(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4823 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5855,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R (R Z7071 u85 85) u94 94),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,Z3359⟩,⟨⟨Z375,(R (R Z4976 u76 76) u90 90),Z375,Z375⟩,⟨(R (R Z1446 u76 76) u90 90),Z6144,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2597 49),(R (R Z7501 u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3688⟩,⟨⟨(R u79 Z656 79),Z5140,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1845 100),Z6460,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2955 113),(R Z7691 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4032⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5491,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2107,(R Z6765 u88 88),Z2107,Z2107⟩,(R Z3199 u54 54),Z4532⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4886,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1314 u18 18),Z5984,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2345,(R Z7107 u94 94),Z2345,Z2345⟩,Z3458⟩,⟨⟨(R u65 Z434 65),(R Z5007 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1512,(R Z6250 u94 94),Z1512,Z1512⟩,⟨Z2700,(R Z7523 u88 88),Z2700,Z2700⟩,Z3762⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R Z1919 u102 102),(R (R Z6524 u94 94) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z3015 u90 90) u114 114),Z7744,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,(R Z4093 u76 76)⟩,⟨⟨(R Z969 u81 81),(R Z5535 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u44 Z2140 44),Z6828,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3248 127),Z4708⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4913 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,Z6028,Z1390,Z1390⟩,⟨(R u38 Z2368 38),Z7144,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3563⟩,⟨⟨Z483,(R Z5046 u76 76),Z483,Z483⟩,⟨Z1630,(R (R Z6308 u85 85) u94 94),Z1630,Z1630⟩,⟨(R u63 Z2826 63),Z7571,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩,⟨⟨(R u79 Z742 79),Z5251,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z6600,Z1977,Z1977⟩,(R u127 Z3063 127),Z4188⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5652,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2156,(R (R Z6949 u70 70) u88 88),Z2156,Z2156⟩,Z3264,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1200,Z5740,Z1200,Z1200⟩,⟨Z2229,(R Z6994 u70 70),Z2229,Z2229⟩,Z3319⟩,⟨⟨(R u79 Z341 79),(R Z4959 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1411,(R Z6100 u70 70),Z1411,Z1411⟩,⟨(R u49 Z2524 49),(R (R Z7350 u94 94) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨(R u44 Z580 44),(R Z5103 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6408 u94 94),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7646,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3883⟩,⟨⟨(R u15 Z764 15),Z5431,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2040,Z6700,Z2040,Z2040⟩,(R u127 Z3152 127),Z4448⟩⟩,⟨⟨⟨Z88,Z4843,Z88,Z88⟩,⟨Z1289,Z5890,Z1289,Z1289⟩,⟨Z2300,(R (R Z7084 u88 88) u94 94),Z2300,Z2300⟩,Z3392⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4984 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1470,Z6156,Z1470,Z1470⟩,⟨(R u113 Z2632 113),(R Z7506 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3725⟩,⟨⟨(R u79 Z660 79),Z5146,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6478,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2965,(R Z7697 u94 94),Z2965,Z2965⟩,(R Z4052 u76 76)⟩,⟨⟨Z940,Z5498,Z940,Z940⟩,⟨Z2115,(R Z6794 u88 88),Z2115,Z2115⟩,(R u118 Z3208 118),Z4552⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4893,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1363,Z5992,Z1363,Z1363⟩,⟨(R u48 (R u38 Z2350 38) 48),Z7117,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,Z3467⟩,⟨⟨(R u65 Z446 65),(R Z5029 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z6260,Z1553,Z1553⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7530 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3767⟩,⟨⟨Z710,Z5211,Z710,Z710⟩,⟨(R u38 Z1926 38),Z6548,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z3024 63),Z7772,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4104 u76 76)⟩,⟨⟨Z977,(R Z5564 u90 90),Z977,Z977⟩,⟨Z2144,(R Z6835 u94 94),Z2144,Z2144⟩,(R u127 Z3252 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u38 Z260 38),(R Z4918 u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1395,(R (R Z6044 u70 70) u85 85),Z1395,Z1395⟩,⟨Z2393,Z7159,Z2393,Z2393⟩,Z3574⟩,⟨⟨Z503,(R Z5056 u76 76),Z503,Z503⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6352 u88 88),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u127 Z2841 127),(R Z7580 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3842⟩,⟨⟨(R u79 Z746 79),Z5262,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2001 u47 47),Z6608,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3086,Z4360⟩,⟨⟨(R Z1046 u22 22),Z5658,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2170,(R (R (R Z6956 u70 70) u88 88) u116 116),Z2170,Z2170⟩,(R u63 Z3268 63),(R Z4754 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1176 u85 85) u88 88),Z5693,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2181,(R Z6974 u70 70),Z2181,Z2181⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z305 15),(R Z4924 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1400,(R (R Z6060 u70 70) u94 94),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7308 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3613⟩,⟨⟨Z512,Z5067,Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6368 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7587 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩,⟨⟨(R u79 Z751 79),Z5296,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2010,Z6638,Z2010,Z2010⟩,(R (R Z3118 u108 108) u116 116),(R Z4392 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4813 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1238,Z5751,Z1238,Z1238⟩,⟨(R Z2240 u108 108),(R Z7018 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3327⟩,⟨⟨Z353,(R Z4965 u76 76),Z353,Z353⟩,⟨Z1427,Z6122,Z1427,Z1427⟩,⟨(R u113 Z2535 113),(R Z7427 u85 85),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3671⟩,⟨⟨(R u15 Z621 15),(R Z5114 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1796 100),(R Z6438 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2932 49),Z7669,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3992⟩,⟨⟨(R u79 Z786 79),Z5457,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z2062 100),(R Z6724 u70 70),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u127 Z3164 127),Z4484⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1298,Z5966,Z1298,Z1298⟩,⟨Z2328,(R Z7089 u88 88),Z2328,Z2328⟩,Z3418⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4996 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6234 u85 85),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2645 u116 116),(R (R Z7513 u88 88) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3738⟩,⟨⟨Z688,Z5175,Z688,Z688⟩,⟨Z1871,(R Z6496 u94 94),Z1871,Z1871⟩,⟨Z2986,(R Z7711 u94 94),Z2986,Z2986⟩,(R Z4071 u76 76)⟩,⟨⟨Z951,(R Z5510 u90 90),Z951,Z951⟩,⟨Z2131,(R Z6800 u88 88),Z2131,Z2131⟩,(R Z3226 u94 94),Z4652⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4902,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1370,Z6006,Z1370,Z1370⟩,⟨(R u48 Z2360 48),(R Z7122 u94 94),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3517⟩,⟨⟨Z455,(R Z5037 u76 76),Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6280,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z7546 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3793⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5224 u90 90),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u38 Z1935 38),Z6568,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u127 Z3049 127),Z4140⟩,⟨⟨Z989,(R Z5579 u90 90),Z989,Z989⟩,⟨(R u44 Z2149 44),(R (R Z6887 u70 70) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3257 127),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1187,Z5707,Z1187,Z1187⟩,⟨(R Z2185 u108 108),(R (R Z6982 u70 70) u94 94),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z318 15),(R Z4931 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1404,(R Z6068 u70 70),Z1404,Z1404⟩,⟨(R u48 (R u44 Z2466 44) 48),(R Z7321 u94 94),(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,Z3619⟩,⟨⟨(R u79 Z550 79),Z5090,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6386 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2880 u54 54),(R Z7636 u94 94),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3874⟩,⟨⟨(R u79 Z755 79),(R Z5418 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2028,Z6658,Z2028,Z2028⟩,(R (R Z3123 u108 108) u116 116),(R Z4413 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4819 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,Z5837,Z1273,Z1273⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z7054 u88 88),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,Z3353⟩,⟨⟨Z366,(R (R Z4971 u76 76) u90 90),Z366,Z366⟩,⟨(R (R Z1443 u76 76) u90 90),Z6136,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),(R Z7489 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3682⟩,⟨⟨(R u79 Z646 79),Z5135,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1800 100),Z6454,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2947 113),(R Z7688 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4020⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5463,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2087,(R Z6737 u94 94),Z2087,Z2087⟩,Z3177,Z4512⟩⟩,⟨⟨⟨Z139,Z4880,Z139,Z139⟩,⟨Z1307,Z5978,Z1307,Z1307⟩,⟨Z2342,(R Z7096 u94 94),Z2342,Z2342⟩,Z3452⟩,⟨⟨(R u1 Z414 1),(R Z5004 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,Z6244,Z1506,Z1506⟩,⟨(R Z2670 u36 36),(R (R Z7518 u88 88) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3759⟩,⟨⟨Z692,Z5181,Z692,Z692⟩,⟨Z1912,(R Z6518 u94 94),Z1912,Z1912⟩,⟨Z2997,(R (R Z7727 u94 94) u116 116),Z2997,Z2997⟩,(R Z4077 u76 76)⟩,⟨⟨(R Z965 u81 81),(R Z5529 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2136,Z6822,Z2136,Z2136⟩,(R u63 Z3238 63),Z4692⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4907 u76 76) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1382,(R Z6018 u116 116),Z1382,Z1382⟩,⟨(R u48 Z2364 48),Z7131,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3536⟩,⟨⟨Z475,(R Z5042 u76 76),Z475,Z475⟩,⟨Z1606,Z6292,Z1606,Z1606⟩,⟨(R u63 Z2814 63),(R Z7563 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3800⟩,⟨⟨(R u15 Z731 15),Z5236,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6588,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,(R u127 Z3057 127),Z4172⟩,⟨⟨(R u82 Z999 82),Z5601,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2153,(R (R Z6921 u70 70) u94 94),Z2153,Z2153⟩,(R u127 Z3261 127),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1191,Z5736,Z1191,Z1191⟩,⟨Z2189,(R (R Z6988 u70 70) u94 94),Z2189,Z2189⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z334 79),(R (R Z4952 u76 76) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1408,(R Z6088 u70 70),Z1408,Z1408⟩,⟨(R u49 Z2514 49),(R Z7343 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3637⟩,⟨⟨(R u79 Z557 79),Z5100,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,(R Z6400 u88 88),Z1712,Z1712⟩,⟨(R Z2885 u54 54),(R Z7642 u94 94),(R Z2885 u54 54),(R Z2885 u54 54)⟩,Z3880⟩,⟨⟨(R u15 Z761 15),(R Z5428 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2034 38),Z6672,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 Z3138 63),Z4424⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4824 u90 90),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5860,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z7081 u85 85),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,Z3372⟩,⟨⟨Z377,(R (R Z4977 u76 76) u90 90),Z377,Z377⟩,⟨Z1452,Z6146,Z1452,Z1452⟩,⟨(R u49 Z2598 49),(R Z7502 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩,⟨⟨(R u79 Z657 79),Z5141,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1848 100),Z6462,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2956 113),(R Z7693 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4040⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z5494,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z2110,Z6767,Z2110,Z2110⟩,Z3200,Z4536⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4887,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1341,(R Z5986 u94 94),Z1341,Z1341⟩,⟨Z2347,Z7108,Z2347,Z2347⟩,Z3460⟩,⟨⟨(R u65 Z437 65),(R Z5009 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1513,(R Z6252 u94 94),Z1513,Z1513⟩,⟨(R u49 Z2719 49),(R Z7524 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩,⟨⟨Z696,Z5192,Z696,Z696⟩,⟨(R Z1920 u102 102),(R Z6532 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3016 u90 90) u114 114),Z7755,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩,(R Z4096 u76 76)⟩,⟨⟨Z970,(R Z5539 u90 90),Z970,Z970⟩,⟨Z2141,(R Z6829 u94 94),Z2141,Z2141⟩,(R u127 Z3249 127),Z4724⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4914 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,(R Z6032 u70 70),Z1392,Z1392⟩,⟨Z2380,Z7151,Z2380,Z2380⟩,Z3564⟩,⟨⟨Z484,(R Z5049 u76 76),Z484,Z484⟩,⟨Z1631,(R Z6310 u85 85),Z1631,Z1631⟩,⟨(R u127 Z2834 127),Z7577,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩,⟨⟨(R u79 Z743 79),Z5255,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,Z6602,Z1989,Z1989⟩,Z3068,(R Z4200 u90 90)⟩,⟨⟨Z1037,Z5655,Z1037,Z1037⟩,⟨Z2167,(R (R Z6951 u70 70) u88 88),Z2167,Z2167⟩,(R u63 Z3265 63),(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4807,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,Z5741,Z1201,Z1201⟩,⟨Z2230,(R Z7002 u70 70),Z2230,Z2230⟩,Z3320⟩,⟨⟨(R u79 Z343 79),(R Z4960 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,Z6106,Z1412,Z1412⟩,⟨(R u113 Z2530 113),(R (R Z7399 u85 85) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3644⟩,⟨⟨(R u44 Z581 44),(R Z5104 u90 90),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,⟨Z2912,Z7648,Z2912,Z2912⟩,Z3885⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5442,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u48 (R u38 Z2044 38) 48),(R Z6706 u116 116),(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,(R u127 Z3153 127),Z4460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1291,Z5918,Z1291,Z1291⟩,⟨(R Z2316 u47 47),(R Z7085 u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3395⟩,⟨⟨(R Z401 u70 70),(R Z4988 u76 76),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1492,(R Z6158 u116 116),Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R Z7508 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3726⟩,⟨⟨Z671,Z5147,Z671,Z671⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6482 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2977,(R Z7701 u94 94),Z2977,Z2977⟩,(R Z4061 u76 76)⟩,⟨⟨Z941,Z5501,Z941,Z941⟩,⟨Z2116,(R (R Z6795 u88 88) u94 94),Z2116,Z2116⟩,(R u118 Z3211 118),Z4628⟩⟩,⟨⟨⟨Z173,Z4895,Z173,Z173⟩,⟨Z1364,Z5994,Z1364,Z1364⟩,⟨(R u48 Z2351 48),(R Z7118 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3498⟩,⟨⟨(R u65 Z447 65),(R Z5030 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6264,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R Z7539 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3769⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5219,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u38 Z1928 38),Z6556,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z3025 63),Z7799,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4116 u76 76)⟩,⟨⟨Z979,(R Z5569 u90 90),Z979,Z979⟩,⟨Z2145,(R (R Z6836 u94 94) u116 116),Z2145,Z2145⟩,(R u127 Z3253 127),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4919 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1396,(R (R Z6048 u70 70) u88 88),Z1396,Z1396⟩,⟨(R (R Z2395 u102 102) u112 112),Z7162,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3575⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5058,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1655 u94 94),(R (R Z6358 u88 88) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 Z2846 127),(R Z7581 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3843⟩,⟨⟨(R u79 Z747 79),Z5263,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u47 47),Z6616,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u44 Z3087 44),Z4364⟩,⟨⟨(R Z1048 u22 22),Z5660,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2171,(R (R Z6958 u70 70) u88 88),Z2171,Z2171⟩,(R u63 Z3269 63),Z4755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4765,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5696,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2182,(R Z6975 u70 70),Z2182,Z2182⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u15 Z308 15),(R Z4925 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R Z6062 u70 70),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7309 u88 88) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3615⟩,⟨⟨(R u15 Z518 15),Z5070,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6372 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2855,Z7617,Z2855,Z2855⟩,Z3866⟩,⟨⟨(R u79 Z752 79),Z5301,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2024,Z6640,Z2024,Z2024⟩,(R Z3120 u108 108),(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4814 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1247,Z5752,Z1247,Z1247⟩,⟨Z2241,(R Z7021 u70 70),Z2241,Z2241⟩,Z3335⟩,⟨⟨Z356,(R (R Z4966 u76 76) u90 90),Z356,Z356⟩,⟨Z1429,Z6130,Z1429,Z1429⟩,⟨(R u113 Z2537 113),(R (R Z7434 u85 85) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3672⟩,⟨⟨(R u15 Z622 15),Z5116,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1797 100),Z6448,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2940 113),(R Z7670 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4000⟩,⟨⟨(R u79 Z787 79),Z5458,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z2063 100),(R Z6727 u70 70),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u127 Z3165 127),Z4492⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4857,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1300,Z5968,Z1300,Z1300⟩,⟨Z2329,(R Z7091 u88 88),Z2329,Z2329⟩,Z3420⟩,⟨⟨Z406,(R Z4999 u76 76),Z406,Z406⟩,⟨Z1501,(R Z6238 u88 88),Z1501,Z1501⟩,⟨Z2665,(R (R Z7514 u88 88) u94 94),Z2665,Z2665⟩,Z3739⟩,⟨⟨Z689,Z5176,Z689,Z689⟩,⟨(R u38 Z1873 38),(R Z6500 u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2989,(R Z7714 u94 94),Z2989,Z2989⟩,(R Z4072 u76 76)⟩,⟨⟨Z952,(R Z5514 u90 90),Z952,Z952⟩,⟨Z2133,(R Z6802 u88 88),Z2133,Z2133⟩,(R u63 Z3232 63),Z4668⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4903,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1371,Z6008,Z1371,Z1371⟩,⟨(R u48 Z2361 48),(R Z7124 u94 94),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3519⟩,⟨⟨Z459,(R Z5039 u76 76),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6282 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z7548 u88 88),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3794⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5232 u90 90),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u38 Z1937 38),Z6572,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3050 127),Z4148⟩,⟨⟨(R Z991 u18 18),(R Z5584 u90 90),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u44 Z2150 44),(R Z6889 u70 70),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3258 127),(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4770 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1188,Z5730,Z1188,Z1188⟩,⟨(R Z2186 u108 108),(R (R Z6983 u70 70) u94 94),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z320 15),(R Z4934 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1405,(R Z6072 u70 70),Z1405,Z1405⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7332 u94 94),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3620⟩,⟨⟨(R u79 Z551 79),Z5091,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6388 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2882 u54 54),(R Z7637 u94 94),(R Z2882 u54 54),(R Z2882 u54 54)⟩,Z3875⟩,⟨⟨(R u79 Z757 79),(R Z5419 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,Z6660,Z2029,Z2029⟩,Z3124,(R Z4415 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4820 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1277,Z5841,Z1277,Z1277⟩,⟨(R u44 Z2252 44),(R Z7057 u94 94),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3355⟩,⟨⟨Z369,(R (R Z4972 u76 76) u90 90),Z369,Z369⟩,⟨(R (R Z1444 u76 76) u90 90),Z6140,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z7490 u88 88) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3684⟩,⟨⟨(R u79 Z647 79),Z5136,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1801 100),Z6456,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2952 113),(R Z7689 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4024⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5486,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z6744,Z2095,Z2095⟩,Z3196,Z4524⟩⟩,⟨⟨⟨Z141,Z4881,Z141,Z141⟩,⟨(R Z1310 u18 18),Z5980,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2343,Z7100,Z2343,Z2343⟩,Z3454⟩,⟨⟨(R u1 Z415 1),(R Z5005 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1507,Z6246,Z1507,Z1507⟩,⟨(R Z2671 u36 36),(R (R (R Z7519 u88 88) u94 94) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3760⟩,⟨⟨Z693,Z5182,Z693,Z693⟩,⟨Z1917,(R Z6520 u94 94),Z1917,Z1917⟩,⟨Z3003,(R Z7729 u94 94),Z3003,Z3003⟩,(R Z4080 u76 76)⟩,⟨⟨(R Z966 u81 81),(R Z5530 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u44 Z2138 44),Z6825,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u63 Z3241 63),Z4700⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4908 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1388,(R Z6020 u116 116),Z1388,Z1388⟩,⟨(R u38 Z2366 38),Z7133,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3553⟩,⟨⟨Z478,(R Z5044 u76 76),Z478,Z478⟩,⟨Z1617,(R Z6302 u85 85),Z1617,Z1617⟩,⟨(R u63 Z2815 63),(R (R Z7565 u88 88) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R u15 Z732 15),Z5245,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z6590 u116 116),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,(R u127 Z3061 127),Z4180⟩,⟨⟨Z1004,Z5606,Z1004,Z1004⟩,⟨Z2154,(R (R Z6947 u70 70) u88 88),Z2154,Z2154⟩,(R u127 Z3262 127),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4799 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,Z5737,Z1192,Z1192⟩,⟨(R u44 Z2191 44),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3317⟩,⟨⟨(R u79 Z335 79),(R Z4955 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,(R (R Z6092 u70 70) u116 116),Z1409,Z1409⟩,⟨(R u49 Z2515 49),(R Z7344 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3639⟩,⟨⟨(R Z562 u76 76),Z5101,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1736 u36 36),Z6402,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u118 Z2888 118),Z7644,(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z3881⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5429 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u48 Z2038 48),(R Z6690 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u63 Z3140 63),Z4428⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4825 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5862,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z7082 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3373⟩,⟨⟨Z378,(R (R Z4978 u76 76) u90 90),Z378,Z378⟩,⟨Z1453,Z6148,Z1453,Z1453⟩,⟨(R u49 Z2606 49),(R Z7504 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3699⟩,⟨⟨(R u79 Z658 79),Z5142,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1851 100),Z6466,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2958 113),(R (R Z7694 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4044⟩,⟨⟨Z917,Z5496,Z917,Z917⟩,⟨Z2112,(R Z6768 u94 94),Z2112,Z2112⟩,(R Z3201 u54 54),Z4544⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4891,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1343,(R Z5988 u94 94),Z1343,Z1343⟩,⟨Z2348,Z7111,Z2348,Z2348⟩,Z3463⟩,⟨⟨(R u65 Z440 65),(R Z5010 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,Z6254,Z1516,Z1516⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7527 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3764⟩,⟨⟨Z697,(R Z5208 u90 90),Z697,Z697⟩,⟨(R Z1922 u102 102),Z6536,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3017 u90 90) u114 114),Z7758,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩,(R Z4097 u76 76)⟩,⟨⟨Z975,(R Z5540 u90 90),Z975,Z975⟩,⟨Z2142,(R Z6831 u94 94),Z2142,Z2142⟩,(R u127 Z3250 127),Z4728⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4915 u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1393,(R Z6038 u70 70),Z1393,Z1393⟩,⟨Z2381,Z7154,Z2381,Z2381⟩,Z3566⟩,⟨⟨Z485,(R Z5050 u76 76),Z485,Z485⟩,⟨Z1651,(R Z6312 u85 85),Z1651,Z1651⟩,⟨(R u127 Z2837 127),(R Z7578 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3831⟩,⟨⟨(R u79 Z744 79),Z5257,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1998 u47 47),Z6604,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z3071,Z4224⟩,⟨⟨(R Z1044 u22 22),Z5656,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2168,(R (R Z6952 u70 70) u88 88),Z2168,Z2168⟩,(R u63 Z3266 63),Z4751⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4810,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1202,Z5742,Z1202,Z1202⟩,⟨(R Z2236 u108 108),(R Z7009 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3324⟩,⟨⟨(R u79 Z344 79),(R Z4961 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1413,Z6108,Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R (R (R Z7400 u85 85) u88 88) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3647⟩,⟨⟨(R u44 Z585 44),(R Z5108 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1786 u36 36),Z6412,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),Z7663,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3930⟩,⟨⟨(R u15 Z766 15),Z5443,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z6713 u70 70),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,(R u127 Z3154 127),Z4464⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4848,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1292,(R Z5956 u70 70),Z1292,Z1292⟩,⟨(R Z2319 u47 47),(R Z7086 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3397⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4989 u76 76),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6160 u116 116),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2634 113),(R (R Z7509 u88 88) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3729⟩,⟨⟨Z676,Z5166,Z676,Z676⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6490,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2978,(R Z7706 u94 94),Z2978,Z2978⟩,(R Z4064 u76 76)⟩,⟨⟨Z948,Z5506,Z948,Z948⟩,⟨Z2121,(R Z6796 u88 88),Z2121,Z2121⟩,(R u118 Z3214 118),Z4640⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4896,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1366,Z5996,Z1366,Z1366⟩,⟨(R u48 Z2352 48),(R Z7119 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3500⟩,⟨⟨(R u65 Z449 65),(R Z5034 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6268,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),(R Z7542 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3771⟩,⟨⟨(R Z719 u70 70),Z5220,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z1929 38),(R Z6558 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z3036 63),Z7804,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4120 u76 76)⟩,⟨⟨Z980,(R Z5570 u90 90),Z980,Z980⟩,⟨Z2146,(R Z6838 u94 94),Z2146,Z2146⟩,(R u127 Z3254 127),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4920 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1397,(R Z6052 u70 70),Z1397,Z1397⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7167 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3578⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5059 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6362 u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u127 Z2847 127),(R Z7582 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3847⟩,⟨⟨(R u79 Z748 79),Z5265,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2004,(R Z6620 u116 116),Z2004,Z2004⟩,(R u44 Z3091 44),(R Z4372 u90 90)⟩,⟨⟨Z1129,Z5661,Z1129,Z1129⟩,⟨Z2172,(R (R Z6960 u70 70) u94 94),Z2172,Z2172⟩,(R u63 (R u48 Z3270 48) 63),Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4766,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1179 u85 85) u88 88),Z5697,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R Z2183 u108 108),(R Z6978 u70 70),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z309 15),(R Z4926 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1402,(R Z6064 u70 70),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7310 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3616⟩,⟨⟨(R u15 Z519 15),Z5072,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6374 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,(R Z7633 u94 94),Z2859,Z2859⟩,Z3868⟩,⟨⟨(R u79 Z753 79),Z5302,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2025,(R Z6642 u116 116),Z2025,Z2025⟩,(R (R Z3121 u108 108) u116 116),(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4815 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,Z5826,Z1259,Z1259⟩,⟨(R u48 (R u44 Z2243 44) 48),(R (R Z7031 u70 70) u116 116),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3351⟩,⟨⟨Z359,(R (R Z4967 u76 76) u90 90),Z359,Z359⟩,⟨Z1438,Z6132,Z1438,Z1438⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z7440 u85 85) u94 94),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3675⟩,⟨⟨(R u15 Z634 15),Z5125,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1798 100),(R Z6450 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2943 113),Z7672,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4004⟩,⟨⟨(R u79 Z792 79),Z5461,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z2075 100),(R Z6734 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u127 Z3166 127),Z4496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1301,(R Z5972 u85 85),Z1301,Z1301⟩,⟨Z2331,(R Z7094 u88 88),Z2331,Z2331⟩,Z3434⟩,⟨⟨(R u1 Z408 1),(R Z5000 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1503,(R Z6240 u88 88),Z1503,Z1503⟩,⟨(R Z2668 u36 36),(R (R Z7515 u88 88) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3756⟩,⟨⟨Z690,Z5177,Z690,Z690⟩,⟨(R u38 Z1875 38),(R Z6504 u94 94),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2992,(R Z7717 u94 94),Z2992,Z2992⟩,(R Z4075 u76 76)⟩,⟨⟨Z953,(R Z5519 u90 90),Z953,Z953⟩,⟨Z2134,(R Z6807 u94 94),Z2134,Z2134⟩,(R u63 Z3234 63),Z4676⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4904 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1375,Z6014,Z1375,Z1375⟩,⟨(R u48 (R u38 Z2362 38) 48),(R (R Z7125 u94 94) u116 116),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,Z3521⟩,⟨⟨Z471,(R Z5040 u76 76),Z471,Z471⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6284 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R (R Z7549 u88 88) u116 116),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3797⟩,⟨⟨(R u15 Z726 15),(R Z5233 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1939 38),Z6580,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u127 Z3051 127),Z4160⟩,⟨⟨(R Z992 u18 18),(R Z5585 u90 90),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R u44 Z2151 44),(R (R Z6890 u70 70) u94 94),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3259 127),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1189,Z5731,Z1189,Z1189⟩,⟨Z2187,(R (R Z6985 u70 70) u94 94),Z2187,Z2187⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z328 79),(R Z4935 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1406,(R Z6076 u70 70),Z1406,Z1406⟩,⟨(R u49 Z2509 49),Z7336,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3632⟩,⟨⟨(R u79 Z555 79),Z5094,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6390 u88 88) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2883 u54 54),(R Z7639 u94 94),(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3878⟩,⟨⟨Z758,(R Z5420 u90 90),Z758,Z758⟩,⟨Z2030,(R Z6662 u116 116),Z2030,Z2030⟩,(R u63 Z3127 63),(R Z4416 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4821 u90 90),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5852,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z7067,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3357⟩,⟨⟨Z372,(R (R Z4973 u76 76) u90 90),Z372,Z372⟩,⟨(R Z1445 u76 76),Z6142,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2594,(R Z7494 u88 88),Z2594,Z2594⟩,Z3686⟩,⟨⟨(R u79 Z648 79),Z5137,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z6458,Z1817,Z1817⟩,⟨(R u113 Z2953 113),(R Z7690 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4028⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5487,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,Z6747,Z2104,Z2104⟩,(R Z3198 u54 54),Z4528⟩⟩,⟨⟨⟨Z158,Z4882,Z158,Z158⟩,⟨Z1311,Z5982,Z1311,Z1311⟩,⟨Z2344,Z7103,Z2344,Z2344⟩,Z3456⟩,⟨⟨(R u1 Z426 1),(R Z5006 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,Z6248,Z1510,Z1510⟩,⟨(R Z2672 u36 36),(R (R Z7521 u88 88) u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3761⟩,⟨⟨Z694,Z5185,Z694,Z694⟩,⟨(R Z1918 u102 102),(R (R Z6522 u94 94) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z7731 u94 94) u116 116),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z967 u81 81),(R Z5531 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u44 Z2139 44),(R Z6826 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u63 (R Z3247 u47 47) 63),Z4704⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4910 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1389,Z6026,Z1389,Z1389⟩,⟨Z2367,Z7136,Z2367,Z2367⟩,Z3557⟩,⟨⟨Z481,(R Z5045 u76 76),Z481,Z481⟩,⟨Z1629,(R (R Z6306 u85 85) u94 94),Z1629,Z1629⟩,⟨(R u63 Z2820 63),(R Z7567 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3826⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5247,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u38 Z1950 38) u54 54),Z6598,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,(R u127 Z3062 127),Z4184⟩,⟨⟨(R u82 Z1010 82),Z5636,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2155,(R (R (R Z6948 u70 70) u88 88) u94 94),Z2155,Z2155⟩,(R u127 Z3263 127),(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4802,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1199,Z5738,Z1199,Z1199⟩,⟨(R u44 Z2193 44),(R (R Z6991 u70 70) u94 94),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3318⟩,⟨⟨(R u79 Z340 79),(R Z4958 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,(R Z6098 u70 70),Z1410,Z1410⟩,⟨(R u49 Z2517 49),(R Z7349 u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3641⟩,⟨⟨Z579,(R Z5102 u90 90),Z579,Z579⟩,⟨(R u100 Z1753 100),Z6404,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u118 Z2899 118),Z7645,(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z3882⟩,⟨⟨(R u15 Z763 15),(R Z5430 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u48 Z2039 48),(R Z6692 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3151 127),Z4440⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4838,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1287 u81 81),Z5868,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,(R Z7083 u88 88),Z2295,Z2295⟩,Z3375⟩,⟨⟨Z379,(R Z4980 u76 76),Z379,Z379⟩,⟨Z1468,Z6154,Z1468,Z1468⟩,⟨(R u49 Z2610 49),(R Z7505 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3703⟩,⟨⟨(R u79 Z659 79),Z5145,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1857 100),Z6470,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2961,(R Z7696 u94 94),Z2961,Z2961⟩,Z4048⟩,⟨⟨Z922,Z5497,Z922,Z922⟩,⟨Z2113,(R Z6793 u88 88),Z2113,Z2113⟩,(R Z3203 u54 54),Z4548⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4892,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1362,Z5990,Z1362,Z1362⟩,⟨(R u48 Z2349 48),Z7112,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3465⟩,⟨⟨(R u65 Z441 65),(R Z5011 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1519,Z6256,Z1519,Z1519⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7528 u88 88) u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3765⟩,⟨⟨Z704,Z5210,Z704,Z704⟩,⟨(R u38 Z1925 38),Z6540,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3018,Z7765,Z3018,Z3018⟩,(R Z4100 u76 76)⟩,⟨⟨Z976,(R Z5541 u90 90),Z976,Z976⟩,⟨Z2143,(R Z6832 u94 94),Z2143,Z2143⟩,(R u127 Z3251 127),Z4732⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z4916 u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1394,(R Z6040 u70 70),Z1394,Z1394⟩,⟨Z2384,Z7157,Z2384,Z2384⟩,Z3572⟩,⟨⟨Z492,(R Z5054 u76 76),Z492,Z492⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6348 u85 85),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u127 Z2840 127),(R Z7579 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩,⟨⟨(R u79 Z745 79),Z5260,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1999 u47 47),Z6606,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R u44 Z3085 44),Z4328⟩,⟨⟨(R Z1045 u22 22),Z5657,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2169,(R (R Z6955 u70 70) u88 88),Z2169,Z2169⟩,(R u63 (R u48 Z3267 48) 63),Z4753⟩⟩⟩,⟨⟨⟨⟨Z35,Z4811,Z35,Z35⟩,⟨Z1235,Z5745,Z1235,Z1235⟩,⟨(R Z2237 u108 108),(R Z7012 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3325⟩,⟨⟨(R u79 Z346 79),(R Z4963 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1414,Z6118,Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R (R Z7404 u85 85) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3649⟩,⟨⟨Z586,(R Z5112 u90 90),Z586,Z586⟩,⟨(R Z1788 u36 36),Z6416,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2921 49),(R Z7664 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5451,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u38 Z2046 38),(R Z6719 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3162 127),Z4468⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4852,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1294,Z5958,Z1294,Z1294⟩,⟨Z2326,(R Z7087 u88 88),Z2326,Z2326⟩,Z3413⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4991 u76 76),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6166,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2635 113),(R Z7511 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩,⟨⟨Z679,Z5170,Z679,Z679⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6492,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2981,(R Z7708 u94 94),Z2981,Z2981⟩,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨Z949,Z5507,Z949,Z949⟩,⟨Z2125,(R Z6797 u88 88),Z2125,Z2125⟩,(R u118 Z3217 118),Z4644⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4897,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1367,Z5998,Z1367,Z1367⟩,⟨Z2358,(R Z7120 u94 94),Z2358,Z2358⟩,Z3505⟩,⟨⟨(R u65 Z450 65),(R Z5035 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6272,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 Z2781 118),(R (R Z7543 u88 88) u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3773⟩,⟨⟨(R Z720 u94 94),(R Z5222 u90 90),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u38 Z1931 38),(R Z6560 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3037 63),(R Z7831 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4124⟩,⟨⟨Z987,(R Z5571 u90 90),Z987,Z987⟩,⟨(R u44 Z2147 44),Z6865,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3255 127),(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨Z300,(R Z4922 u76 76),Z300,Z300⟩,⟨Z1398,(R Z6056 u70 70),Z1398,Z1398⟩,⟨(R (R Z2398 u102 102) u112 112),Z7169,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3589⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5061,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1657 u88 88),(R Z6364 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2849 127),(R Z7584 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩,⟨⟨(R u79 Z749 79),Z5266,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2006,Z6628,Z2006,Z2006⟩,Z3101,(R Z4376 u90 90)⟩,⟨⟨Z1130,Z5662,Z1130,Z1130⟩,⟨Z2179,(R (R Z6971 u70 70) u94 94),Z2179,Z2179⟩,(R u63 Z3271 63),Z4760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22559 ok22559)
